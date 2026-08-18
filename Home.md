using System.Collections.Generic;
using System.Reflection;
using System.Text;
using UnityEditor;
using UnityEngine;

namespace Tool.Editor
{
    /// <summary>
    /// 선택한 대상의 인스펙터를 그대로 보여주되, 검색어를 입력하면 일치하는 직렬화 필드만 남기는 창.
    /// Hierarchy의 GameObject는 컴포넌트별로, Project 뷰의 에셋은 에셋 자체를 항목으로 펼침.
    /// 검색어가 없을 때는 실제 Editor를 그리므로 커스텀 인스펙터와 PropertyDrawer가 원본 그대로 동작함.
    /// 메뉴: Tools/Field Search
    /// </summary>
    public class InspectorFieldSearchWindow : EditorWindow
    {
        /// <summary>창에 표시되는 항목 하나의 상태.</summary>
        private sealed class ComponentEntry
        {
            /// <summary>검사 대상. GameObject에 붙은 컴포넌트이거나 Project 뷰에서 고른 에셋임.</summary>
            public Object Target;

            /// <summary>선택 버튼과 헤더 표시에 쓰는 소유자.
            /// 컴포넌트면 붙어 있는 GameObject, 에셋이면 자기 자신임.</summary>
            public Object Owner;

            /// <summary>수집 시점에 만들어 두는 헤더.
            /// 아이콘 조회는 비싸서 프레임마다 반복하지 않음.</summary>
            public GUIContent Header;

            /// <summary>검색 모드에서만 사용함.
            /// 전체 보기에서는 Editor가 자체 SerializedObject를 소유함.</summary>
            public SerializedObject SerializedObject;

            /// <summary>전체 보기에서만 사용함.
            /// 펼쳤을 때 지연 생성함.</summary>
            public UnityEditor.Editor Editor;

            public readonly List<string> Paths = new();
            public bool IsExpanded;
            public bool IsRenderFailed;
        }

        // 한 번의 검색에서 훑을 직렬화 프로퍼티 총량 상한.
        // SerializeReference 그래프나 대형 배열, 자식 포함 검색에서 창이 멈추는 것을 막음.
        private const int PropertyScanBudget = 20000;
        private const string ScriptPropertyPath = "m_Script";
        private const string ArraySizeSuffix = ".Array.size";

        private const string BaseTitle = "Field Search";

        // 인스펙터 디버그 모드는 SerializedObject.inspectorMode가 켠다.
        // 이 프로퍼티만 internal이고 InspectorMode 열거형은 public이라 값은 그대로 씀.
        private static readonly PropertyInfo InspectorModeProperty =
            typeof(SerializedObject).GetProperty("inspectorMode", BindingFlags.Instance | BindingFlags.NonPublic);

        private static bool _isInspectorModeWarned;

        // 레이어 이름 문자열은 검색 한 번에 여러 번 만들어져 인스턴스를 재사용함.
        private static readonly StringBuilder LayerNameBuilder = new();

        // IMGUI는 폭이 모자라면 스크롤 대신 필드를 눌러 잘라냄.
        // 이 폭 아래로는 내용을 줄이지 않고 가로 스크롤로 넘겨 값이 통째로 사라지는 것을 막음.
        private const float MinContentWidth = 330f;

        // 이 폭 미만에서는 wideMode를 꺼서 Vector, Quaternion 계열을 라벨 아래 줄로 내림.
        private const float WideModeMinWidth = 380f;
        private const float VerticalScrollBarWidth = 16f;
        private const float LabelWidthRatio = 0.4f;
        private const float MinLabelWidth = 110f;
        private const float MaxLabelWidth = 220f;

        // 창을 여러 개 띄워 서로 다른 대상을 비교하므로, 각 창의 대상과 질의 상태는
        // 도메인 리로드 후에도 창별로 유지되어야 함.
        // -- 대상 --------------------------------------------------------
        [SerializeField] private Object _lockedTarget;
        [SerializeField] private bool _isTargetLocked;

        // -- 질의 --------------------------------------------------------
        [SerializeField] private string _query = "";
        [SerializeField] private bool _isIncludingChildren;
        [SerializeField] private bool _isSearchingValues;
        [SerializeField] private bool _isDebugMode;

        // -- 결과 --------------------------------------------------------
        private readonly List<ComponentEntry> _entries = new();
        private readonly List<string> _missingScriptOwners = new();

        // 매치 경로는 순회 순서가 곧 선언 순서라 List로 순서를 지키고,
        // 조상 매치 조회에만 Set을 씀.
        private readonly List<string> _matchedPaths = new();
        private readonly HashSet<string> _matchedPathSet = new();

        // 재수집에서 다시 쓸 항목을 컴포넌트 인스턴스 ID로 찾음.
        // RebuildEntries 실행 중에만 채워짐.
        private readonly Dictionary<int, ComponentEntry> _reusableEntries = new();

        // 재수집으로 Entry가 새로 만들어져도 펼침 상태는 유지되어야 함.
        private readonly Dictionary<int, bool> _expandedStateByInstanceId = new();

        private int _matchedFieldCount;
        private int _scannedPropertyCount;
        private bool _isBudgetExceeded;

        // -- UI 상태 -----------------------------------------------------
        [SerializeField] private Vector2 _scroll;
        private bool _isDirty = true;
        private string[] _queryTokens = System.Array.Empty<string>();

        private bool IsSearching => _queryTokens.Length > 0;

        [MenuItem("Tools/Field Search")]
        public static void Open()
        {
            var window = GetWindow<InspectorFieldSearchWindow>();
            // 가로 스크롤 없이 값 필드가 온전히 보이는 최소 폭(내용 하한 + 세로 스크롤바)에 맞춤.
            window.minSize = new Vector2(MinContentWidth + VerticalScrollBarWidth, 240f);
            window.UpdateTitle();
            window.Show();
        }

        /// <summary>
        /// 검색어만 물려받은 창을 하나 더 띄움.
        /// 옵션과 잠금은 초기 상태라 새 창은 현재 선택을 그대로 따라감.
        /// </summary>
        private void OpenDuplicate()
        {
            var window = CreateWindow<InspectorFieldSearchWindow>();
            window.minSize = minSize;

            // 검색어만 물려주고 자식 포함, 값 검색, 디버그, 잠금은 기본값으로 시작함.
            window._query = _query;
            window.UpdateTitle();
            window.Show();
            window.Focus();
        }

        private void OnEnable()
        {
            Undo.undoRedoPerformed += MarkDirtyAndRepaint;

            // 도메인 리로드로 _query만 복원되므로 토큰을 다시 만들어야 모드 판정이 맞음.
            _queryTokens = BuildQueryTokens(_query);
            UpdateTitle();
            _isDirty = true;
        }

        /// <summary>창이 여러 개일 때 탭만 보고 구분할 수 있도록 잠긴 대상 이름을 제목에 넣음.</summary>
        private void UpdateTitle()
        {
            string suffix = _isTargetLocked && _lockedTarget != null ? $" : {_lockedTarget.name}" : "";
            titleContent = new GUIContent(BaseTitle + suffix);
        }

        private void OnDisable()
        {
            Undo.undoRedoPerformed -= MarkDirtyAndRepaint;
            ClearEntries();
        }

        private void OnSelectionChange() => MarkDirtyAndRepaint();

        private void OnHierarchyChange() => MarkDirtyAndRepaint();

        private void MarkDirtyAndRepaint()
        {
            // 잠긴 대상의 이름이 바뀌었을 수 있어 제목도 같이 맞춤.
            UpdateTitle();
            RequestRebuild();
        }

        /// <summary>다음 Layout에서 재수집하도록 예약함.
        /// OnGUI 도중에도 안전하게 부를 수 있음.</summary>
        private void RequestRebuild()
        {
            _isDirty = true;
            Repaint();
        }

        // -----------------------------------------------------------------
        private void OnGUI()
        {
            Object target = ResolveTarget();

            DrawToolbar(target);

            // 레이아웃과 리페인트가 서로 다른 결과를 그리면 IMGUI가 깨지므로 Layout에서만 재수집함.
            if (Event.current.type == EventType.Layout && _isDirty)
            {
                RebuildEntries(target);
                _isDirty = false;
            }

            if (target == null)
            {
                EditorGUILayout.HelpBox("Hierarchy, Scene, Project 뷰에서 대상을 선택하세요.", MessageType.Info);
                return;
            }

            DrawSummary(target);
            DrawEntries();
        }

        /// <summary>activeGameObject 대신 activeObject를 봐야 Project 뷰의 에셋도 대상이 됨.</summary>
        private Object ResolveTarget()
        {
            // 잠긴 대상이 파괴되면 잠금 표시만 남아 오해를 부르므로 잠금을 자동으로 풂.
            if (_isTargetLocked && _lockedTarget == null)
            {
                _isTargetLocked = false;
                UpdateTitle();
            }

            return _isTargetLocked ? _lockedTarget : Selection.activeObject;
        }

        private void DrawToolbar(Object target)
        {
            using (new EditorGUILayout.HorizontalScope(EditorStyles.toolbar))
            {
                EditorGUI.BeginChangeCheck();
                _query = EditorGUILayout.TextField(_query, EditorStyles.toolbarSearchField);
                bool isQueryChanged = EditorGUI.EndChangeCheck();

                EditorGUI.BeginChangeCheck();

                // 하위 계층은 GameObject에만 있으므로 에셋 대상에서는 토글을 잠금.
                using (new EditorGUI.DisabledScope(target != null && target is not GameObject))
                {
                    _isIncludingChildren = GUILayout.Toggle(_isIncludingChildren,
                        new GUIContent("자식 포함", "선택한 오브젝트의 하위 계층 컴포넌트까지 대상에 넣는다."),
                        EditorStyles.toolbarButton, GUILayout.Width(64f));
                }

                _isSearchingValues = GUILayout.Toggle(_isSearchingValues,
                    new GUIContent("값 검색", "필드 이름뿐 아니라 현재 값 문자열도 검색 대상에 넣는다."),
                    EditorStyles.toolbarButton, GUILayout.Width(56f));
                _isDebugMode = GUILayout.Toggle(_isDebugMode,
                    new GUIContent("디버그",
                        "인스펙터 디버그 모드처럼 커스텀 인스펙터를 거치지 않고 내부 직렬화 필드까지 보여준다."),
                    EditorStyles.toolbarButton, GUILayout.Width(50f));
                bool isOptionChanged = EditorGUI.EndChangeCheck();

                bool isLockToggled = GUILayout.Toggle(_isTargetLocked,
                    new GUIContent(_isTargetLocked ? "잠김" : "잠금", "대상을 고정해 선택이 바뀌어도 유지한다."),
                    EditorStyles.toolbarButton, GUILayout.Width(44f));
                if (isLockToggled != _isTargetLocked)
                {
                    // 대상이 없으면 잠글 것이 없어 켜도 표시만 바뀌므로 무시함.
                    _isTargetLocked = isLockToggled && target != null;
                    _lockedTarget = _isTargetLocked ? target : null;
                    UpdateTitle();
                }

                if (GUILayout.Button(
                        new GUIContent("+", "창을 하나 더 연다. 검색어만 물려받고 옵션과 잠금은 초기화된다."),
                        EditorStyles.toolbarButton, GUILayout.Width(24f)))
                {
                    // 버튼 처리 도중 새 창을 만들면 이번 프레임의 IMGUI 레이아웃이 어긋나므로 다음 프레임으로 미룸.
                    EditorApplication.delayCall += OpenDuplicate;
                    GUIUtility.ExitGUI();
                }

                if (isQueryChanged || isOptionChanged)
                    _isDirty = true;
            }
        }

        private void DrawSummary(Object target)
        {
            using (new EditorGUILayout.HorizontalScope())
            {
                bool isShowingChildren = _isIncludingChildren && target is GameObject;
                string scope = isShowingChildren ? $"{target.name} (하위 포함)" : target.name;
                string detail = IsSearching
                    ? $"필드 {_matchedFieldCount}개 / 항목 {_entries.Count}개"
                    : $"항목 {_entries.Count}개";

                EditorGUILayout.LabelField($"{scope} - {detail}", EditorStyles.miniBoldLabel);

                if (!IsSearching && GUILayout.Button("모두 펼치기", EditorStyles.miniButtonLeft, GUILayout.Width(72f)))
                    SetAllExpanded(true);
                if (!IsSearching && GUILayout.Button("모두 접기", EditorStyles.miniButtonRight, GUILayout.Width(64f)))
                    SetAllExpanded(false);
            }

            if (_isBudgetExceeded)
            {
                EditorGUILayout.HelpBox(
                    "필드가 너무 많아 일부만 검색했습니다. '자식 포함'을 끄거나 검색어를 좁혀 주세요.",
                    MessageType.Warning);
            }

            foreach (string owner in _missingScriptOwners)
                EditorGUILayout.HelpBox($"'{owner}'에 Missing Script가 있어 건너뛰었습니다.", MessageType.Warning);

            if (_entries.Count == 0)
            {
                EditorGUILayout.HelpBox(IsSearching ? "일치하는 필드가 없습니다." : "표시할 컴포넌트가 없습니다.",
                    MessageType.None);
            }
        }

        private void SetAllExpanded(bool isExpanded)
        {
            foreach (ComponentEntry entry in _entries)
            {
                entry.IsExpanded = isExpanded;
                if (entry.Target != null)
                    _expandedStateByInstanceId[entry.Target.GetInstanceID()] = isExpanded;
            }
        }

        private void DrawEntries()
        {
            float viewWidth = position.width - VerticalScrollBarWidth;
            float contentWidth = Mathf.Max(viewWidth, MinContentWidth);

            using var scrollScope = new EditorGUILayout.ScrollViewScope(_scroll);
            _scroll = scrollScope.scrollPosition;

            // labelWidth와 wideMode는 전역 상태라 다른 에디터 GUI에 새지 않도록 반드시 되돌림.
            float previousLabelWidth = EditorGUIUtility.labelWidth;
            bool previousWideMode = EditorGUIUtility.wideMode;
            EditorGUIUtility.labelWidth =
                Mathf.Clamp(contentWidth * LabelWidthRatio, MinLabelWidth, MaxLabelWidth);
            EditorGUIUtility.wideMode = contentWidth >= WideModeMinWidth;

            try
            {
                // 내용에 하한 폭을 주면 창이 더 좁을 때 잘리는 대신 가로 스크롤바가 생김.
                using (new EditorGUILayout.VerticalScope(GUILayout.Width(contentWidth)))
                {
                    for (int i = 0; i < _entries.Count; i++)
                    {
                        ComponentEntry entry = _entries[i];

                        // 플레이 모드 전환이나 파괴로 대상이 사라지면 다음 프레임에 다시 수집함.
                        if (entry.Target == null)
                        {
                            RequestRebuild();
                            continue;
                        }

                        DrawEntry(entry);
                    }
                }
            }
            finally
            {
                EditorGUIUtility.labelWidth = previousLabelWidth;
                EditorGUIUtility.wideMode = previousWideMode;
            }
        }

        private void DrawEntry(ComponentEntry entry)
        {
            using (new EditorGUILayout.VerticalScope(EditorStyles.helpBox))
            {
                DrawEntryHeader(entry);

                if (!entry.IsExpanded)
                    return;

                if (entry.IsRenderFailed)
                {
                    EditorGUILayout.HelpBox(
                        "이 항목을 그리는 중 예외가 발생해 표시를 중단했습니다. 창을 다시 열면 재시도합니다.",
                        MessageType.Warning);
                    return;
                }

                EditorGUI.indentLevel++;
                try
                {
                    // 임포트된 모델의 내용이나 빌트인 리소스는 저장되지 않는 편집을 막음.
                    using (new EditorGUI.DisabledScope(IsReadOnly(entry.Target)))
                    {
                        if (IsSearching)
                            DrawMatchedFields(entry);
                        else
                            DrawFullInspector(entry);
                    }
                }
                catch (ExitGUIException)
                {
                    // 오브젝트 피커 등이 정상적으로 GUI를 빠져나가는 경로이므로 삼키면 안 됨.
                    throw;
                }
                catch (System.Exception exception)
                {
                    // 인스펙터 하나가 창 전체를 망가뜨리지 않도록 해당 항목만 차단함.
                    // 이번 프레임의 GUILayout 스택은 이미 깨졌지만 다음 프레임부터는 건너뜀.
                    entry.IsRenderFailed = true;
                    UnityEngine.Debug.LogError(exception);
                }
                finally
                {
                    EditorGUI.indentLevel--;
                }
            }
        }

        private void DrawEntryHeader(ComponentEntry entry)
        {
            using (new EditorGUILayout.HorizontalScope())
            {
                bool isExpanded = EditorGUILayout.Foldout(entry.IsExpanded, entry.Header, true,
                    EditorStyles.foldoutHeader);
                if (isExpanded != entry.IsExpanded)
                {
                    entry.IsExpanded = isExpanded;

                    // 검색 모드의 접기는 결과를 잠깐 치우는 임시 조작이라 전체 보기 기억에 섞지 않음.
                    if (!IsSearching)
                        _expandedStateByInstanceId[entry.Target.GetInstanceID()] = isExpanded;
                }

                GUILayout.FlexibleSpace();
                DrawEnabledToggle(entry.Target);

                if (GUILayout.Button("선택", EditorStyles.miniButton, GUILayout.Width(40f)))
                {
                    Selection.activeObject = entry.Owner;
                    EditorGUIUtility.PingObject(entry.Owner);
                }
            }
        }

        /// <summary>대상이 UnityEngine.Object라 저장할 수 없는 편집을 인스펙터처럼 막아야 함.</summary>
        private static bool IsReadOnly(Object target)
        {
            return (target.hideFlags & HideFlags.NotEditable) != 0;
        }

        /// <summary>Unity 기본 인스펙터 헤더처럼 Behaviour의 활성 상태를 편집함.
        /// 컴포넌트가 아닌 에셋 항목에는 표시할 것이 없음.</summary>
        private void DrawEnabledToggle(Object target)
        {
            if (target is not Behaviour behaviour)
                return;

            using (new EditorGUI.DisabledScope(IsReadOnly(behaviour)))
            {
                EditorGUI.BeginChangeCheck();
                bool isEnabled = GUILayout.Toggle(
                    behaviour.enabled,
                    new GUIContent("", "이 컴포넌트의 활성 상태를 전환한다."),
                    EditorStyles.toggle,
                    GUILayout.Width(18f));
                if (!EditorGUI.EndChangeCheck())
                    return;

                Undo.RecordObject(behaviour, isEnabled ? "컴포넌트 활성화" : "컴포넌트 비활성화");
                behaviour.enabled = isEnabled;

                if (PrefabUtility.IsPartOfPrefabInstance(behaviour))
                    PrefabUtility.RecordPrefabInstancePropertyModifications(behaviour);

                EditorUtility.SetDirty(behaviour);
                RequestRebuild();
            }
        }

        /// <summary>
        /// 인스펙터 디버그 모드와 같은 화면.
        /// 커스텀 인스펙터와 PropertyDrawer를 거치지 않고 직렬화된 내용을 그대로 나열함.
        /// </summary>
        private void DrawDebugInspector(ComponentEntry entry)
        {
            if (entry.SerializedObject == null)
            {
                RequestRebuild();
                return;
            }

            entry.SerializedObject.Update();

            SerializedProperty iterator = entry.SerializedObject.GetIterator();
            for (bool isEnteringChildren = true;
                 iterator.NextVisible(isEnteringChildren);
                 isEnteringChildren = false)
            {
                // Script를 바꾸면 컴포넌트가 통째로 뒤바뀌므로 인스펙터 디버그 뷰와 같이 잠가둠.
                using (new EditorGUI.DisabledScope(iterator.propertyPath == ScriptPropertyPath))
                    EditorGUILayout.PropertyField(iterator, true);
            }

            entry.SerializedObject.ApplyModifiedProperties();
        }

        /// <summary>검색어가 없을 때는 실제 Editor를 그려 커스텀 인스펙터를 그대로 재현함.
        /// 예외 차단은 호출부인 DrawEntry가 맡음.</summary>
        private void DrawFullInspector(ComponentEntry entry)
        {
            // 디버그 모드는 커스텀 인스펙터가 감춘 내용을 보는 것이 목적이라 Editor를 쓰지 않음.
            if (_isDebugMode)
            {
                DrawDebugInspector(entry);
                return;
            }

            if (entry.Editor == null)
                entry.Editor = UnityEditor.Editor.CreateEditor(entry.Target);

            if (entry.Editor == null)
            {
                EditorGUILayout.HelpBox("Editor를 생성하지 못했습니다.", MessageType.Warning);
                return;
            }

            entry.Editor.OnInspectorGUI();
        }

        private void DrawMatchedFields(ComponentEntry entry)
        {
            if (entry.SerializedObject == null)
            {
                RequestRebuild();
                return;
            }

            entry.SerializedObject.Update();

            for (int i = 0; i < entry.Paths.Count; i++)
            {
                string path = entry.Paths[i];
                SerializedProperty property = entry.SerializedObject.FindProperty(path);
                if (property == null)
                {
                    RequestRebuild();
                    continue;
                }

                DrawParentBreadcrumb(path);
                EditorGUILayout.PropertyField(property, true);
            }

            entry.SerializedObject.ApplyModifiedProperties();
        }

        /// <summary>중첩 필드는 어느 부모 아래에 있는지 보여야 값을 오해하지 않음.</summary>
        private static void DrawParentBreadcrumb(string path)
        {
            int lastDot = path.LastIndexOf('.');
            if (lastDot < 0)
                return;

            string parent = path.Substring(0, lastDot).Replace(".Array.data", "");
            EditorGUILayout.LabelField(parent, EditorStyles.miniLabel);
        }

        // -- 수집 ----------------------------------------------------------
        private void RebuildEntries(Object target)
        {
            BeginRebuild();

            try
            {
                _queryTokens = BuildQueryTokens(_query);

                if (target == null)
                    return;

                // GameObject만 컴포넌트로 쪼갤 수 있고, 그 밖의 에셋은 자기 자신이 항목 하나임.
                if (target is GameObject targetObject)
                    CollectComponents(targetObject);
                else
                    AddEntry(target, target, isDefaultExpanded: true);
            }
            finally
            {
                EndRebuild();
            }
        }

        private void CollectComponents(GameObject targetObject)
        {
            foreach (GameObject owner in EnumerateOwners(targetObject))
            {
                if (_isBudgetExceeded)
                    return;

                Component[] components = owner.GetComponents<Component>();
                foreach (Component component in components)
                {
                    if (_isBudgetExceeded)
                        return;

                    if (component == null)
                    {
                        // GetComponents는 스크립트가 유실된 슬롯을 null로 돌려줌.
                        if (!_missingScriptOwners.Contains(owner.name))
                            _missingScriptOwners.Add(owner.name);
                        continue;
                    }

                    AddEntry(component, owner, isDefaultExpanded: owner == targetObject);
                }
            }
        }

        private void AddEntry(Object inspected, Object owner, bool isDefaultExpanded)
        {
            if (IsSearching)
                AddSearchedEntry(inspected, owner);
            else
                AddFullEntry(inspected, owner, isDefaultExpanded);
        }

        /// <summary>
        /// 기존 항목을 재사용 후보로 옮김.
        /// 만들어 둔 Editor를 그대로 넘겨받아야 커스텀 인스펙터의 폴드아웃과 편집 상태가 재수집으로 초기화되지 않음.
        /// </summary>
        private void BeginRebuild()
        {
            foreach (ComponentEntry entry in _entries)
            {
                if (entry.Target == null)
                {
                    ReleaseEntry(entry);
                    continue;
                }

                _reusableEntries[entry.Target.GetInstanceID()] = entry;
            }

            _entries.Clear();
            _missingScriptOwners.Clear();
            _matchedFieldCount = 0;
            _scannedPropertyCount = 0;
            _isBudgetExceeded = false;
        }

        /// <summary>이번 수집에서 다시 쓰이지 않은 항목을 정리함.</summary>
        private void EndRebuild()
        {
            foreach (ComponentEntry entry in _reusableEntries.Values)
                ReleaseEntry(entry);

            _reusableEntries.Clear();
        }

        private ComponentEntry TakeEntry(Object inspected, Object owner)
        {
            int instanceId = inspected.GetInstanceID();
            if (_reusableEntries.TryGetValue(instanceId, out ComponentEntry entry))
            {
                _reusableEntries.Remove(instanceId);
                entry.Owner = owner;
                entry.Paths.Clear();

                // IsRenderFailed는 일부러 유지함.
                // 재수집마다 초기화하면 같은 예외가 반복되면서 GUILayout 스택이 계속 깨짐.
                return entry;
            }

            return new ComponentEntry
            {
                Target = inspected,
                Owner = owner,

                // 새로 잡힌 항목은 펼쳐서 보여줌. 전체 보기는 뒤에서 기억된 상태로 덮어씀.
                IsExpanded = true,
            };
        }

        private IEnumerable<GameObject> EnumerateOwners(GameObject targetObject)
        {
            if (!_isIncludingChildren)
            {
                yield return targetObject;
                yield break;
            }

            Transform[] transforms = targetObject.GetComponentsInChildren<Transform>(true);
            foreach (Transform transform in transforms)
                yield return transform.gameObject;
        }

        /// <summary>전체 보기 항목. 자식 컴포넌트는 접어 두어 Editor 생성 비용을 미룸.</summary>
        private void AddFullEntry(Object inspected, Object owner, bool isDefaultExpanded)
        {
            ComponentEntry entry = TakeEntry(inspected, owner);

            // 검색용 SerializedObject는 그대로 둠.
            // 검색으로 되돌아올 때 재사용되고, 여기서 없애면 Unity가 캐시한 SerializedProperty가 무효화됨.
            // 디버그 모드는 Editor 대신 이 SerializedObject로 직접 그리므로 여기서 준비함.
            if (_isDebugMode)
                entry.SerializedObject = PrepareSerializedObject(entry, inspected);

            entry.Header = BuildHeaderContent(inspected, owner);
            entry.IsExpanded = ResolveExpandedState(inspected, isDefaultExpanded);
            _entries.Add(entry);
        }

        private bool ResolveExpandedState(Object inspected, bool isDefaultExpanded)
        {
            if (_expandedStateByInstanceId.TryGetValue(inspected.GetInstanceID(), out bool isExpanded))
                return isExpanded;

            return isDefaultExpanded;
        }

        private void AddSearchedEntry(Object inspected, Object owner)
        {
            ComponentEntry entry = TakeEntry(inspected, owner);
            entry.SerializedObject = PrepareSerializedObject(entry, inspected);

            CollectMatchedPaths(entry.SerializedObject);

            if (_matchedPaths.Count == 0)
            {
                ReleaseEntry(entry);
                return;
            }

            // 부모가 이미 걸렸으면 자식은 부모 렌더링에 포함되므로 따로 그리지 않음.
            foreach (string path in _matchedPaths)
            {
                if (!HasMatchedAncestor(path))
                    entry.Paths.Add(path);
            }

            entry.Header = BuildHeaderContent(inspected, owner);
            _matchedFieldCount += entry.Paths.Count;
            _entries.Add(entry);
        }

        /// <summary>검색어에 걸리는 프로퍼티 경로를 순회 순서대로 모음.
        /// 이 순서가 곧 인스펙터의 선언 순서라 따로 정렬하지 않음.</summary>
        private void CollectMatchedPaths(SerializedObject serializedObject)
        {
            _matchedPaths.Clear();
            _matchedPathSet.Clear();

            SerializedProperty iterator = serializedObject.GetIterator();

            // NextVisible은 접힌 폴드아웃 내부를 건너뛰므로, 숨은 필드까지 찾으려면 Next로 전체를 훑어야 함.
            while (iterator.Next(true))
            {
                if (++_scannedPropertyCount > PropertyScanBudget)
                {
                    _isBudgetExceeded = true;
                    break;
                }

                if (iterator.propertyPath == ScriptPropertyPath)
                    continue;

                // 배열 크기는 요소와 한 덩어리로 그려지므로 따로 뽑으면 ReorderableList 렌더링과 어긋남.
                if (iterator.propertyPath.EndsWith(ArraySizeSuffix, System.StringComparison.Ordinal))
                    continue;

                if (!IsMatch(iterator))
                    continue;

                _matchedPaths.Add(iterator.propertyPath);
                _matchedPathSet.Add(iterator.propertyPath);
            }
        }

        /// <summary>
        /// 재사용한 SerializedObject를 최신 상태와 현재 디버그 모드로 맞춰서 돌려줌.
        /// 새로 만들지 않고 재사용해야 Unity가 캐시한 SerializedProperty가 무효화되지 않음.
        /// </summary>
        private SerializedObject PrepareSerializedObject(ComponentEntry entry, Object inspected)
        {
            SerializedObject serializedObject = entry.SerializedObject ?? new SerializedObject(inspected);
            ApplyInspectorMode(serializedObject);
            serializedObject.Update();
            return serializedObject;
        }

        /// <summary>
        /// SerializedObject.inspectorMode가 internal이라 리플렉션으로만 켤 수 있음.
        /// Unity 버전이 바뀌어 프로퍼티를 못 찾으면 일반 모드로 두고 한 번만 알림.
        /// </summary>
        private void ApplyInspectorMode(SerializedObject serializedObject)
        {
            if (InspectorModeProperty == null)
            {
                if (_isDebugMode && !_isInspectorModeWarned)
                {
                    _isInspectorModeWarned = true;
                    UnityEngine.Debug.LogWarning(
                        "SerializedObject.inspectorMode를 찾지 못해 디버그 모드를 적용하지 못했습니다. Unity 버전 변경을 확인하세요.");
                }

                return;
            }

            InspectorModeProperty.SetValue(serializedObject,
                _isDebugMode ? InspectorMode.Debug : InspectorMode.Normal);
        }

        private GUIContent BuildHeaderContent(Object inspected, Object owner)
        {
            System.Type type = inspected.GetType();

            // 에셋 항목은 타입 이름만으로 어느 파일인지 알 수 없어 에셋 이름을 함께 보여줌.
            string title = ReferenceEquals(inspected, owner) ? $"{inspected.name}   ({type.Name})" : type.Name;

            // 하위 계층까지 훑으면 같은 타입이 여러 번 나오므로 어느 GameObject 것인지 밝힘.
            if (_isIncludingChildren && owner != null && !ReferenceEquals(inspected, owner))
                title += $"   ({owner.name})";

            if (IsReadOnly(inspected))
                title += "   [읽기 전용]";

            // ObjectContent가 돌려주는 GUIContent는 Unity가 재사용하므로 아이콘만 꺼내 씀.
            Texture icon = EditorGUIUtility.ObjectContent(inspected, type).image;
            return new GUIContent(title, icon);
        }

        private bool HasMatchedAncestor(string path)
        {
            int cut = path.LastIndexOf('.');
            while (cut > 0)
            {
                string parent = path.Substring(0, cut);
                if (_matchedPathSet.Contains(parent))
                    return true;

                cut = parent.LastIndexOf('.');
            }

            return false;
        }

        /// <summary>displayName과 값 문자열은 만드는 비용이 커서 name에서 걸리지 않을 때만 꺼냄.</summary>
        private bool IsMatch(SerializedProperty property)
        {
            string name = property.name;
            string displayName = null;
            string value = null;
            bool isDisplayNameResolved = false;
            bool isValueResolved = false;

            foreach (string token in _queryTokens)
            {
                if (Contains(name, token))
                    continue;

                if (!isDisplayNameResolved)
                {
                    displayName = property.displayName;
                    isDisplayNameResolved = true;
                }

                if (Contains(displayName, token))
                    continue;

                if (!_isSearchingValues)
                    return false;

                if (!isValueResolved)
                {
                    value = PropertyValueToString(property);
                    isValueResolved = true;
                }

                if (!Contains(value, token))
                    return false;
            }

            return true;
        }

        private static bool Contains(string source, string token)
        {
            return !string.IsNullOrEmpty(source) &&
                   source.IndexOf(token, System.StringComparison.OrdinalIgnoreCase) >= 0;
        }

        private static string[] BuildQueryTokens(string query)
        {
            if (string.IsNullOrWhiteSpace(query))
                return System.Array.Empty<string>();

            return query.Split(new[] { ' ', '\t' }, System.StringSplitOptions.RemoveEmptyEntries);
        }

        private static string PropertyValueToString(SerializedProperty property)
        {
            switch (property.propertyType)
            {
                case SerializedPropertyType.ArraySize:
                    return property.intValue.ToString();
                case SerializedPropertyType.LayerMask:
                    return LayerMaskValueToString(property);
                case SerializedPropertyType.Integer:
                    return IntegerValueToString(property);
                case SerializedPropertyType.Boolean:
                    return property.boolValue.ToString();
                case SerializedPropertyType.Float:
                    return FloatValueToString(property);
                case SerializedPropertyType.String:
                    return property.stringValue;
                case SerializedPropertyType.Color:
                    return property.colorValue.ToString();
                case SerializedPropertyType.ObjectReference:
                    return ObjectReferenceValueToString(property);
                case SerializedPropertyType.Enum:
                    return EnumValueToString(property);
                case SerializedPropertyType.Vector2:
                    return property.vector2Value.ToString();
                case SerializedPropertyType.Vector3:
                    return property.vector3Value.ToString();
                case SerializedPropertyType.Vector4:
                    return property.vector4Value.ToString();
                case SerializedPropertyType.Quaternion:
                    return property.quaternionValue.eulerAngles.ToString();
                case SerializedPropertyType.Rect:
                    return property.rectValue.ToString();
                case SerializedPropertyType.Bounds:
                    return property.boundsValue.ToString();
                case SerializedPropertyType.ManagedReference:
                    return property.managedReferenceFullTypename;
                default:
                    return null;
            }
        }

        /// <summary>long과 ulong도 Integer로 들어오므로 intValue로 읽으면 값이 잘림.</summary>
        private static string IntegerValueToString(SerializedProperty property)
        {
            return property.numericType == SerializedPropertyNumericType.UInt64
                ? property.ulongValue.ToString()
                : property.longValue.ToString();
        }

        /// <summary>float를 doubleValue로 읽으면 0.3이 0.30000001192092896으로 늘어나 값 검색이 어긋남.</summary>
        private static string FloatValueToString(SerializedProperty property)
        {
            return property.numericType == SerializedPropertyNumericType.Double
                ? property.doubleValue.ToString("R")
                : property.floatValue.ToString("R");
        }

        /// <summary>enum 값을 인스펙터 표기에 맞춰 만듦.</summary>
        private static string EnumValueToString(SerializedProperty property)
        {
            // flags enum의 enumValueIndex는 항목 순번이 아니라 비트 조합이라 이름 표에 그대로 넣을 수 없음.
            // 실제 enum 값을 꺼내면 "A, B" 같은 조합 표기까지 그대로 얻음.
            if (property.boxedValue is System.Enum enumValue &&
                enumValue.GetType().IsDefined(typeof(System.FlagsAttribute), false))
                return enumValue.ToString();

            // enumValueIndex는 유실된 항목에서 범위를 벗어날 수 있어 방어함.
            string[] names = property.enumDisplayNames;
            int index = property.enumValueIndex;
            return index >= 0 && index < names.Length ? names[index] : property.intValue.ToString();
        }

        /// <summary>마스크 정수로는 찾기 어려워 인스펙터에 보이는 레이어 이름으로 만듦.</summary>
        private static string LayerMaskValueToString(SerializedProperty property)
        {
            int mask = property.intValue;
            if (mask == 0)
                return "Nothing";

            if (mask == ~0)
                return "Everything";

            LayerNameBuilder.Clear();
            for (int layer = 0; layer < 32; ++layer)
            {
                if ((mask & (1 << layer)) == 0)
                    continue;

                string layerName = LayerMask.LayerToName(layer);
                if (string.IsNullOrEmpty(layerName))
                    continue;

                if (LayerNameBuilder.Length > 0)
                    LayerNameBuilder.Append(", ");

                LayerNameBuilder.Append(layerName);
            }

            // 이름 없는 레이어만 켜져 있으면 마스크 값이라도 남김.
            return LayerNameBuilder.Length > 0 ? LayerNameBuilder.ToString() : mask.ToString();
        }

        /// <summary>대상 이름만으로는 타입과 Missing 참조를 구분할 수 없어 인스펙터 표기에 맞춰 만듦.</summary>
        private static string ObjectReferenceValueToString(SerializedProperty property)
        {
            Object value = property.objectReferenceValue;
            if (value != null)
                return $"{value.name} ({value.GetType().Name})";

            // 대상이 사라진 슬롯은 빈 슬롯과 달리 인스펙터가 Missing으로 그림.
            return property.objectReferenceInstanceIDValue != 0 ? "Missing" : "None";
        }

        /// <summary>
        /// 더 쓰지 않는 항목을 놓아줌.
        /// SerializedObject는 Dispose하지 않고 참조만 끊음.
        /// Unity의 PropertyHandler와 ReorderableList가 SerializedProperty를 프레임 너머로 캐시하고 있어,
        /// 명시적으로 Dispose하면 그쪽에서 "SerializedObject has been Disposed" 예외가 남.
        /// </summary>
        private static void ReleaseEntry(ComponentEntry entry)
        {
            entry.SerializedObject = null;

            // Editor는 UnityEngine.Object라서 명시적으로 파괴하지 않으면 누수됨.
            if (entry.Editor != null)
            {
                UnityEngine.Object.DestroyImmediate(entry.Editor);
                entry.Editor = null;
            }
        }

        private void ClearEntries()
        {
            foreach (ComponentEntry entry in _entries)
                ReleaseEntry(entry);

            foreach (ComponentEntry entry in _reusableEntries.Values)
                ReleaseEntry(entry);

            _entries.Clear();
            _reusableEntries.Clear();
            _missingScriptOwners.Clear();
            _matchedPaths.Clear();
            _matchedPathSet.Clear();
            _matchedFieldCount = 0;
            _scannedPropertyCount = 0;
            _isBudgetExceeded = false;
        }
    }
}
