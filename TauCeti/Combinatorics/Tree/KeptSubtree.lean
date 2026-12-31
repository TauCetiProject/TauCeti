/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.LocallyFinite
public import TauCeti.MeasureTheory.MeasurableSpace.List
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Intervals
import Mathlib.Data.List.Nodup

/-!
# Kept subtrees of locally finite plane trees

Given a set of addresses to keep, retain the root and every vertex whose non-root prefixes
all belong to that set. Renumber the children of each retained vertex in increasing order.
The resulting tree is again in Ulam–Harris form. This construction applies both to the open
cluster in bond percolation and to the subtree of vertices with infinite lines of descent.
See Lyons and Peres, *Probability on Trees and Networks*, Propositions 5.9 and 5.28.

* `LocallyFiniteTree.keptAddress_bijOn` identifies the vertices before and after renumbering.
* `LocallyFiniteTree.child_keptTree` describes the subtrees at the children of the new root, and
  `LocallyFiniteTree.ofFn_child_keptTree` lists all of them.
* `LocallyFiniteTree.keptTree_congr`: the kept tree only depends on which non-root vertices are
  kept.
* `LocallyFiniteTree.measurable_keptTree` gives joint measurability in the tree and the set of
  addresses to keep, and `LocallyFiniteTree.measurable_keptTree_foldl_child` measurability in the
  tree when the kept vertices are those whose subtree lies in a given measurable set.
-/

public section

open MeasureTheory

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree) (keep : Set (List ℕ))

/-- The original indices of the children at `x` that belong to `keep`, in increasing order. -/
noncomputable def keptChildren (x : List ℕ) : List ℕ := by
  classical
  exact (List.Ico 1 (T.val x + 1)).filter fun j ↦ decide (x ++ [j] ∈ keep)

/-- The kept children of `x` are the letters `1, …, d(x)`, filtered by membership of the child in
`keep`. -/
theorem keptChildren_def [DecidablePred (· ∈ keep)] (x : List ℕ) :
    T.keptChildren keep x = (List.range' 1 (T.val x)).filter (x ++ [·] ∈ keep) := by
  simp only [keptChildren, List.Ico, Nat.add_sub_cancel]
  congr!

/-- The kept children of the root are the letters `1, …, d` for `d` the number of children of the
root, filtered by membership of the child in `keep`. -/
theorem keptChildren_nil_eq_filter_ofFn [DecidablePred (· ∈ keep)] :
    T.keptChildren keep [] =
      (List.ofFn fun i : Fin T.rootDegree ↦ (i : ℕ) + 1).filter ([·] ∈ keep) := by
  have hrange : List.range' 1 (T.val []) = List.ofFn fun i : Fin T.rootDegree ↦ (i : ℕ) + 1 := by
    rw [← rootDegree_eq]
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [add_comm]
  simp [keptChildren_def, hrange]

/-- A child index is listed exactly when the child lies in the prescribed set. -/
@[simp] theorem mem_keptChildren {x : List ℕ} {j : ℕ} :
    j ∈ T.keptChildren keep x ↔ 1 ≤ j ∧ j ≤ T.val x ∧ x ++ [j] ∈ keep := by
  classical
  simp [keptChildren, and_assoc]

/-- The surviving children retain the order of their original indices. -/
theorem pairwise_lt_keptChildren (x : List ℕ) :
    (T.keptChildren keep x).Pairwise (· < ·) := by
  classical
  exact (List.Ico.pairwise_lt _ _).filter _

/-- Read a renumbered address in the original tree by selecting the retained child at each
successive rank. The correspondence on vertices is given by `keptAddress_bijOn`. -/
noncomputable def keptAddress (u : List ℕ) : List ℕ :=
  u.foldl (fun x j ↦ x ++ [(T.keptChildren keep x).getD (j - 1) 0]) []

/-- Renumbering leaves the root address unchanged. -/
@[simp] theorem keptAddress_nil : T.keptAddress keep [] = [] := (rfl)

/-- Reading a one-letter extension selects the corresponding original child. -/
@[simp] theorem keptAddress_append_singleton (u : List ℕ) (j : ℕ) :
    T.keptAddress keep (u ++ [j]) =
      T.keptAddress keep u ++ [(T.keptChildren keep (T.keptAddress keep u)).getD (j - 1) 0] := by
  rw [keptAddress, List.foldl_append]
  rfl

/-- Original and renumbered addresses have the same depth. -/
@[simp] theorem length_keptAddress (u : List ℕ) : (T.keptAddress keep u).length = u.length := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u j ih => simp [ih]

/-- The subtree obtained by retaining the vertices whose non-root prefixes belong to `keep`
and renumbering retained children in increasing order. The root is always retained. -/
noncomputable def keptTree : LocallyFiniteTree :=
  prune fun u ↦ (T.keptChildren keep (T.keptAddress keep u)).length

/-- The kept tree is obtained by pruning the degree function that counts the kept children
at the original address. -/
theorem keptTree_def :
    T.keptTree keep = prune fun u ↦ (T.keptChildren keep (T.keptAddress keep u)).length := (rfl)

/-- At a renumbered vertex, the degree is the number of kept children of its original vertex. -/
theorem val_keptTree_of_isVertex {u : List ℕ} (hu : (T.keptTree keep).IsVertex u) :
    (T.keptTree keep).val u = (T.keptChildren keep (T.keptAddress keep u)).length := by
  rw [keptTree_def, isVertex_prune] at hu
  simp [keptTree_def, hu]

/-- The root degree counts the retained children of the original root. -/
@[simp] theorem rootDegree_keptTree :
    (T.keptTree keep).rootDegree = (T.keptChildren keep []).length := by
  simp [keptTree_def]

/-- A child rank in the kept tree ranges over the list of retained children of the original
parent. -/
theorem isVertex_keptTree_append_singleton {u : List ℕ} {j : ℕ} :
    (T.keptTree keep).IsVertex (u ++ [j]) ↔
      (T.keptTree keep).IsVertex u ∧ 1 ≤ j ∧
        j ≤ (T.keptChildren keep (T.keptAddress keep u)).length := by
  simp only [keptTree_def, isVertex_prune, isAddress_append_singleton]

/-- Every renumbered vertex comes from an original vertex whose non-root prefixes are kept. -/
private theorem keptAddress_mapsTo :
    Set.MapsTo (T.keptAddress keep) {u | (T.keptTree keep).IsVertex u}
      {x | T.IsVertex x ∧ ∀ y, y <+: x → y ≠ [] → y ∈ keep} := by
  intro u
  simp only [Set.mem_ofPred_eq]
  induction u using List.reverseRecOn with
  | nil => simp [List.prefix_nil]
  | append_singleton u j ih =>
    intro hu
    obtain ⟨hu, hj, hj'⟩ := (T.isVertex_keptTree_append_singleton keep).1 hu
    obtain ⟨hx, hprefix⟩ := ih hu
    have hmem : (T.keptChildren keep (T.keptAddress keep u)).getD (j - 1) 0 ∈
        T.keptChildren keep (T.keptAddress keep u) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    obtain ⟨hk, hk', hkeep⟩ := (T.mem_keptChildren keep).1 hmem
    rw [keptAddress_append_singleton]
    refine ⟨isVertex_append_singleton.2 ⟨hx, hk, hk'⟩, fun y hy hne ↦ ?_⟩
    rcases List.prefix_concat_iff.1 hy with rfl | hy
    · exact hkeep
    · exact hprefix y hy hne

/-- Every kept original vertex has a renumbered address. -/
private theorem keptAddress_surjOn :
    Set.SurjOn (T.keptAddress keep) {u | (T.keptTree keep).IsVertex u}
      {x | T.IsVertex x ∧ ∀ y, y <+: x → y ≠ [] → y ∈ keep} := by
  intro x
  simp only [Set.mem_ofPred_eq]
  induction x using List.reverseRecOn with
  | nil => exact fun _ ↦ ⟨[], isVertex_nil, T.keptAddress_nil keep⟩
  | append_singleton x k ih =>
    rintro ⟨hxk, hprefix⟩
    obtain ⟨hx, hk, hk'⟩ := isVertex_append_singleton.1 hxk
    obtain ⟨u, hu, rfl⟩ :=
      ih ⟨hx, fun y hy ↦ hprefix y (hy.trans (List.prefix_append x [k]))⟩
    have hmem : k ∈ T.keptChildren keep (T.keptAddress keep u) :=
      (T.mem_keptChildren keep).2 ⟨hk, hk', hprefix _ List.prefix_rfl (by simp)⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨u ++ [i + 1], (T.isVertex_keptTree_append_singleton keep).2 ⟨hu, by omega, hi⟩, ?_⟩
    rw [keptAddress_append_singleton, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, hget]

/-- Different renumbered vertices have different original addresses. -/
private theorem keptAddress_injOn :
    Set.InjOn (T.keptAddress keep) {u | (T.keptTree keep).IsVertex u} := by
  intro u hu v hv huv
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    exact (List.length_eq_zero_iff.1 (by simpa using (congrArg List.length huv).symm)).symm
  | append_singleton u j ih =>
    cases v using List.reverseRecOn with
    | nil => simpa using congrArg List.length huv
    | append_singleton v k =>
      obtain ⟨hu, hj, hj'⟩ := (T.isVertex_keptTree_append_singleton keep).1 hu
      obtain ⟨hv, hk, hk'⟩ := (T.isVertex_keptTree_append_singleton keep).1 hv
      rw [keptAddress_append_singleton, keptAddress_append_singleton] at huv
      obtain ⟨heq, hindex⟩ := List.append_inj' huv (by simp)
      obtain rfl := ih hu hv heq
      have hnodup : (T.keptChildren keep (T.keptAddress keep u)).Nodup :=
        (T.pairwise_lt_keptChildren keep _).nodup
      have hjlt : j - 1 < (T.keptChildren keep (T.keptAddress keep u)).length := by omega
      have hklt : k - 1 < (T.keptChildren keep (T.keptAddress keep u)).length := by omega
      simp only [List.singleton_inj, List.getD_eq_getElem _ _ hjlt,
        List.getD_eq_getElem _ _ hklt] at hindex
      have hsub : j - 1 = k - 1 := hnodup.getElem_inj_iff.1 hindex
      have : j = k := by omega
      simp [this]

/-- The original-address map is a bijection from the vertices of the kept tree to the original
vertices all of whose non-root prefixes are kept. -/
theorem keptAddress_bijOn :
    Set.BijOn (T.keptAddress keep) {u | (T.keptTree keep).IsVertex u}
      {x | T.IsVertex x ∧ ∀ y, y <+: x → y ≠ [] → y ∈ keep} :=
  ⟨T.keptAddress_mapsTo keep, T.keptAddress_injOn keep, T.keptAddress_surjOn keep⟩

/-- The original-address bijection preserves and reflects the immediate parent relation. -/
theorem exists_keptAddress_eq_append_singleton_iff {u v : List ℕ}
    (hu : (T.keptTree keep).IsVertex u) (hv : (T.keptTree keep).IsVertex v) :
    (∃ i, T.keptAddress keep v = T.keptAddress keep u ++ [i]) ↔ ∃ j, v = u ++ [j] := by
  constructor
  · rintro ⟨i, hi⟩
    cases v using List.reverseRecOn with
    | nil => simp at hi
    | append_singleton v j =>
      rw [keptAddress_append_singleton] at hi
      have heq := (List.append_inj' hi (by simp)).1
      have hvu := (T.keptAddress_bijOn keep).injOn hv.of_append hu heq
      exact ⟨j, by rw [hvu]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, T.keptAddress_append_singleton keep u j⟩

/-- The kept tree is finite exactly when the retained set of original vertices is finite. -/
theorem isFinite_keptTree_iff :
    (T.keptTree keep).IsFinite ↔ {x | T.IsVertex x ∧ ∀ y, y <+: x → y ≠ [] → y ∈ keep}.Finite :=
  isFinite_iff.trans (T.keptAddress_bijOn keep).finite_iff_finite

/-- The child list in a subtree is read by prefixing addresses with the original child index. -/
theorem keptChildren_child (i : ℕ) (u : List ℕ) :
    (T.child i).keptChildren ((i :: ·) ⁻¹' keep) u = T.keptChildren keep (i :: u) := by
  classical
  simp [keptChildren]

/-- Reading an address starting at a renumbered root child first selects its original index
and then reads the rest inside the original subtree at that index. -/
theorem keptAddress_cons (j : ℕ) (u : List ℕ) :
    let i := (T.keptChildren keep []).getD (j - 1) 0
    T.keptAddress keep (j :: u) =
      i :: (T.child i).keptAddress ((i :: ·) ⁻¹' keep) u := by
  dsimp only
  induction u using List.reverseRecOn with
  | nil =>
    simpa only [keptAddress_nil, List.nil_append] using T.keptAddress_append_singleton keep [] j
  | append_singleton u k ih =>
    rw [← List.cons_append, keptAddress_append_singleton, ih, keptAddress_append_singleton,
      keptChildren_child, List.cons_append]

/-- The subtree at a valid kept child is obtained by applying the keep rule in the corresponding
original subtree, with the original child index prefixed to addresses in that rule. -/
theorem child_keptTree {j : ℕ} (hj : (T.keptTree keep).IsVertex [j]) :
    let i := (T.keptChildren keep []).getD (j - 1) 0
    (T.keptTree keep).child j = (T.child i).keptTree ((i :: ·) ⁻¹' keep) := by
  dsimp only
  have hj' := isVertex_singleton.1 hj
  rw [T.rootDegree_keptTree keep] at hj'
  rw [T.keptTree_def keep, child_prune (by simpa only [keptAddress_nil] using hj'), keptTree_def]
  congr 1
  funext u
  rw [keptAddress_cons, keptChildren_child]

/-- The subtrees at the children of the root of the kept tree, in order, are the kept subtrees of
the original subtrees at the kept children of the root. This is `child_keptTree` for all the
children at once. -/
theorem ofFn_child_keptTree :
    List.ofFn (fun l : Fin (T.keptTree keep).rootDegree ↦ (T.keptTree keep).child ((l : ℕ) + 1)) =
      (T.keptChildren keep []).map fun i ↦ (T.child i).keptTree ((i :: ·) ⁻¹' keep) := by
  refine List.ext_getElem (by simp) fun l hl hl' ↦ ?_
  have hl : l < (T.keptTree keep).rootDegree := by simpa using hl
  have hl' : l < (T.keptChildren keep []).length := by simpa using hl'
  rw [List.getElem_ofFn, List.getElem_map,
    T.child_keptTree keep (isVertex_singleton.2 ⟨by omega, by simpa using hl⟩),
    Nat.add_sub_cancel, List.getD_eq_getElem _ _ hl']

variable {T keep} in
/-- The kept tree only depends on which non-root vertices are kept. -/
theorem keptTree_congr {keep' : Set (List ℕ)}
    (h : ∀ x, T.IsVertex x → x ≠ [] → (x ∈ keep ↔ x ∈ keep')) :
    T.keptTree keep = T.keptTree keep' := by
  classical
  have hchildren (x : List ℕ) (hx : T.IsVertex x) :
      T.keptChildren keep x = T.keptChildren keep' x := by
    rw [keptChildren_def, keptChildren_def]
    refine List.filter_congr fun j hj ↦ decide_eq_decide.2 (h _ ?_ (by simp))
    rw [List.mem_range'_1] at hj
    exact isVertex_append_singleton.2 ⟨hx, hj.1, by omega⟩
  have haddr (u : List ℕ) (hu : (T.keptTree keep).IsVertex u) :
      T.keptAddress keep u = T.keptAddress keep' u := by
    induction u using List.reverseRecOn with
    | nil => simp
    | append_singleton u j ih =>
      have hu := hu.of_append
      rw [keptAddress_append_singleton, keptAddress_append_singleton, ← ih hu,
        hchildren _ (T.keptAddress_mapsTo keep hu).1]
  rw [keptTree_def, keptTree_def, prune_eq_prune_iff]
  intro u hu
  have hu : (T.keptTree keep).IsVertex u := by rwa [keptTree_def, isVertex_prune]
  rw [← haddr u hu, hchildren _ (T.keptAddress_mapsTo keep hu).1]

/-- If the keep set contains all non-root vertices, the kept tree is the original tree. -/
theorem keptTree_eq_self (hkeep : ∀ x, T.IsVertex x → x ≠ [] → x ∈ keep) :
    T.keptTree keep = T := by
  classical
  have hchildren (x : List ℕ) (hx : T.IsVertex x) :
      T.keptChildren keep x = List.Ico 1 (T.val x + 1) := by
    rw [keptChildren, List.filter_eq_self]
    intro j hj
    obtain ⟨hj, hj'⟩ := List.Ico.mem.1 hj
    simpa only [decide_eq_true_eq] using
      hkeep _ (isVertex_append_singleton.2 ⟨hx, hj, Nat.le_of_lt_succ hj'⟩) (by simp)
  have haddr (x : List ℕ) (hx : T.IsVertex x) :
      (T.keptTree keep).IsVertex x ∧ T.keptAddress keep x = x := by
    induction x using List.reverseRecOn with
    | nil => simp
    | append_singleton x j ih =>
      obtain ⟨hx, hj, hj'⟩ := isVertex_append_singleton.1 hx
      obtain ⟨hvertex, haddr⟩ := ih hx
      constructor
      · rw [isVertex_keptTree_append_singleton, haddr, hchildren x hx]
        simpa using And.intro hvertex (And.intro hj hj')
      · rw [keptAddress_append_singleton, haddr, hchildren x hx]
        have hlt : j - 1 < (List.Ico 1 (T.val x + 1)).length := by
          simp
          omega
        rw [List.getD_eq_getElem _ _ hlt]
        simp [List.Ico, Nat.add_sub_of_le hj]
  refine Subtype.ext (funext fun u ↦ val_eq_of_forall_prefix_val_eq fun x _ hx ↦ ?_)
  obtain ⟨hvertex, haddr⟩ := haddr x hx
  rw [val_keptTree_of_isVertex _ _ hvertex, haddr, hchildren x hx]
  simp

/-! ### Measurability -/

/-- The retained children at a fixed address are jointly measurable in the tree and the set of
addresses to keep. -/
@[fun_prop]
theorem measurable_keptChildren (x : List ℕ) :
    Measurable fun p : LocallyFiniteTree × Set (List ℕ) ↦ p.1.keptChildren p.2 x := by
  classical
  have hfilter (l : List ℕ) :
      Measurable fun s : Set (List ℕ) ↦ l.filter fun j ↦ decide (x ++ [j] ∈ s) := by
    induction l with
    | nil => exact measurable_const
    | cons j l ih =>
      have hcons : Measurable fun s : Set (List ℕ) ↦
          j :: l.filter (fun k ↦ decide (x ++ [k] ∈ s)) :=
        (measurable_of_countable (j :: ·)).comp ih
      simpa only [List.filter_cons, decide_eq_true_eq] using
        hcons.ite (measurableSet_mem (x ++ [j])) ih
  exact Measurable.eval_index
    (g := fun (p : LocallyFiniteTree × Set (List ℕ)) n ↦
      (List.Ico 1 (n + 1)).filter fun j ↦ decide (x ++ [j] ∈ p.2))
    (Measurable.of_eval fun n ↦ (hfilter (List.Ico 1 (n + 1))).comp measurable_snd)
    ((measurable_pi_apply x).comp (measurable_subtypeVal.comp measurable_fst))

/-- The original address of a fixed renumbered word is jointly measurable in the tree and the
set of addresses to keep. -/
@[fun_prop]
theorem measurable_keptAddress (u : List ℕ) :
    Measurable fun p : LocallyFiniteTree × Set (List ℕ) ↦ p.1.keptAddress p.2 u := by
  induction u using List.reverseRecOn with
  | nil => simpa only [keptAddress_nil] using (measurable_const (a := ([] : List ℕ)))
  | append_singleton u j ih =>
    simp only [keptAddress_append_singleton]
    exact Measurable.eval_index
      (g := fun p x ↦ x ++ [(p.1.keptChildren p.2 x).getD (j - 1) 0])
      (Measurable.of_eval fun x ↦
        (measurable_of_countable (fun l : List ℕ ↦ x ++ [l.getD (j - 1) 0])).comp
          (measurable_keptChildren x)) ih

/-- Taking the kept subtree is jointly measurable in the tree and the set of addresses to
keep. -/
@[fun_prop]
theorem measurable_keptTree :
    Measurable fun p : LocallyFiniteTree × Set (List ℕ) ↦ p.1.keptTree p.2 := by
  simp only [keptTree_def]
  refine measurable_prune.comp (Measurable.of_eval fun u ↦ ?_)
  exact Measurable.eval_index (g := fun p x ↦ (p.1.keptChildren p.2 x).length)
    (Measurable.of_eval fun x ↦ measurable_list_length.comp (measurable_keptChildren x))
    (measurable_keptAddress u)

/-- For a measurable set `A` of trees, the tree of the vertices whose subtree is in `A` depends
measurably on the tree. -/
theorem measurable_keptTree_foldl_child {A : Set LocallyFiniteTree} (hA : MeasurableSet A) :
    Measurable fun T : LocallyFiniteTree ↦ T.keptTree {x | x.foldl child T ∈ A} :=
  measurable_keptTree.comp <| measurable_id.prodMk <| measurable_set_iff.2 fun x ↦
    measurableSet_setOfPred.1 (x.measurable_foldl_child hA)

end TauCeti.LocallyFiniteTree
