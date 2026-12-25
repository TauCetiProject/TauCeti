/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.LocalTopology

/-!
# Grafting on locally finite plane trees

Let `T` be a locally finite plane tree and `x` a vertex of `T`. Grafting `S` at `x` replaces the
subtree of `T` rooted at `x` by `S`. The set `T.graftSet x` of all trees obtained in this way
consists of the trees that agree with `T` at every address that does not extend `x`: only the
subtree at `x` is free. For a finite tree `t` with a leaf `x`, this is the set `𝕋(t, x)` of
Abraham–Delmas.

These sets are adapted to trees with one infinite line of descent. Cutting such a tree at its ray's
vertex of depth `h` leaves a finite tree, so for every `h` the tree lies in a set `𝕋(t, x)` with `x`
of depth `h`. Two sets `𝕋(t, x)` are nested, disjoint, or have a single common element, which is a
finite tree. Together with the singletons of finite trees they therefore form a π-system of clopen
sets, which determines convergence in distribution towards a law carried by such trees
(`TauCeti.tendsto_integral_iff_graftSet`).

## Main definitions

* `TauCeti.LocallyFiniteTree.graft T x S`: `T` with its subtree at the vertex `x` replaced by `S`.
* `TauCeti.LocallyFiniteTree.graftSet T x`: the trees obtained from `T` by grafting at `x`.

## Main statements

* `TauCeti.PlaneTree.toLocallyFinite_graft`: grafting finite plane trees agrees with grafting the
  corresponding locally finite trees.
* `TauCeti.PlaneTree.preimage_toLocallyFinite_graftSet`: the finite trees in
  `t.toLocallyFinite.graftSet x` are the grafts of finite trees at `x`.
* `TauCeti.LocallyFiniteTree.mem_graftSet_iff`: a tree lies in `T.graftSet x` exactly when it agrees
  with `T` at every address that does not extend `x`.
* `TauCeti.LocallyFiniteTree.prune_mem_graftSet_iff`: the tree of a degree function `d` lies in
  `T.graftSet x` exactly when `d` has the degrees of `T` at the vertices that do not extend `x`.
* `TauCeti.LocallyFiniteTree.isClopen_graftSet`: `𝕋(t, x)` is clopen for the local topology.
* `TauCeti.LocallyFiniteTree.measurableEmbedding_graft`: grafting at a vertex is a measurable
  embedding.
* `TauCeti.LocallyFiniteTree.graftSet_subset_graftSet` and
  `TauCeti.LocallyFiniteTree.subsingleton_graftSet_inter_graftSet`: intersecting sets `𝕋(t, x)` and
  `𝕋(s, y)` are nested when `x` and `y` are comparable, and have exactly one common element, a
  finite tree, otherwise.
* `TauCeti.LocallyFiniteTree.isPiSystem_graftSet_union_singleton`: the sets `𝕋(t, x)` and the
  singletons of finite trees form a π-system.
* `TauCeti.LocallyFiniteTree.exists_mem_graftSet_of_not_isFinite`: an infinite tree with at most one
  ray lies in some `𝕋(t, x)` with `x` a leaf of the finite tree `t` at any prescribed depth.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §3.1.2 and Lemma 3.4, pp. 15–16.
-/

public section

namespace TauCeti

namespace LocallyFiniteTree

variable {T S : LocallyFiniteTree} {x u : List ℕ}

/-! ### Trees that agree off the extensions of an address -/

/-- If `S` has the degrees of `T` at the vertices of `T` that do not extend `x`, then `S` and `T`
have the same vertices among the addresses that do not extend `x`. -/
theorem isVertex_iff_of_forall_val_eq (h : ∀ u, T.IsVertex u → ¬x <+: u → S.val u = T.val u)
    (hu : ¬x <+: u) : S.IsVertex u ↔ T.IsVertex u :=
  isVertex_iff_of_forall_prefix_val_eq fun v hvu _ hv ↦ h v hv fun hxv ↦ hu (hxv.trans hvu)

/-- If `S` has the degrees of `T` at the vertices of `T` that do not extend `x`, then `x` is a
vertex of both trees or of neither: only the proper prefixes of `x` matter. -/
theorem isVertex_self_iff_of_forall_val_eq
    (h : ∀ u, T.IsVertex u → ¬x <+: u → S.val u = T.val u) : S.IsVertex x ↔ T.IsVertex x :=
  isVertex_iff_of_forall_prefix_val_eq fun v hvx hne hv ↦ h v hv fun hxv ↦
    hne (hvx.eq_of_length_le hxv.length_le)

/-! ### Grafting -/

/-- The degree function of a graft is canonical. -/
private theorem isCanonical_ite_prefix (T : LocallyFiniteTree) (x : List ℕ)
    (S : LocallyFiniteTree) :
    IsCanonical fun u ↦ if T.IsVertex x ∧ x <+: u then S.val (u.drop x.length) else T.val u := by
  refine isCanonical_iff.2 fun u j hj ↦ ?_
  by_cases hx : T.IsVertex x
  · simp only [hx, true_and] at hj ⊢
    by_cases hu : x <+: u
    · rw [ite_eq_left hu] at hj
      rw [ite_eq_left (hu.trans (List.prefix_append u [j])),
        List.drop_append_of_le_length hu.length_le]
      exact isCanonical_iff.1 S.property _ j hj
    · rw [ite_eq_right hu] at hj
      -- a vertex `x` cannot be the missing child `u ++ [j]`
      have hne : ¬x <+: u ++ [j] := fun h ↦ by
        rcases List.prefix_concat_iff.1 h with rfl | h
        · exact hj (isVertex_append_singleton.1 hx).2
        · exact hu h
      rw [ite_eq_right hne]
      exact isCanonical_iff.1 T.property u j hj
  · simp only [hx, false_and, ite_false] at hj ⊢
    exact isCanonical_iff.1 T.property u j hj

/-- `T.graft x S` replaces the subtree of `T` at the vertex `x` by `S`; it is `T` when `x` is not a
vertex. At a leaf `x` this is the grafting `T ⊛ₓ S` of Abraham–Delmas. -/
def graft (T : LocallyFiniteTree) (x : List ℕ) (S : LocallyFiniteTree) : LocallyFiniteTree :=
  ⟨fun u ↦ if T.IsVertex x ∧ x <+: u then S.val (u.drop x.length) else T.val u,
    isCanonical_ite_prefix T x S⟩

/-- The degrees of a graft at a vertex `x`: those of the grafted tree at the extensions of `x`, and
those of the original tree elsewhere. -/
theorem val_graft_apply (hx : T.IsVertex x) (S : LocallyFiniteTree) (u : List ℕ) :
    (T.graft x S).val u = if x <+: u then S.val (u.drop x.length) else T.val u := by
  simp [graft, hx]

/-- Grafting at an address that is not a vertex changes nothing. -/
@[simp] theorem graft_of_not_isVertex (hx : ¬T.IsVertex x) (S : LocallyFiniteTree) :
    T.graft x S = T :=
  Subtype.ext (funext fun u ↦ by simp [graft, hx])

/-- Grafting at `x` does not change the degrees at the addresses that do not extend `x`. -/
@[simp] theorem val_graft_of_not_prefix (T S : LocallyFiniteTree) (hu : ¬x <+: u) :
    (T.graft x S).val u = T.val u := by
  simp [graft, hu]

/-- After grafting `S` at a vertex `x`, the degree at `x ++ v` is the degree of `S` at `v`. -/
@[simp] theorem val_graft_append (hx : T.IsVertex x) (S : LocallyFiniteTree) (v : List ℕ) :
    (T.graft x S).val (x ++ v) = S.val v := by
  simp [val_graft_apply hx]

/-- After grafting `S` at a vertex `x`, the degree at `x` is the root degree of `S`. -/
@[simp] theorem val_graft_self (hx : T.IsVertex x) (S : LocallyFiniteTree) :
    (T.graft x S).val x = S.val [] := by
  simpa using val_graft_append hx S []

/-- After grafting `S` at a vertex `x`, the subtree at `x` is `S`. -/
@[simp] theorem foldl_child_graft_self (hx : T.IsVertex x) (S : LocallyFiniteTree) :
    x.foldl child (T.graft x S) = S :=
  Subtype.ext (funext fun v ↦ by rw [val_foldl_child_apply, val_graft_append hx])

/-- Grafting at `x` the subtree that is already there changes nothing. -/
@[simp] theorem graft_foldl_child_self (T : LocallyFiniteTree) (x : List ℕ) :
    T.graft x (x.foldl child T) = T := by
  by_cases hx : T.IsVertex x
  · refine Subtype.ext (funext fun u ↦ ?_)
    rw [val_graft_apply hx]
    split_ifs with hu
    · rw [val_foldl_child_apply, ← List.prefix_append_drop hu]
    · rfl
  · exact graft_of_not_isVertex hx _

/-- Grafting at the root replaces the whole tree. -/
@[simp] theorem graft_nil (T S : LocallyFiniteTree) : T.graft [] S = S :=
  Subtype.ext (funext fun u ↦ by simp [val_graft_apply])

/-- A finite tree has finitely many vertices that do not extend `x`. -/
theorem IsFinite.finite_setOf_isVertex_not_prefix (hT : T.IsFinite) (x : List ℕ) :
    {u | T.IsVertex u ∧ ¬x <+: u}.Finite :=
  (isFinite_iff.1 hT).subset fun _ hu ↦ hu.1

/-- A graft at a vertex `x` is finite exactly when the original tree has finitely many vertices
that do not extend `x` and the grafted tree is finite. -/
theorem isFinite_graft_iff (hx : T.IsVertex x) (S : LocallyFiniteTree) :
    (T.graft x S).IsFinite ↔ {u | T.IsVertex u ∧ ¬x <+: u}.Finite ∧ S.IsFinite := by
  have hval : ∀ u, ¬x <+: u → (T.graft x S).val u = T.val u := fun u ↦
    val_graft_of_not_prefix T S
  have hx' : (T.graft x S).IsVertex x := (isVertex_self_iff_of_forall_val_eq fun u _ ↦ hval u).2 hx
  have hunion : {u | (T.graft x S).IsVertex u} =
      {u | T.IsVertex u ∧ ¬x <+: u} ∪ (x ++ ·) '' {v | S.IsVertex v} := by
    ext u
    by_cases hu : x <+: u
    · obtain ⟨v, rfl⟩ := hu
      simp [isVertex_append_iff_foldl_child, hx', foldl_child_graft_self hx]
    · have hne : ∀ v, x ++ v ≠ u := fun v hv ↦ hu ⟨v, hv⟩
      simp [isVertex_iff_of_forall_val_eq (fun u _ ↦ hval u) hu, hu, hne]
  rw [isFinite_iff, isFinite_iff, hunion, Set.finite_union,
    Set.finite_image_iff (List.append_right_injective x).injOn]

/-! ### The set of grafts at an address -/

/-- The set of trees obtained from `T` by grafting a locally finite tree at `x`. For a finite tree
`t` and a leaf `x` of `t`, `t.toLocallyFinite.graftSet x` is the set `𝕋(t, x)` of
Abraham–Delmas. -/
def graftSet (T : LocallyFiniteTree) (x : List ℕ) : Set LocallyFiniteTree :=
  Set.range (T.graft x)

/-- The members of `T.graftSet x` are the grafts `T.graft x S'`. -/
theorem mem_graftSet_iff_exists : S ∈ T.graftSet x ↔ ∃ S', T.graft x S' = S := by
  rw [graftSet, Set.mem_range]

/-- A graft of `T` at `x` lies in `T.graftSet x`. -/
@[simp] theorem graft_mem_graftSet (T S : LocallyFiniteTree) (x : List ℕ) :
    T.graft x S ∈ T.graftSet x :=
  mem_graftSet_iff_exists.2 ⟨S, rfl⟩

/-- `T` is a graft of itself. -/
@[simp] theorem self_mem_graftSet (T : LocallyFiniteTree) (x : List ℕ) : T ∈ T.graftSet x :=
  mem_graftSet_iff_exists.2 ⟨x.foldl child T, graft_foldl_child_self T x⟩

/-- At a vertex `x` of `T`, the grafts of the trees in `A` are the members of `T.graftSet x` whose
subtree at `x` lies in `A`. -/
theorem image_graft_eq (hx : T.IsVertex x) (A : Set LocallyFiniteTree) :
    T.graft x '' A = {S | S ∈ T.graftSet x ∧ x.foldl child S ∈ A} :=
  Function.LeftInverse.image_eq (g := fun S ↦ x.foldl child S) (foldl_child_graft_self hx) A

/-- The members of `T.graftSet x` are the trees that have the degrees of `T` at every address that
does not extend `x`. When `x` is not a vertex, `T` is the only such tree. -/
theorem mem_graftSet_iff : S ∈ T.graftSet x ↔ ∀ u, ¬x <+: u → S.val u = T.val u := by
  rw [mem_graftSet_iff_exists]
  constructor
  · rintro ⟨S', rfl⟩ u hu
    exact val_graft_of_not_prefix T S' hu
  · intro h
    refine ⟨x.foldl child S, Subtype.ext (funext fun u ↦ ?_)⟩
    by_cases hu : x <+: u
    · by_cases hx : T.IsVertex x
      · rw [val_graft_apply hx, ite_eq_left hu, val_foldl_child_apply, ← List.prefix_append_drop hu]
      · have hxS : ¬S.IsVertex x := mt (isVertex_self_iff_of_forall_val_eq fun u _ ↦ h u).1 hx
        rw [graft_of_not_isVertex hx, val_eq_zero_of_not_isVertex (mt (IsVertex.of_prefix hu) hx),
          val_eq_zero_of_not_isVertex (mt (IsVertex.of_prefix hu) hxS)]
    · rw [val_graft_of_not_prefix _ _ hu, h u hu]

/-- Membership in `T.graftSet x` only involves the degrees at the vertices of `T` that do not extend
`x`. -/
theorem mem_graftSet_iff_forall_isVertex :
    S ∈ T.graftSet x ↔ ∀ u, T.IsVertex u → ¬x <+: u → S.val u = T.val u := by
  rw [mem_graftSet_iff]
  exact ⟨fun h u _ ↦ h u, fun h u hu ↦
    val_eq_of_forall_prefix_val_eq fun v hvu hv ↦ h v hv fun hxv ↦ hu (hxv.trans hvu)⟩

/-- Pruning `d` gives a graft of `T` at `x` exactly when `d` gives the degrees of `T` at the
vertices of `T` that do not extend `x`. The values of `d` at all other addresses are irrelevant. -/
theorem prune_mem_graftSet_iff {d : List ℕ → ℕ} :
    prune d ∈ T.graftSet x ↔ ∀ u, T.IsVertex u → ¬x <+: u → d u = T.val u := by
  constructor
  · intro h u hu hxu
    have hud : IsAddress d u := isVertex_prune.1
      ((isVertex_iff_of_forall_val_eq (fun v _ ↦ mem_graftSet_iff.1 h v) hxu).2 hu)
    rw [← mem_graftSet_iff.1 h u hxu, val_prune_apply, ite_eq_left hud]
  · intro h
    -- `d` reaches the vertices of `T` that do not extend `x`
    have haddr (u : List ℕ) (hu : T.IsVertex u) (hxu : ¬x <+: u) : IsAddress d u :=
      (isAddress_iff_of_forall_prefix_eq fun v hvu _ hv ↦ h v (isVertex_iff.2 hv)
        fun hxv ↦ hxu (hxv.trans hvu)).2 (isVertex_iff.1 hu)
    refine mem_graftSet_iff_forall_isVertex.2 fun u hu hxu ↦ ?_
    rw [val_prune_apply, ite_eq_left (haddr u hu hxu), h u hu hxu]

/-- Every tree is obtained by grafting at the root. -/
@[simp] theorem graftSet_nil (T : LocallyFiniteTree) : T.graftSet [] = Set.univ :=
  Set.eq_univ_of_forall fun S ↦ mem_graftSet_iff.2 fun u hu ↦ by simp at hu

/-- At an address that is not a vertex, the only graft is the tree itself. -/
@[simp] theorem graftSet_of_not_isVertex (hx : ¬T.IsVertex x) : T.graftSet x = {T} := by
  have : Nonempty LocallyFiniteTree := ⟨T⟩
  rw [graftSet]
  exact Set.range_eq_singleton (graft_of_not_isVertex hx)

/-- A graft of `T` at `x` has the vertex `x` exactly when `T` has it. -/
theorem isVertex_iff_of_mem_graftSet (hS : S ∈ T.graftSet x) : S.IsVertex x ↔ T.IsVertex x :=
  isVertex_self_iff_of_forall_val_eq fun u _ ↦ mem_graftSet_iff.1 hS u

/-- All grafts of `T` at an address of length at least `h` have the same truncation at height
`h`. -/
theorem truncate_eq_of_mem_graftSet {h : ℕ} (hS : S ∈ T.graftSet x) (hh : h ≤ x.length) :
    S.truncate h = T.truncate h :=
  truncate_eq_truncate_iff.2 fun u hu ↦
    mem_graftSet_iff.1 hS u fun hxu ↦ (hu.trans_le hh).not_ge hxu.length_le

/-! ### Intersections of sets of grafts -/

variable {R : LocallyFiniteTree} {y : List ℕ}

/-- If `T.graftSet x` and `R.graftSet y` intersect and `y` extends `x`, then `R.graftSet y` is
contained in `T.graftSet x`. -/
theorem graftSet_subset_graftSet (hxy : x <+: y)
    (h : (T.graftSet x ∩ R.graftSet y).Nonempty) : R.graftSet y ⊆ T.graftSet x := by
  obtain ⟨S, hST, hSR⟩ := h
  rw [mem_graftSet_iff] at hST hSR
  intro S' hS'
  rw [mem_graftSet_iff] at hS'
  refine mem_graftSet_iff.2 fun u hu ↦ ?_
  have hyu : ¬y <+: u := fun h ↦ hu (hxy.trans h)
  rw [hS' u hyu, ← hSR u hyu, hST u hu]

/-- If neither of `x` and `y` extends the other, then `T.graftSet x` and `R.graftSet y` have at most
one common element: the first set prescribes its degrees off the extensions of `x`, and the second
one at the extensions of `x`. -/
theorem subsingleton_graftSet_inter_graftSet (hxy : ¬x <+: y) (hyx : ¬y <+: x) :
    (T.graftSet x ∩ R.graftSet y).Subsingleton := by
  rintro S ⟨hST, hSR⟩ S' ⟨hST', hSR'⟩
  rw [mem_graftSet_iff] at hST hST' hSR hSR'
  refine Subtype.ext (funext fun u ↦ ?_)
  by_cases hxu : x <+: u
  · have hyu : ¬y <+: u := fun hyu ↦
      (List.prefix_or_prefix_of_prefix hxu hyu).elim hxy hyx
    rw [hSR u hyu, hSR' u hyu]
  · rw [hST u hxu, hST' u hxu]

/-- If neither of `x` and `y` extends the other, and only finitely many vertices of `T` do not
extend `x` and only finitely many vertices of `R` do not extend `y`, then every common element of
`T.graftSet x` and `R.graftSet y` is finite. For finite `T` and `R` the assumptions are
`LocallyFiniteTree.IsFinite.finite_setOf_isVertex_not_prefix`. -/
theorem isFinite_of_mem_graftSet_inter_graftSet (hT : {u | T.IsVertex u ∧ ¬x <+: u}.Finite)
    (hR : {u | R.IsVertex u ∧ ¬y <+: u}.Finite) (hxy : ¬x <+: y) (hyx : ¬y <+: x)
    (hS : S ∈ T.graftSet x ∩ R.graftSet y) : S.IsFinite := by
  have hST := mem_graftSet_iff.1 hS.1
  have hSR := mem_graftSet_iff.1 hS.2
  rw [isFinite_iff]
  refine (hT.union hR).subset fun u hu ↦ ?_
  by_cases hxu : x <+: u
  · have hyu : ¬y <+: u := fun hyu ↦
      (List.prefix_or_prefix_of_prefix hxu hyu).elim hxy hyx
    exact .inr ⟨(isVertex_iff_of_forall_val_eq (fun u _ ↦ hSR u) hyu).1 hu, hyu⟩
  · exact .inl ⟨(isVertex_iff_of_forall_val_eq (fun u _ ↦ hST u) hxu).1 hu, hxu⟩

end LocallyFiniteTree

/-! ### Finite plane trees -/

namespace PlaneTree

open LocallyFiniteTree

variable {α : Type*}

/-- Grafting finite plane trees and then forgetting the labels is the same as grafting the
corresponding locally finite trees. -/
theorem toLocallyFinite_graft (t s : PlaneTree α) (x : List ℕ) :
    (t.graft x s).toLocallyFinite = t.toLocallyFinite.graft x s.toLocallyFinite := by
  by_cases hx : x ∈ t.vertices
  · refine Subtype.ext (funext fun u ↦ ?_)
    rw [val_toLocallyFinite, degreeAt_graft hx, val_graft_apply (isVertex_toLocallyFinite.2 hx),
      val_toLocallyFinite, val_toLocallyFinite]
  · rw [graft_eq_self_of_notMem hx, graft_of_not_isVertex (mt isVertex_toLocallyFinite.1 hx)]

/-- The unlabelled finite plane trees in the set of locally finite grafts of `t` at `x` are the
grafts of finite plane trees at `x`. When `x` is not a vertex, `t` is the only one. -/
theorem preimage_toLocallyFinite_graftSet (t : PlaneTree Unit) (x : List ℕ) :
    toLocallyFinite ⁻¹' t.toLocallyFinite.graftSet x = Set.range (t.graft x) := by
  by_cases hx : x ∈ t.vertices
  swap
  · ext s
    simp [graftSet_of_not_isVertex (mt isVertex_toLocallyFinite.1 hx), range_graft_of_notMem hx]
  ext s
  refine ⟨fun hs ↦ ?_, ?_⟩
  · have hx' := isVertex_toLocallyFinite.2 hx
    have hxs : x ∈ s.vertices :=
      isVertex_toLocallyFinite.1 ((isVertex_iff_of_mem_graftSet hs).2 hx')
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (mem_vertices_iff_isSome_fringe?.1 hxs)
    obtain ⟨S, hS⟩ := mem_graftSet_iff_exists.1 hs
    -- the grafted tree is the subtree of `s` at `x`
    have hSr : S = r.toLocallyFinite := by
      rw [← foldl_child_graft_self hx' S, hS, foldl_child_toLocallyFinite hr]
    refine ⟨r, toLocallyFinite_injective ?_⟩
    rw [toLocallyFinite_graft, ← hSr, hS]
  · rintro ⟨r, rfl⟩
    rw [Set.mem_preimage, toLocallyFinite_graft]
    exact graft_mem_graftSet _ _ x

end PlaneTree

namespace LocallyFiniteTree

variable {T : LocallyFiniteTree} {x : List ℕ}

/-! ### The local topology -/

/-- If only finitely many vertices of `T` do not extend `x`, as when `T` is finite
(`LocallyFiniteTree.IsFinite.finite_setOf_isVertex_not_prefix`), then the set `T.graftSet x` is
clopen for the local topology: it is described by the degrees at these vertices. -/
theorem isClopen_graftSet (hT : {u | T.IsVertex u ∧ ¬x <+: u}.Finite) :
    IsClopen (T.graftSet x) := by
  have h : T.graftSet x =
      ⋂ u ∈ {u | T.IsVertex u ∧ ¬x <+: u}, {S : LocallyFiniteTree | S.val u = T.val u} := by
    ext S
    simp [mem_graftSet_iff_forall_isVertex]
  rw [h]
  refine hT.isClopen_biInter fun u _ ↦ ?_
  exact (isClopen_discrete {T.val u}).preimage
    ((continuous_apply u).comp continuous_subtypeVal)

/-- The set of grafts of `T` at `x` is measurable. -/
theorem measurableSet_graftSet (T : LocallyFiniteTree) (x : List ℕ) :
    MeasurableSet (T.graftSet x) := by
  have h : T.graftSet x = ⋂ u, ⋂ _ : ¬x <+: u, {S | S.val u = T.val u} := by
    ext S
    simp [mem_graftSet_iff]
  rw [h]
  exact .iInter fun u ↦ .iInter fun _ ↦
    measurableSet_eq_fun ((measurable_pi_apply u).comp measurable_subtypeVal) measurable_const

/-- The graft of `S` on `T` at `x` is a measurable function of `S`. -/
@[fun_prop]
theorem measurable_graft (T : LocallyFiniteTree) (x : List ℕ) : Measurable (T.graft x) := by
  by_cases hx : T.IsVertex x
  · have h : Measurable fun S ↦ (T.graft x S).val := by
      refine measurable_pi_iff.2 fun u ↦ ?_
      simp only [val_graft_apply hx]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_subtypeVal
      · exact measurable_const
    exact h.subtype_mk
  · simp only [funext (graft_of_not_isVertex hx), measurable_const]

/-- Grafting at a vertex `x` of `T` is a measurable embedding: the grafted tree is recovered as the
subtree at `x`. -/
theorem measurableEmbedding_graft (hx : T.IsVertex x) : MeasurableEmbedding (T.graft x) :=
  .of_measurable_inverse (measurable_graft T x)
    (by simpa only [graftSet] using measurableSet_graftSet T x)
    x.measurable_foldl_child (foldl_child_graft_self hx)

/-- **The π-system of grafts** (Abraham–Delmas, Lemma 3.4): the sets `𝕋(t, x)`, for a finite tree
`t` and a leaf `x` of `t`, together with the singletons of finite trees, form a π-system. -/
theorem isPiSystem_graftSet_union_singleton :
    IsPiSystem ({A | ∃ t : PlaneTree Unit, ∃ x ∈ t.vertices, t.degreeAt x = 0 ∧
        t.toLocallyFinite.graftSet x = A} ∪
      Set.range fun t : PlaneTree Unit ↦ {t.toLocallyFinite}) := by
  rintro A hA B hB hAB
  rcases hA with ⟨t, x, hx, hx0, rfl⟩ | ⟨t, rfl⟩
  · rcases hB with ⟨s, y, hy, hy0, rfl⟩ | ⟨s, rfl⟩
    · by_cases hxy : x <+: y
      · rw [Set.inter_eq_right.2 (graftSet_subset_graftSet hxy hAB)]
        exact .inl ⟨s, y, hy, hy0, rfl⟩
      by_cases hyx : y <+: x
      · rw [Set.inter_eq_left.2 (graftSet_subset_graftSet hyx (Set.inter_comm _ _ ▸ hAB))]
        exact .inl ⟨t, x, hx, hx0, rfl⟩
      obtain ⟨S, hS⟩ := hAB
      obtain ⟨r, rfl⟩ : S ∈ Set.range PlaneTree.toLocallyFinite := by
        rw [PlaneTree.range_toLocallyFinite]
        exact isFinite_of_mem_graftSet_inter_graftSet
          (t.isFinite_toLocallyFinite.finite_setOf_isVertex_not_prefix x)
          (s.isFinite_toLocallyFinite.finite_setOf_isVertex_not_prefix y) hxy hyx hS
      exact .inr ⟨r, ((subsingleton_graftSet_inter_graftSet hxy hyx).eq_singleton_of_mem
        hS).symm⟩
    · rw [Set.inter_eq_right.2 (Set.inter_singleton_nonempty.1 hAB |> Set.singleton_subset_iff.2)]
      exact .inr ⟨s, rfl⟩
  · rw [Set.inter_eq_left.2 (Set.singleton_inter_nonempty.1 hAB |> Set.singleton_subset_iff.2)]
    exact .inr ⟨t, rfl⟩

/-! ### Trees with at most one ray -/

/-- **Cutting a tree along its ray.** An infinite tree `T` with at most one ray is, for every depth
`h`, a graft of a finite tree `t` at a leaf of depth `h`: cutting `T` at the vertex of depth `h` of
its ray leaves finitely many vertices. -/
theorem exists_mem_graftSet_of_not_isFinite (hT : ¬T.IsFinite) (hray : {r | T.IsRay r}.Subsingleton)
    (h : ℕ) : ∃ t : PlaneTree Unit, ∃ x ∈ t.vertices,
      t.degreeAt x = 0 ∧ x.length = h ∧ T ∈ t.toLocallyFinite.graftSet x := by
  obtain ⟨r, hr⟩ := T.exists_isRay_iff.2 hT
  -- the vertices off the subtree at `r h` contain no ray, so there are finitely many of them
  have hfin : {u | T.IsVertex u ∧ ¬r h <+: u}.Finite := by
    by_contra hinf
    obtain ⟨r', hr', hmem⟩ := T.exists_isRay_forall_mem
      (U := {u | T.IsVertex u ∧ ¬r h <+: u}) (fun u hu ↦ hu.1)
      (fun u v huv hv ↦ ⟨hv.1.of_prefix huv, fun hu ↦ hv.2 (hu.trans huv)⟩) hinf
    exact (hmem h).2 (hray hr hr' ▸ List.prefix_rfl)
  -- cut the subtree at `r h`
  let leaf : LocallyFiniteTree := (PlaneTree.leaf ()).toLocallyFinite
  obtain ⟨t, ht⟩ : T.graft (r h) leaf ∈ Set.range PlaneTree.toLocallyFinite := by
    rw [PlaneTree.range_toLocallyFinite]
    exact (isFinite_graft_iff (hr.isVertex h) _).2 ⟨hfin, PlaneTree.isFinite_toLocallyFinite _⟩
  have hmem : T.graft (r h) leaf ∈ T.graftSet (r h) := graft_mem_graftSet T leaf (r h)
  have hx : t.toLocallyFinite.IsVertex (r h) := by
    rw [ht]
    exact (isVertex_iff_of_mem_graftSet hmem).2 (hr.isVertex h)
  refine ⟨t, r h, PlaneTree.isVertex_toLocallyFinite.1 hx, ?_, hr.length_apply h, ?_⟩
  · rw [← PlaneTree.val_toLocallyFinite, ht]
    simpa [leaf] using val_graft_self (hr.isVertex h) leaf
  · refine mem_graftSet_iff.2 fun u hu ↦ ?_
    rw [ht, val_graft_of_not_prefix _ _ hu]

end LocallyFiniteTree

end TauCeti
