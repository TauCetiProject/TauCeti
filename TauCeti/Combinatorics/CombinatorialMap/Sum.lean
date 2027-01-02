/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocallyFinite

/-!
# The disjoint union of two combinatorial maps

The *disjoint union* `M.sum N` of a map `M` with darts `D` and a map `N` with darts `E` has the
darts `D ⊕ E`, and acts as `M` on the first ones and as `N` on the others. Its vertices, faces and
connected components are those of `M` and those of `N`. For finitely many darts, the numbers of
cells and the Euler characteristics add up.

Conversely, a set of darts that is preserved by the rotation and by the edge involution splits a map
into the disjoint union of two maps.

## Main definitions

* `TauCeti.CombinatorialMap.sum`: the disjoint union of two maps.

## Main statements

* `TauCeti.CombinatorialMap.faceOf_sum_inl_eq_iff`, `TauCeti.CombinatorialMap.faceOf_sum_inl_ne_inr`
  and the similar lemmas for vertices, edges and components: the cells and components of the
  disjoint union.
* `TauCeti.CombinatorialMap.eulerChar_sum`: the Euler characteristic is additive.
* `TauCeti.CombinatorialMap.exists_sum_transport_sumCompl_eq`: an invariant set of darts splits a
  map.
* `TauCeti.CombinatorialMap.exists_sumCongr_eq_of_sum_transport_eq`: an isomorphism between
  disjoint unions of two maps that maps the darts of the first map onto those of the first map, and
  hence also those of the second map onto those of the second map, is a pair of isomorphisms. -/

open Equiv Function Set Sum

public section

namespace TauCeti

namespace CombinatorialMap

variable {D D' E E' : Type*} (M : CombinatorialMap D) (N : CombinatorialMap E)

/-- The disjoint union of two maps: the map on `D ⊕ E` that acts as `M` on `D` and as `N` on `E`. -/
def sum : CombinatorialMap (D ⊕ E) where
  σ := Perm.sumCongr M.σ N.σ
  α := Perm.sumCongr M.α N.α
  α_involutive := by rintro (d | d) <;> simp
  α_free := by rintro (d | d) <;> simp [M.α_free, N.α_free]

/-- The rotation of the disjoint union acts separately on the two sets of darts. -/
@[simp]
theorem sum_σ : (M.sum N).σ = Perm.sumCongr M.σ N.σ := (rfl)

/-- The edge involution of the disjoint union acts separately on the two sets of darts. -/
@[simp]
theorem sum_α : (M.sum N).α = Perm.sumCongr M.α N.α := (rfl)

/-- The face permutation of the disjoint union acts separately on the two sets of darts. -/
@[simp]
theorem facePerm_sum : (M.sum N).facePerm = Perm.sumCongr M.facePerm N.facePerm := by
  simp [facePerm_def, Perm.sumCongr_mul]

/-- The disjoint union is compatible with renaming the darts. -/
theorem sum_transport (e : D ≃ D') (f : E ≃ E') :
    (M.transport e).sum (N.transport f) = (M.sum N).transport (e.sumCongr f) := by
  ext (d | d) <;> simp

/-- The darts of `M` carry the submap `M` of the disjoint union. -/
theorem isSubmapOn_sum_inl : (M.sum N).IsSubmapOn (range inl) M inl :=
  isSubmapOn_iff.2 ⟨inl_injective, rfl, fun d ↦ by simp [inducedMap_of_apply_mem]⟩

/-- The darts of `N` carry the submap `N` of the disjoint union. -/
theorem isSubmapOn_sum_inr : (M.sum N).IsSubmapOn (range inr) N inr :=
  isSubmapOn_iff.2 ⟨inr_injective, rfl, fun d ↦ by simp [inducedMap_of_apply_mem]⟩

/-! ### Cells and components -/

/-- Two darts of `M` start at the same vertex of the disjoint union iff they do in `M`. -/
@[simp]
theorem vertexOf_sum_inl_eq_iff {d d' : D} :
    (M.sum N).vertexOf (inl d) = (M.sum N).vertexOf (inl d') ↔ M.vertexOf d = M.vertexOf d' := by
  simp [vertexOf_eq_vertexOf_iff]

/-- Two darts of `N` start at the same vertex of the disjoint union iff they do in `N`. -/
@[simp]
theorem vertexOf_sum_inr_eq_iff {d d' : E} :
    (M.sum N).vertexOf (inr d) = (M.sum N).vertexOf (inr d') ↔ N.vertexOf d = N.vertexOf d' := by
  simp [vertexOf_eq_vertexOf_iff]

/-- Two darts of `M` lie on the same edge of the disjoint union iff they do in `M`. -/
@[simp]
theorem edgeOf_sum_inl_eq_iff {d d' : D} :
    (M.sum N).edgeOf (inl d) = (M.sum N).edgeOf (inl d') ↔ M.edgeOf d = M.edgeOf d' := by
  simp [edgeOf_eq_edgeOf_iff]

/-- Two darts of `N` lie on the same edge of the disjoint union iff they do in `N`. -/
@[simp]
theorem edgeOf_sum_inr_eq_iff {d d' : E} :
    (M.sum N).edgeOf (inr d) = (M.sum N).edgeOf (inr d') ↔ N.edgeOf d = N.edgeOf d' := by
  simp [edgeOf_eq_edgeOf_iff]

/-- Two darts of `M` lie in the same face of the disjoint union iff they do in `M`. -/
@[simp]
theorem faceOf_sum_inl_eq_iff {d d' : D} :
    (M.sum N).faceOf (inl d) = (M.sum N).faceOf (inl d') ↔ M.faceOf d = M.faceOf d' := by
  simp [faceOf_eq_faceOf_iff]

/-- Two darts of `N` lie in the same face of the disjoint union iff they do in `N`. -/
@[simp]
theorem faceOf_sum_inr_eq_iff {d d' : E} :
    (M.sum N).faceOf (inr d) = (M.sum N).faceOf (inr d') ↔ N.faceOf d = N.faceOf d' := by
  simp [faceOf_eq_faceOf_iff]

/-- The degree of a vertex of `M` does not change in the disjoint union. -/
@[simp]
theorem vertexDegree_sum_inl (d : D) : (M.sum N).vertexDegree (inl d) = M.vertexDegree d := by
  simp [vertexDegree_def]

/-- The degree of a vertex of `N` does not change in the disjoint union. -/
@[simp]
theorem vertexDegree_sum_inr (d : E) : (M.sum N).vertexDegree (inr d) = N.vertexDegree d := by
  simp [vertexDegree_def]

/-- The degree of a face of `M` does not change in the disjoint union. -/
@[simp]
theorem faceDegree_sum_inl (d : D) : (M.sum N).faceDegree (inl d) = M.faceDegree d := by
  simp [faceDegree_def]

/-- The degree of a face of `N` does not change in the disjoint union. -/
@[simp]
theorem faceDegree_sum_inr (d : E) : (M.sum N).faceDegree (inr d) = N.faceDegree d := by
  simp [faceDegree_def]

/-- Darts in the same component of the disjoint union lie in the same component of the same map. -/
private theorem map_componentOf_eq {x y : D ⊕ E}
    (h : (M.sum N).componentOf x = (M.sum N).componentOf y) :
    Sum.map M.componentOf N.componentOf x = Sum.map M.componentOf N.componentOf y :=
  apply_eq_of_componentOf_eq (by rintro (d | d) <;> simp) (by rintro (d | d) <;> simp) h

/-- Two darts of `M` lie in the same component of the disjoint union iff they do in `M`. -/
@[simp]
theorem componentOf_sum_inl_eq_iff {d d' : D} :
    (M.sum N).componentOf (inl d) = (M.sum N).componentOf (inl d') ↔
      M.componentOf d = M.componentOf d' :=
  ⟨fun h ↦ by simpa using M.map_componentOf_eq N h, (M.isSubmapOn_sum_inl N).componentOf_eq⟩

/-- Two darts of `N` lie in the same component of the disjoint union iff they do in `N`. -/
@[simp]
theorem componentOf_sum_inr_eq_iff {d d' : E} :
    (M.sum N).componentOf (inr d) = (M.sum N).componentOf (inr d') ↔
      N.componentOf d = N.componentOf d' :=
  ⟨fun h ↦ by simpa using M.map_componentOf_eq N h, (M.isSubmapOn_sum_inr N).componentOf_eq⟩

/-- A dart of `M` and a dart of `N` lie in different components of the disjoint union. -/
@[simp]
theorem componentOf_sum_inl_ne_inr (d : D) (d' : E) :
    (M.sum N).componentOf (inl d) ≠ (M.sum N).componentOf (inr d') :=
  fun h ↦ by simpa using M.map_componentOf_eq N h

/-- A dart of `M` and a dart of `N` start at different vertices of the disjoint union. -/
@[simp]
theorem vertexOf_sum_inl_ne_inr (d : D) (d' : E) :
    (M.sum N).vertexOf (inl d) ≠ (M.sum N).vertexOf (inr d') :=
  fun h ↦ M.componentOf_sum_inl_ne_inr N d d' (componentOf_eq_of_vertexOf_eq _ h)

/-- A dart of `M` and a dart of `N` lie on different edges of the disjoint union. -/
@[simp]
theorem edgeOf_sum_inl_ne_inr (d : D) (d' : E) :
    (M.sum N).edgeOf (inl d) ≠ (M.sum N).edgeOf (inr d') :=
  fun h ↦ M.componentOf_sum_inl_ne_inr N d d' (componentOf_eq_of_edgeOf_eq _ h)

/-- A dart of `M` and a dart of `N` lie in different faces of the disjoint union. -/
@[simp]
theorem faceOf_sum_inl_ne_inr (d : D) (d' : E) :
    (M.sum N).faceOf (inl d) ≠ (M.sum N).faceOf (inr d') :=
  fun h ↦ M.componentOf_sum_inl_ne_inr N d d' (componentOf_eq_of_faceOf_eq _ h)

/-! ### Counts -/

/-- The disjoint union has the vertices of the two maps, if both have finitely many. -/
@[simp]
theorem vertexCount_sum [Finite M.Vertex] [Finite N.Vertex] :
    (M.sum N).vertexCount = M.vertexCount + N.vertexCount := by
  simp only [vertexCount_def, orbitCount_def, sum_σ]
  exact (Nat.card_congr (Perm.sameCycleQuotientSumCongrEquiv _ _)).trans Nat.card_sum

/-- The disjoint union has the faces of the two maps, if both have finitely many. -/
@[simp]
theorem faceCount_sum [Finite M.Face] [Finite N.Face] :
    (M.sum N).faceCount = M.faceCount + N.faceCount := by
  simp only [faceCount_def, orbitCount_def, facePerm_sum]
  exact (Nat.card_congr (Perm.sameCycleQuotientSumCongrEquiv _ _)).trans Nat.card_sum

section Finite

variable [Finite D] [Finite E]

/-- For finitely many darts, the disjoint union has the edges of the two maps. -/
@[simp]
theorem edgeCount_sum : (M.sum N).edgeCount = M.edgeCount + N.edgeCount := by
  simp [edgeCount_def]

/-- For finitely many darts, the Euler characteristic of a disjoint union is the sum of the Euler
characteristics. -/
@[simp]
theorem eulerChar_sum : (M.sum N).eulerChar = M.eulerChar + N.eulerChar := by
  simp only [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, vertexCount_sum, edgeCount_sum,
    faceCount_sum]
  push_cast
  ring

end Finite

/-! ### Splitting a map -/

/-- **An invariant set of darts splits a map.** If the rotation and the edge involution preserve the
predicate `p`, then the map is the disjoint union of a map on the darts with `p` and a map on the
other darts. -/
theorem exists_sum_transport_sumCompl_eq {p : D → Prop} [DecidablePred p]
    (hσ : ∀ d, p (M.σ d) ↔ p d) (hα : ∀ d, p (M.α d) ↔ p d) :
    ∃ (M₁ : CombinatorialMap {d // p d}) (M₂ : CombinatorialMap {d // ¬ p d}),
      (M₁.sum M₂).transport (sumCompl p) = M := by
  refine ⟨⟨M.σ.subtypePerm hσ, M.α.subtypePerm hα, fun d ↦ by ext; simp,
      fun d h ↦ M.α_free d (congrArg Subtype.val h)⟩,
    ⟨M.σ.subtypePerm fun d ↦ (hσ d).not, M.α.subtypePerm fun d ↦ (hα d).not,
      fun d ↦ by ext; simp, fun d h ↦ M.α_free d (congrArg Subtype.val h)⟩, ?_⟩
  exact transport_eq_iff.2 (by rintro (d | d) <;> simp)

/-! ### Isomorphisms between disjoint unions -/

variable {M N}

/-- An isomorphism between disjoint unions of two maps that sends the darts of the first map to
those of the first map, and the darts of the second map to those of the second map, consists of an
isomorphism between the first maps and one between the second maps. -/
theorem exists_sumCongr_eq_of_sum_transport_eq {M' : CombinatorialMap D'}
    {N' : CombinatorialMap E'} {e : D ⊕ E ≃ D' ⊕ E'} (h : (M.sum N).transport e = M'.sum N')
    (he : ∀ x, (e x).isLeft = x.isLeft) :
    ∃ (f : D ≃ D') (g : E ≃ E'), f.sumCongr g = e ∧ M.transport f = M' ∧ N.transport g = N' := by
  have hl : e ⁻¹' range inl = range inl := by
    simp [range_inl, he]
  have hr : e ⁻¹' range inr = range inr := by
    rw [← compl_range_inl, ← compl_range_inl, preimage_compl, hl]
  obtain ⟨f, hf, hM⟩ := (isSubmapOn_transport_iff (M := M.sum N) (e := e ∘ inl) e).2
    (by simpa [← comp_assoc, hl] using M.isSubmapOn_sum_inl N) |>.exists_equiv
    (h ▸ M'.isSubmapOn_sum_inl N')
  obtain ⟨g, hg, hN⟩ := (isSubmapOn_transport_iff (M := M.sum N) (e := e ∘ inr) e).2
    (by simpa [← comp_assoc, hr] using M.isSubmapOn_sum_inr N) |>.exists_equiv
    (h ▸ M'.isSubmapOn_sum_inr N')
  exact ⟨f, g, by ext (d | d) : 1 <;> simp [hf, hg], transport_eq_iff.2 hM,
    transport_eq_iff.2 hN⟩

end CombinatorialMap

end TauCeti
