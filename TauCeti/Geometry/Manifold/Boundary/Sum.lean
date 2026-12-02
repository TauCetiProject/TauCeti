/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

/-!
# The boundary of a disjoint union

Mathlib computes the boundary of a disjoint union of two manifolds as a set,
`ModelWithCorners.boundary_disjointUnion`: it is the union of the images of the two boundaries
under the inclusions. This file upgrades that computation to the intrinsic boundary manifolds of
manifolds modelled on the Euclidean half-space. The boundary of `M ⊕ M'`, with its canonical
charts `TauCeti.boundaryChartedSpace`, is diffeomorphic to the disjoint union `∂M ⊕ ∂M'` of the
two boundary manifolds by the map induced by the inclusions (`TauCeti.boundarySumDiffeomorph`).
This is what lets constructions on boundaries, such as collars and gluings, be carried out
summand by summand.

## Main definitions

* `TauCeti.boundarySumInl`, `TauCeti.boundarySumInr`: for any model with corners, the inclusions
  `∂M → ∂(M ⊕ M')` and `∂M' → ∂(M ⊕ M')`.
* `TauCeti.boundarySumSplit`: for any model with corners, the splitting
  `∂(M ⊕ M') ≃ ∂M ⊕ ∂M'`, whose inverse is `Sum.elim boundarySumInl boundarySumInr`.
* `TauCeti.boundarySumDiffeomorph`: the `C^k` diffeomorphism `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` induced by
  the inclusions of the summands; its inverse is `TauCeti.boundarySumSplit`.

## Main results

* `ModelWithCorners.inl_mem_boundary_disjointUnion_iff`,
  `ModelWithCorners.inr_mem_boundary_disjointUnion_iff`: a point of a summand is a boundary point
  of the disjoint union exactly when it is a boundary point of its summand.
* `TauCeti.coe_boundarySumDiffeomorph_inl`, `TauCeti.coe_boundarySumDiffeomorph_inr`: the
  diffeomorphism is the inclusion of each summand.
* `TauCeti.isLocalDiffeomorph_boundarySumInl`, `TauCeti.isLocalDiffeomorph_boundarySumInr`: the
  inclusions of the boundaries of the summands are `C^k` local diffeomorphisms.
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

/-- A point of the left summand is a boundary point of a disjoint union exactly when it is a
boundary point of the summand. -/
@[simp]
theorem inl_mem_boundary_disjointUnion_iff {x : M} :
    (Sum.inl x : M ⊕ M') ∈ I.boundary (M ⊕ M') ↔ x ∈ I.boundary M := by
  simp [boundary_disjointUnion]

/-- A point of the right summand is a boundary point of a disjoint union exactly when it is a
boundary point of the summand. -/
@[simp]
theorem inr_mem_boundary_disjointUnion_iff {x : M'} :
    (Sum.inr x : M ⊕ M') ∈ I.boundary (M ⊕ M') ↔ x ∈ I.boundary M' := by
  simp [boundary_disjointUnion]

end ModelWithCorners

namespace TauCeti

/-! ### Boundary points of a disjoint union -/

section Boundary

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

variable (M') in
/-- The inclusion `∂M → ∂(M ⊕ M')`, `x ↦ inl x`. -/
def boundarySumInl (x : I.boundary M) : I.boundary (M ⊕ M') :=
  ⟨Sum.inl x, ModelWithCorners.inl_mem_boundary_disjointUnion_iff.2 x.property⟩

variable (M) in
/-- The inclusion `∂M' → ∂(M ⊕ M')`, `x ↦ inr x`. -/
def boundarySumInr (x : I.boundary M') : I.boundary (M ⊕ M') :=
  ⟨Sum.inr x, ModelWithCorners.inr_mem_boundary_disjointUnion_iff.2 x.property⟩

@[simp]
theorem coe_boundarySumInl (x : I.boundary M) :
    (boundarySumInl M' x : M ⊕ M') = Sum.inl (x : M) :=
  (rfl)

@[simp]
theorem coe_boundarySumInr (x : I.boundary M') :
    (boundarySumInr M x : M ⊕ M') = Sum.inr (x : M') :=
  (rfl)

/-- The splitting `∂(M ⊕ M') ≃ ∂M ⊕ ∂M'` of a boundary point of the disjoint union according to
the summand it lies in (Mathlib's `Equiv.subtypeSum`). Its inverse is
`Sum.elim (boundarySumInl M') (boundarySumInr M)` (`TauCeti.coe_boundarySumSplit_symm`). -/
def boundarySumSplit : I.boundary (M ⊕ M') ≃ I.boundary M ⊕ I.boundary M' :=
  Equiv.subtypeSum.trans <|
    Equiv.sumCongr
      (Equiv.subtypeEquivRight fun _ ↦ ModelWithCorners.inl_mem_boundary_disjointUnion_iff)
      (Equiv.subtypeEquivRight fun _ ↦ ModelWithCorners.inr_mem_boundary_disjointUnion_iff)

@[simp]
theorem coe_boundarySumSplit_symm :
    ⇑(boundarySumSplit (I := I) (M := M) (M' := M')).symm =
      Sum.elim (boundarySumInl M') (boundarySumInr M) := by
  ext (x | x) <;> rfl

@[simp]
theorem boundarySumSplit_boundarySumInl (x : I.boundary M) :
    boundarySumSplit (boundarySumInl M' x) = .inl x :=
  (rfl)

@[simp]
theorem boundarySumSplit_boundarySumInr (x : I.boundary M') :
    boundarySumSplit (boundarySumInr M x) = .inr x :=
  (rfl)

/-- Every boundary point of `M ⊕ M'` lies in the image of `∂M` or of `∂M'`. -/
theorem boundarySumInl_or_boundarySumInr (q : I.boundary (M ⊕ M')) :
    (∃ x, boundarySumInl M' x = q) ∨ ∃ x, boundarySumInr M x = q := by
  rw [← boundarySumSplit.symm_apply_apply q]
  obtain x | x := boundarySumSplit q
  · exact .inl ⟨x, by simp⟩
  · exact .inr ⟨x, by simp⟩

end Boundary

/-! ### The boundary of a disjoint union as a manifold -/

variable {n : ℕ} {k : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k M']

omit [IsManifold (𝓡∂ (n + 1)) k M'] in
/-- A map into the boundary of a disjoint union which, near a point, factors through the boundary
of the left summand by a map that is smooth there, is smooth at that point. -/
private theorem contMDiffAt_of_eventuallyEq_inl {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {g : X → ↥((𝓡∂ (n + 1)).boundary M) ⊕ ↥((𝓡∂ (n + 1)).boundary M')}
    {r : X → ↥((𝓡∂ (n + 1)).boundary M)} {q : X}
    (hr : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) k (Subtype.val ∘ r))
    (hg : g =ᶠ[𝓝 q] Sum.inl ∘ r) : ContMDiffAt (𝓡 n) (𝓡 n) k g q :=
  (ContMDiff.inl.comp (contMDiff_iff_comp_subtypeVal_boundary.2 hr)).contMDiffAt
    |>.congr_of_eventuallyEq hg

omit [IsManifold (𝓡∂ (n + 1)) k M] in
/-- The right-summand analogue of `contMDiffAt_of_eventuallyEq_inl`. -/
private theorem contMDiffAt_of_eventuallyEq_inr {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {g : X → ↥((𝓡∂ (n + 1)).boundary M) ⊕ ↥((𝓡∂ (n + 1)).boundary M')}
    {r : X → ↥((𝓡∂ (n + 1)).boundary M')} {q : X}
    (hr : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) k (Subtype.val ∘ r))
    (hg : g =ᶠ[𝓝 q] Sum.inr ∘ r) : ContMDiffAt (𝓡 n) (𝓡 n) k g q :=
  (ContMDiff.inr.comp (contMDiff_iff_comp_subtypeVal_boundary.2 hr)).contMDiffAt
    |>.congr_of_eventuallyEq hg

variable (M M') in
/-- **The boundary of a disjoint union is the disjoint union of the boundaries.** The map
`∂M ⊕ ∂M' → ∂(M ⊕ M')` induced by the inclusions of the summands is a `C^k` diffeomorphism of the
boundary manifolds. Its inverse is `TauCeti.boundarySumSplit`. -/
def boundarySumDiffeomorph :
    (↥((𝓡∂ (n + 1)).boundary M) ⊕ ↥((𝓡∂ (n + 1)).boundary M')) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
      ↥((𝓡∂ (n + 1)).boundary (M ⊕ M')) where
  toEquiv := boundarySumSplit.symm
  contMDiff_toFun := by
    have hinl := isSmoothEmbedding_subtypeVal_boundary (n := n) (k := k) M
    have hinr := isSmoothEmbedding_subtypeVal_boundary (n := n) (k := k) M'
    refine (ContMDiff.sumElim (f := fun x ↦ ⟨Sum.inl x.val, by simp⟩)
      (g := fun x ↦ ⟨Sum.inr x.val, by simp⟩) ?_ ?_).congr ?_
    · exact contMDiff_iff_comp_subtypeVal_boundary.2 (ContMDiff.inl.comp hinl.contMDiff)
    · exact contMDiff_iff_comp_subtypeVal_boundary.2 (ContMDiff.inr.comp hinr.contMDiff)
    · rintro (x | x) <;> rfl
  contMDiff_invFun := by
    have hval := isSmoothEmbedding_subtypeVal_boundary (n := n) (k := k) (M ⊕ M')
    rintro ⟨y | y, hy⟩
    · -- Near a point of the left summand, the inverse is the left inclusion of the boundary
      -- point obtained by collapsing the right summand to `y`.
      refine contMDiffAt_of_eventuallyEq_inl
        (r := fun q ↦ ⟨Sum.elim id (fun _ ↦ y) q.val, by
          obtain ⟨z | z, hz⟩ := q
          · simpa using hz
          · simpa using hy⟩)
        (((contMDiff_id.sumElim contMDiff_const).comp hval.contMDiff).congr fun _ ↦ rfl) ?_
      filter_upwards [(isOpen_range_inl.preimage continuous_subtypeVal).mem_nhds
        (mem_range_self (f := Sum.inl) y)]
      rintro ⟨z | z, hz⟩ ⟨w, hw⟩
      · rfl
      · exact (Sum.inl_ne_inr hw).elim
    · refine contMDiffAt_of_eventuallyEq_inr
        (r := fun q ↦ ⟨Sum.elim (fun _ ↦ y) id q.val, by
          obtain ⟨z | z, hz⟩ := q
          · simpa using hy
          · simpa using hz⟩)
        (((contMDiff_const.sumElim contMDiff_id).comp hval.contMDiff).congr fun _ ↦ rfl) ?_
      filter_upwards [(isOpen_range_inr.preimage continuous_subtypeVal).mem_nhds
        (mem_range_self (f := Sum.inr) y)]
      rintro ⟨z | z, hz⟩ ⟨w, hw⟩
      · exact (Sum.inr_ne_inl hw).elim
      · rfl

/-- The diffeomorphism `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` is the left inclusion on the left summand. -/
@[simp]
theorem coe_boundarySumDiffeomorph_inl (x : ↥((𝓡∂ (n + 1)).boundary M)) :
    (boundarySumDiffeomorph (k := k) M M' (Sum.inl x) : M ⊕ M') = Sum.inl (x : M) := (rfl)

/-- The diffeomorphism `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` is the right inclusion on the right summand. -/
@[simp]
theorem coe_boundarySumDiffeomorph_inr (x : ↥((𝓡∂ (n + 1)).boundary M')) :
    (boundarySumDiffeomorph (k := k) M M' (Sum.inr x) : M ⊕ M') = Sum.inr (x : M') := (rfl)

/-- The inverse of `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` sends a boundary point of the left summand to the left
summand. -/
@[simp]
theorem boundarySumDiffeomorph_symm_apply_inl {x : M}
    (hx : (Sum.inl x : M ⊕ M') ∈ (𝓡∂ (n + 1)).boundary (M ⊕ M')) :
    (boundarySumDiffeomorph (k := k) M M').symm ⟨Sum.inl x, hx⟩ =
      Sum.inl ⟨x, ModelWithCorners.inl_mem_boundary_disjointUnion_iff.1 hx⟩ := (rfl)

/-- The inverse of `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` sends a boundary point of the right summand to the
right summand. -/
@[simp]
theorem boundarySumDiffeomorph_symm_apply_inr {x : M'}
    (hx : (Sum.inr x : M ⊕ M') ∈ (𝓡∂ (n + 1)).boundary (M ⊕ M')) :
    (boundarySumDiffeomorph (k := k) M M').symm ⟨Sum.inr x, hx⟩ =
      Sum.inr ⟨x, ModelWithCorners.inr_mem_boundary_disjointUnion_iff.1 hx⟩ := (rfl)

/-- The diffeomorphism `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` is `Sum.elim boundarySumInl boundarySumInr`. -/
theorem coe_boundarySumDiffeomorph :
    ⇑(boundarySumDiffeomorph (n := n) (k := k) M M') =
      Sum.elim (boundarySumInl M') (boundarySumInr M) :=
  coe_boundarySumSplit_symm

/-- The inverse of `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` is the splitting `TauCeti.boundarySumSplit`. -/
theorem coe_boundarySumDiffeomorph_symm :
    ⇑(boundarySumDiffeomorph (n := n) (k := k) M M').symm = boundarySumSplit :=
  (rfl)

variable (k M') in
/-- The inclusion `∂M → ∂(M ⊕ M')` is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_boundarySumInl :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) k (boundarySumInl M' : (𝓡∂ (n + 1)).boundary M → _) :=
  fun x ↦ (isLocalDiffeomorph_sumInl x).comp _ _
    ((boundarySumDiffeomorph (k := k) M M').isLocalDiffeomorph _)

variable (k M) in
/-- The inclusion `∂M' → ∂(M ⊕ M')` is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_boundarySumInr :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) k (boundarySumInr M : (𝓡∂ (n + 1)).boundary M' → _) :=
  fun x ↦ (isLocalDiffeomorph_sumInr x).comp _ _
    ((boundarySumDiffeomorph (k := k) M M').isLocalDiffeomorph _)

end TauCeti
