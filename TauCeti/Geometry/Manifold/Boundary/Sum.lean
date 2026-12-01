/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.SmoothMap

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

* `TauCeti.boundarySumDiffeomorph`: the `C^k` diffeomorphism `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` induced by
  the inclusions of the summands.

## Main results

* `ModelWithCorners.inl_mem_boundary_disjointUnion_iff`,
  `ModelWithCorners.inr_mem_boundary_disjointUnion_iff`: a point of a summand is a boundary point
  of the disjoint union exactly when it is a boundary point of its summand.
* `TauCeti.coe_boundarySumDiffeomorph_inl`, `TauCeti.coe_boundarySumDiffeomorph_inr`: the
  diffeomorphism is the inclusion of each summand.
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
boundary manifolds. -/
def boundarySumDiffeomorph :
    (↥((𝓡∂ (n + 1)).boundary M) ⊕ ↥((𝓡∂ (n + 1)).boundary M')) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
      ↥((𝓡∂ (n + 1)).boundary (M ⊕ M')) where
  toEquiv := (Equiv.sumCongr
    (Equiv.subtypeEquivRight fun _ ↦ ModelWithCorners.inl_mem_boundary_disjointUnion_iff.symm)
    (Equiv.subtypeEquivRight fun _ ↦ ModelWithCorners.inr_mem_boundary_disjointUnion_iff.symm)
      ).trans (Equiv.subtypeSum (p := (· ∈ (𝓡∂ (n + 1)).boundary (M ⊕ M')))).symm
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

end TauCeti
