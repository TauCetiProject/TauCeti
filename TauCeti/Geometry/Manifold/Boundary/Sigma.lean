/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Sum
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Boundary of a disjoint union

The intrinsic boundary of a disjoint union of half-space manifolds is
diffeomorphic to the disjoint union of their intrinsic boundaries.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]

/-- The inclusion of a component preserves and reflects the boundary. -/
@[simp]
theorem sigmaMk_mem_boundary_iff {i : ι} {x : M i} :
    (Sigma.mk i x : Σ j, M j) ∈ I.boundary (Σ j, M j) ↔ x ∈ I.boundary (M i) := by
  simp only [ModelWithCorners.boundary, mem_ofPred_eq, isBoundaryPoint_iff,
    TauCeti.extChartAt_sigmaMk_apply]

end ModelWithCorners

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {k : ℕ∞ω} {ι : Type*} (M : ι → Type*)
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanHalfSpace (n + 1)) (M i)]
  [∀ i, IsManifold (𝓡∂ (n + 1)) k (M i)]

local notation "I" => 𝓡∂ (n + 1)

private def boundarySigmaEquiv :
    (Σ i, ↥((I).boundary (M i))) ≃ ↥((I).boundary (Σ i, M i)) where
  toFun p := ⟨⟨p.1, p.2.val⟩, ModelWithCorners.sigmaMk_mem_boundary_iff.2 p.2.property⟩
  invFun p := ⟨p.val.1, ⟨p.val.2, ModelWithCorners.sigmaMk_mem_boundary_iff.1 p.property⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private theorem contMDiff_boundarySigmaEquiv_symm :
    ContMDiff (𝓡 n) (𝓡 n) k (boundarySigmaEquiv (n := n) M).symm := by
  classical
  rintro ⟨⟨i, x⟩, hx⟩
  let r : (Σ j, M j) → M i := fun p ↦ if h : p.1 = i then h ▸ p.2 else x
  have hr : ContMDiff I I k r := contMDiff_sigma_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst j
      exact contMDiff_id.congr fun y ↦ by simp [r]
    · exact (contMDiff_const (c := x)).congr fun y ↦ by simp [r, hj]
  let q : ↥((I).boundary (Σ j, M j)) → ↥((I).boundary (M i)) := fun p ↦ ⟨r p.val, by
    obtain ⟨⟨j, y⟩, hy⟩ := p
    by_cases hj : j = i
    · subst j
      simpa [r] using (ModelWithCorners.sigmaMk_mem_boundary_iff.1 hy)
    · simpa [r, hj] using (ModelWithCorners.sigmaMk_mem_boundary_iff.1 hx)⟩
  have hq : ContMDiff (𝓡 n) (𝓡 n) k q := by
    refine contMDiff_iff_comp_subtypeVal_boundary.2 ?_
    exact hr.comp (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := k)
      (Σ j, M j)).contMDiff
  apply ((contMDiff_sigmaMk i).comp hq).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_range_sigmaMk.preimage continuous_subtypeVal).mem_nhds
    (mem_range_self (f := Sigma.mk i) x)]
  rintro ⟨_, hy⟩ ⟨y, rfl⟩
  simp [boundarySigmaEquiv, q, r]

/-- The disjoint union of the boundaries is diffeomorphic to the boundary
of the disjoint union, by inclusion on each component. -/
def boundarySigmaDiffeomorph :
    (Σ i, ↥((I).boundary (M i))) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((I).boundary (Σ i, M i)) where
  toEquiv := boundarySigmaEquiv M
  contMDiff_toFun := contMDiff_sigma_iff.mpr fun i ↦ by
    refine contMDiff_iff_comp_subtypeVal_boundary.2 ?_
    exact (contMDiff_sigmaMk i).comp
      (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := k) (M i)).contMDiff
  contMDiff_invFun := contMDiff_boundarySigmaEquiv_symm M

/-- The boundary identification preserves the component and the underlying point. -/
@[simp]
theorem coe_boundarySigmaDiffeomorph (i : ι) (x : ↥((I).boundary (M i))) :
    (boundarySigmaDiffeomorph (k := k) M ⟨i, x⟩).val = ⟨i, x.val⟩ := by
  unfold boundarySigmaDiffeomorph boundarySigmaEquiv
  rfl

end TauCeti
