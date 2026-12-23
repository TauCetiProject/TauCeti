/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Topology.Homeomorph.Sigma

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

local notation "I" => 𝓡∂ (n + 1)

private theorem univ_sigma_boundary :
    univ.sigma (fun i ↦ (I).boundary (M i)) = (I).boundary (Σ i, M i) := by
  apply Set.ext
  rintro ⟨i, x⟩
  simp [Set.mem_sigma_iff, ModelWithCorners.sigmaMk_mem_boundary_iff]

private def boundarySigmaEquiv :
    (Σ i, ↥((I).boundary (M i))) ≃ ↥((I).boundary (Σ i, M i)) :=
  (Homeomorph.Set.univSigma fun i ↦ (I).boundary (M i)).symm.toEquiv.trans
    (Set.equivOfEq (univ_sigma_boundary M))

private theorem boundarySigmaEquiv_symm_apply (q : (I).boundary (Σ i, M i)) :
    (boundarySigmaEquiv M).symm q =
      ⟨q.val.1, ⟨q.val.2, ModelWithCorners.sigmaMk_mem_boundary_iff.1 q.property⟩⟩ := by
  rcases q with ⟨⟨i, x⟩, hx⟩
  exact Homeomorph.Set.univSigma_apply _ _

private theorem contMDiff_boundarySigmaEquiv_symm :
    ContMDiff (𝓡 n) (𝓡 n) k (boundarySigmaEquiv (n := n) M).symm := by
  classical
  rintro ⟨⟨i, x⟩, hx⟩
  let q : ↥((I).boundary (Σ j, M j)) → ↥((I).boundary (M i)) := fun p ↦
    ⟨ContinuousMap.sigmaRetraction i x p.val, by
    obtain ⟨⟨j, y⟩, hy⟩ := p
    by_cases hj : j = i
    · subst j
      simpa only [ContinuousMap.sigmaRetraction_sigmaMk] using
        (ModelWithCorners.sigmaMk_mem_boundary_iff.1 hy)
    · simpa only [ContinuousMap.sigmaRetraction_apply_of_ne x y hj] using
        (ModelWithCorners.sigmaMk_mem_boundary_iff.1 hx)⟩
  have hq : ContMDiff (𝓡 n) (𝓡 n) k q := by
    refine contMDiff_iff_comp_subtypeVal_boundary.2 ?_
    exact (contMDiff_sigmaRetraction i x).comp contMDiff_subtypeVal_boundary
  apply ((contMDiff_sigmaMk i).comp hq).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_range_sigmaMk.preimage continuous_subtypeVal).mem_nhds
    (mem_range_self (f := Sigma.mk i) x)]
  rintro ⟨_, hy⟩ ⟨y, rfl⟩
  simp [boundarySigmaEquiv_symm_apply, q]

/-- The disjoint union of the boundaries is diffeomorphic to the boundary
of the disjoint union, by inclusion on each component. -/
def boundarySigmaDiffeomorph :
    (Σ i, ↥((I).boundary (M i))) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((I).boundary (Σ i, M i)) where
  toEquiv := boundarySigmaEquiv M
  contMDiff_toFun := contMDiff_sigma_iff.mpr fun i ↦ by
    refine contMDiff_iff_comp_subtypeVal_boundary.2 ?_
    refine ((contMDiff_sigmaMk («I» := (I)) (M := M) i).comp
      (contMDiff_subtypeVal_boundary (n := n) (M := M i) (k := k))).congr fun x ↦ ?_
    exact Homeomorph.Set.coe_univSigma_symm_apply (fun i ↦ (I).boundary (M i)) ⟨i, x⟩
  contMDiff_invFun := contMDiff_boundarySigmaEquiv_symm M

/-- The boundary identification preserves the component and the underlying point. -/
@[simp]
theorem coe_boundarySigmaDiffeomorph_mk (i : ι) (x : ↥((I).boundary (M i))) :
    (boundarySigmaDiffeomorph (k := k) M ⟨i, x⟩).val = ⟨i, x.val⟩ := by
  unfold boundarySigmaDiffeomorph boundarySigmaEquiv
  exact Homeomorph.Set.coe_univSigma_symm_apply (fun i ↦ (I).boundary (M i)) ⟨i, x⟩

/-- The inverse recovers the component and its boundary point. -/
@[simp]
theorem boundarySigmaDiffeomorph_symm_apply (q : (I).boundary (Σ i, M i)) :
    (boundarySigmaDiffeomorph (k := k) M).symm q =
      ⟨q.val.1, ⟨q.val.2, ModelWithCorners.sigmaMk_mem_boundary_iff.1 q.property⟩⟩ :=
  boundarySigmaEquiv_symm_apply M q

end TauCeti
