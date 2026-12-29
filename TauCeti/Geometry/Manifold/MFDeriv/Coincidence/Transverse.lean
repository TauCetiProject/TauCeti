/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Manifold.MFDeriv.Coincidence

/-!
# Finite transverse coincidences in complementary dimensions

At a transverse coincidence of two maps with injective derivatives, the two tangent ranges
span the target tangent space. If the source dimensions add to the target dimension, the
dimension formula for their sum forces the ranges to be disjoint. This gives finiteness of the
coincidence set for continuous maps from compact manifolds to a Hausdorff manifold.

## Main results

* `TauCeti.finite_setOf_apply_eq_apply_of_transverse_mfderiv` gives finiteness of the pairs
  of coincident parameters.
* `TauCeti.finite_inter_range_of_transverse_mfderiv` gives finiteness of the intersection of the
  two images. In particular, two transverse immersed circles in a surface meet in finitely
  many points.

## References

* [`finite_inter_closedGeodesicSet_of_isTransverseToGeodesicLifts`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/GeodesicLift.lean#L529-L538)
  is a related finite-intersection result for a curve transverse to geodesic lifts.
-/

public section

open Function Module Set

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [FiniteDimensional 𝕜 E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners 𝕜 E₀ H₀}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [CompactSpace N₀]
  {E₁ H₁ N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [FiniteDimensional 𝕜 E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [CompactSpace N₁]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {f : N₀ → M} {g : N₁ → M}

/-- Two continuous maps from compact manifolds to a Hausdorff manifold have finitely many
coincidences if the source dimensions sum to the target dimension and at each coincidence the
derivatives are injective and their ranges span the target tangent space. -/
theorem finite_setOf_apply_eq_apply_of_transverse_mfderiv (hfc : Continuous f) (hgc : Continuous g)
    (hdim : finrank 𝕜 E₀ + finrank 𝕜 E₁ = finrank 𝕜 E)
    (hf : ∀ a b, f a = g b → Injective (mfderiv I₀ I f a))
    (hg : ∀ a b, f a = g b → Injective (mfderiv I₁ I g b))
    (hfg : ∀ a b, f a = g b → LinearMap.range (mfderiv I₀ I f a).toLinearMap ⊔
      LinearMap.range (mfderiv I₁ I g b).toLinearMap = ⊤) :
    {p : N₀ × N₁ | f p.1 = g p.2}.Finite := by
  refine finite_setOf_apply_eq_apply_of_disjoint_range_mfderiv hfc hgc hf hg ?_
  intro a b hab
  -- Express both derivatives as linear maps to the common model of their target tangent spaces.
  let Df : E₀ →ₗ[𝕜] E := (mfderiv I₀ I f a).toLinearMap
  let Dg : E₁ →ₗ[𝕜] E := (mfderiv I₁ I g b).toLinearMap
  change Disjoint Df.range Dg.range
  have hsup : Df.range ⊔ Dg.range = ⊤ := hfg a b hab
  have hrank := Df.range.finrank_sup_add_finrank_inf_eq Dg.range
  rw [hsup, finrank_top, LinearMap.finrank_range_of_inj (f := Df) (hf a b hab),
    LinearMap.finrank_range_of_inj (f := Dg) (hg a b hab), hdim] at hrank
  exact disjoint_iff.2 (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 hrank))

/-- The images of continuous maps from compact manifolds to a Hausdorff manifold meet in
finitely many points if the source dimensions sum to the target dimension and at each
coincidence the derivatives are injective and their ranges span the target tangent space. -/
theorem finite_inter_range_of_transverse_mfderiv (hfc : Continuous f) (hgc : Continuous g)
    (hdim : finrank 𝕜 E₀ + finrank 𝕜 E₁ = finrank 𝕜 E)
    (hf : ∀ a b, f a = g b → Injective (mfderiv I₀ I f a))
    (hg : ∀ a b, f a = g b → Injective (mfderiv I₁ I g b))
    (hfg : ∀ a b, f a = g b → LinearMap.range (mfderiv I₀ I f a).toLinearMap ⊔
      LinearMap.range (mfderiv I₁ I g b).toLinearMap = ⊤) :
    (range f ∩ range g).Finite := by
  refine ((finite_setOf_apply_eq_apply_of_transverse_mfderiv hfc hgc hdim hf hg hfg).image
    (fun p ↦ f p.1)).subset ?_
  rintro _ ⟨⟨a, ha⟩, b, hb⟩
  exact ⟨(a, b), ha.trans hb.symm, ha⟩

end TauCeti
