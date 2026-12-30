/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Manifold.MFDeriv.Coincidence

/-!
# Finite transverse coincidences in complementary dimensions

At a transverse coincidence of two maps, the derivative ranges together span the target tangent
space. If the sum of the source dimensions is at most the target dimension, rank–nullity and the
dimension formula for the sum of the ranges force both kernels and the intersection of the ranges
to be zero. Thus every compact set of transverse coincidences is finite. For continuous maps from
compact manifolds to a Hausdorff manifold, the whole coincidence set is compact.

## Main results

* `IsCompact.finite_of_transverse_mfderiv` gives finiteness of a compact set of transverse
  coincidences.
* `Continuous.finite_setOf_apply_eq_apply_of_transverse_mfderiv` gives finiteness of the full
  set of coincident pairs for continuous maps from compact manifolds to a Hausdorff manifold.
* `Continuous.finite_inter_range_of_transverse_mfderiv` gives finiteness of the intersection of
  the two images under the same hypotheses. In particular, two transverse immersed circles in a
  surface meet in finitely many points.

## References

* [`finite_inter_closedGeodesicSet_of_isTransverseToGeodesicLifts`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/GeodesicLift.lean#L529-L538)
  is a related finite-intersection result for a curve transverse to geodesic lifts.
-/

public section

open Function Module Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [FiniteDimensional 𝕜 E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners 𝕜 E₀ H₀}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  {E₁ H₁ N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [FiniteDimensional 𝕜 E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {f : N₀ → M} {g : N₁ → M}

/-- A compact set of coincidences is finite if the sum of the source dimensions is at most the
target dimension and the derivative ranges at each pair in the set span the target tangent space. -/
theorem IsCompact.finite_of_transverse_mfderiv {s : Set (N₀ × N₁)} (hs : IsCompact s)
    (hsfg : ∀ p ∈ s, f p.1 = g p.2)
    (hdim : finrank 𝕜 E₀ + finrank 𝕜 E₁ ≤ finrank 𝕜 E)
    (hfg : ∀ p ∈ s, LinearMap.range (mfderiv I₀ I f p.1).toLinearMap ⊔
      LinearMap.range (mfderiv I₁ I g p.2).toLinearMap = ⊤) :
    s.Finite := by
  have hderiv (p : N₀ × N₁) (hp : p ∈ s) :
      Injective (mfderiv I₀ I f p.1) ∧ Injective (mfderiv I₁ I g p.2) ∧
        Disjoint (LinearMap.range (mfderiv I₀ I f p.1).toLinearMap)
          (LinearMap.range (mfderiv I₁ I g p.2).toLinearMap) := by
    -- Express both derivatives as linear maps to the common model of their target tangent spaces.
    let Df : E₀ →ₗ[𝕜] E := (mfderiv I₀ I f p.1).toLinearMap
    let Dg : E₁ →ₗ[𝕜] E := (mfderiv I₁ I g p.2).toLinearMap
    change Injective Df ∧ Injective Dg ∧ Disjoint Df.range Dg.range
    have hsup : Df.range ⊔ Dg.range = ⊤ := hfg p hp
    have hsum := Df.range.finrank_sup_add_finrank_inf_eq Dg.range
    rw [hsup, finrank_top] at hsum
    have hdimf := Df.finrank_range_add_finrank_ker
    have hdimg := Dg.finrank_range_add_finrank_ker
    simp only [← LinearMap.ker_eq_bot, disjoint_iff, ← Submodule.finrank_eq_zero]
    omega
  exact hs.finite_of_disjoint_range_mfderiv hsfg
    (fun p hp ↦ (hderiv p hp).1) (fun p hp ↦ (hderiv p hp).2.1) (fun p hp ↦ (hderiv p hp).2.2)

namespace Continuous

variable [CompactSpace N₀] [CompactSpace N₁] [T2Space M]

/-- Two continuous maps from compact manifolds to a Hausdorff manifold have finitely many
coincidences if the sum of the source dimensions is at most the target dimension and the derivative
ranges at each coincidence span the target tangent space. -/
theorem finite_setOf_apply_eq_apply_of_transverse_mfderiv (hfc : Continuous f) (hgc : Continuous g)
    (hdim : finrank 𝕜 E₀ + finrank 𝕜 E₁ ≤ finrank 𝕜 E)
    (hfg : ∀ a b, f a = g b → LinearMap.range (mfderiv I₀ I f a).toLinearMap ⊔
      LinearMap.range (mfderiv I₁ I g b).toLinearMap = ⊤) :
    {p : N₀ × N₁ | f p.1 = g p.2}.Finite :=
  (isClosed_eq (hfc.comp continuous_fst)
    (hgc.comp continuous_snd)).isCompact.finite_of_transverse_mfderiv (fun _ hp ↦ hp) hdim
    (fun p hp ↦ hfg p.1 p.2 hp)

/-- The images of continuous maps from compact manifolds to a Hausdorff manifold meet in
finitely many points if the sum of the source dimensions is at most the target dimension and the
derivative ranges at each coincidence span the target tangent space. -/
theorem finite_inter_range_of_transverse_mfderiv (hfc : Continuous f) (hgc : Continuous g)
    (hdim : finrank 𝕜 E₀ + finrank 𝕜 E₁ ≤ finrank 𝕜 E)
    (hfg : ∀ a b, f a = g b → LinearMap.range (mfderiv I₀ I f a).toLinearMap ⊔
      LinearMap.range (mfderiv I₁ I g b).toLinearMap = ⊤) :
    (range f ∩ range g).Finite := by
  refine ((hfc.finite_setOf_apply_eq_apply_of_transverse_mfderiv hgc hdim hfg).image
    (fun p ↦ f p.1)).subset ?_
  rintro _ ⟨⟨a, ha⟩, b, hb⟩
  exact ⟨(a, b), ha.trans hb.symm, ha⟩

end Continuous
