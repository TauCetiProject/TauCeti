/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Lower bounds for the Riemannian distance from functions with bounded differential

Let `U` be an open subset of a Riemannian manifold `M` and `u : M → F` a `C¹` map on `U` with values
in a normed space. If `‖du‖ ≤ 1` on `U`, then for all `x y : M` the Riemannian distance from `x` to
`y` is at least the smaller of `dist (u x) (u y)` and the distance from `x` to the complement of `U`
(`TauCeti.Manifold.min_edist_le_riemannianEDist`). Indeed a curve from `x` to `y` either stays in
`U`, where its length is bounded below by `TauCeti.Manifold.enorm_sub_le_mul_pathELength`, or first
reaches the complement.

This compares a function with unit gradient, such as the signed distance of a hypersurface, with the
distance to one of its level sets. No completeness is assumed.
-/

public section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : M → F} {U : Set M}

/-- **A lower bound for the distance.** If `‖du‖ ≤ 1` on an open set `U`, then the
Riemannian distance from `x` to any point `y` is at least the smaller of `dist (u x) (u y)` and the
distance from `x` to the complement of `U`. -/
theorem min_edist_le_riemannianEDist (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, F) 1 u U)
    (hdu : ∀ x ∈ U, ∀ v : TangentSpace I x, ‖mvfderiv I u x v‖ ≤ ‖v‖) (x y : M) :
    min (edist (u x) (u y)) (⨅ z ∈ Uᶜ, riemannianEDist I x z) ≤ riemannianEDist I x y := by
  refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  by_cases hmaps : MapsTo γ (Icc 0 1) U
  · refine (min_le_left _ _).trans ?_
    have h := enorm_sub_le_mul_pathELength zero_le_one (hγ.mdifferentiableOn one_ne_zero)
      (hu.comp hγ hmaps)
      (fun t ht ↦ (hu.contMDiffAt (hU.mem_nhds (hmaps ht))).mdifferentiableAt one_ne_zero)
      (C := 1) (fun t ht ↦ by
        simpa only [ENNReal.coe_one, one_mul, ← ofReal_norm] using!
          ENNReal.ofReal_le_ofReal (hdu _ (hmaps ht) _))
    rwa [h0, h1, ← eDist_eq_eNorm_sub, edist_comm, ENNReal.coe_one, one_mul] at h
  · simp only [MapsTo, not_forall] at hmaps
    obtain ⟨t, ht, hγt⟩ := hmaps
    calc min (edist (u x) (u y)) (⨅ z ∈ Uᶜ, riemannianEDist I x z)
        ≤ riemannianEDist I x (γ t) := (min_le_right _ _).trans (iInf₂_le (γ t) hγt)
      _ ≤ pathELength I γ 0 t :=
        riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1
      _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl ht.2

end TauCeti.Manifold
