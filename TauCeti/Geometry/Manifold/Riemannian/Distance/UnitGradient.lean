/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-!
# Lower bounds for the Riemannian distance from functions with bounded differential

Let `U` be an open subset of a Riemannian manifold `M` and `u : M → F` a `C¹` map on `U` with values
in an inner product space.

* If `‖du‖ ≤ C` on `U`, then a `C¹` curve in `U` from `x` to `y` has length at least
  `dist (u x) (u y) / C` (`TauCeti.Manifold.edist_le_mul_pathELength_of_norm_mvfderiv_le`).
* If `‖du‖ ≤ 1` on `U`, then for all `x y : M` the Riemannian distance from `x` to `y` is
  at least the smaller of `dist (u x) (u y)` and the distance from `x` to the complement of `U`
  (`TauCeti.Manifold.min_edist_le_riemannianEDist`): a curve from `x` to `y` either stays in `U` or
  first reaches the complement.

The second statement compares a function with unit gradient, such as the signed distance of a
hypersurface, with the distance to one of its level sets. No completeness is assumed.
-/

public section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {u : M → F} {U : Set M}

/-- If `‖du‖ ≤ C` on an open set `U`, then `u` changes along a `C¹` curve in `U` by at most `C`
times the length of the curve. -/
theorem edist_le_mul_pathELength_of_norm_mvfderiv_le {C : ℝ≥0} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, F) 1 u U)
    (hdu : ∀ x ∈ U, ∀ v : TangentSpace I x, ‖mvfderiv I u x v‖ ≤ C * ‖v‖)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U) :
    edist (u (γ a)) (u (γ b)) ≤ C * pathELength I γ a b := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, F))]
  refine (riemannianEDist_le_pathELength (hu.comp hγ hγU) rfl rfl hab).trans
    (pathELength_comp_le_mul_of_norm_mfderiv_le
      ((hγ.mdifferentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
      (fun t ht ↦ ?_) fun t ht ↦ ?_)
  · exact (hu.contMDiffAt (hU.mem_nhds (hγU (Ioo_subset_Icc_self ht)))).mdifferentiableAt
      one_ne_zero
  · rw [norm_tangentSpace_vectorSpace]
    exact hdu _ (hγU (Ioo_subset_Icc_self ht)) _

/-- **A lower bound for the distance.** If `‖du‖ ≤ 1` on an open set `U`, then the
Riemannian distance from `x` to any point `y` is at least the smaller of `dist (u x) (u y)` and the
distance from `x` to the complement of `U`. -/
theorem min_edist_le_riemannianEDist (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, F) 1 u U)
    (hdu : ∀ x ∈ U, ∀ v : TangentSpace I x, ‖mvfderiv I u x v‖ ≤ ‖v‖) (x y : M) :
    min (edist (u x) (u y)) (⨅ z ∈ Uᶜ, riemannianEDist I x z) ≤ riemannianEDist I x y := by
  refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  by_cases hmaps : MapsTo γ (Icc 0 1) U
  · refine (min_le_left _ _).trans ?_
    simpa [h0, h1] using edist_le_mul_pathELength_of_norm_mvfderiv_le (C := 1) hU hu
      (by simpa using hdu) zero_le_one hγ hmaps
  · simp only [MapsTo, not_forall] at hmaps
    obtain ⟨t, ht, hγt⟩ := hmaps
    calc min (edist (u x) (u y)) (⨅ z ∈ Uᶜ, riemannianEDist I x z)
        ≤ riemannianEDist I x (γ t) := (min_le_right _ _).trans (iInf₂_le (γ t) hγt)
      _ ≤ pathELength I γ 0 t :=
        riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1
      _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl ht.2

end TauCeti.Manifold
