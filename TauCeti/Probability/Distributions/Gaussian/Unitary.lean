/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Inner products against a standard Gaussian vector over `ℝ` or `ℂ`

Regard `EuclideanSpace 𝕜 ι` as a real inner product space and give it its standard Gaussian
measure `stdGaussian`. Every `𝕜`-linear isometry is a real isometry, so it preserves this
measure. Two vectors of equal norm are related by such an isometry, hence the scalar
`⟪g, v⟫_𝕜` has a law that depends on `v` only through `‖v‖`. Consequently, for every real `r`,
the integral of `‖⟪g, v⟫_𝕜‖ₑ ^ r` is `‖v‖ₑ ^ r` times the same integral for a unit vector.
That constant is positive, and it is finite for `r ≥ 0`.

Over `ℂ` this is the statement that a circular complex Gaussian coordinate is
rotation invariant. These identities turn a norm into an average of scalar moduli,
which transfers scalar moment comparisons for random sums to inner-product spaces.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace EuclideanSpace

variable {𝕜 ι : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι]

/-- Under the standard Gaussian measure on `EuclideanSpace 𝕜 ι`, the law of the scalar `⟪g, v⟫_𝕜`
depends on `v` only through its norm. -/
theorem map_inner_stdGaussian_eq_of_norm_eq {v w : EuclideanSpace 𝕜 ι} (h : ‖v‖ = ‖w‖) :
    (stdGaussian (EuclideanSpace 𝕜 ι)).map (fun g ↦ ⟪g, v⟫_𝕜) =
      (stdGaussian (EuclideanSpace 𝕜 ι)).map (fun g ↦ ⟪g, w⟫_𝕜) := by
  obtain ⟨U, rfl⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq_of_norm_eq 𝕜 h
  -- `U⁻¹` is also a real linear isometry, so it preserves the standard Gaussian measure.
  have hU : (stdGaussian (EuclideanSpace 𝕜 ι)).map U.symm = stdGaussian (EuclideanSpace 𝕜 ι) :=
    stdGaussian_map { U.symm.toLinearEquiv.restrictScalars ℝ with norm_map' := U.symm.norm_map }
  have hcomp : (fun g ↦ ⟪g, U v⟫_𝕜) = (fun g ↦ ⟪g, v⟫_𝕜) ∘ U.symm := by
    ext g
    simpa using U.inner_map_map (U.symm g) v
  rw [hcomp, ← Measure.map_map (by fun_prop) U.symm.continuous.measurable, hU]

/-- For a nonzero vector `e`, every real power of `‖⟪g, e⟫_𝕜‖ₑ` has positive integral under the
standard Gaussian measure: `⟪g, e⟫_𝕜` does not vanish almost surely. -/
theorem lintegral_eNorm_inner_rpow_stdGaussian_pos {e : EuclideanSpace 𝕜 ι} (he : e ≠ 0)
    (r : ℝ) : 0 < ∫⁻ g, ‖⟪g, e⟫_𝕜‖ₑ ^ r ∂stdGaussian (EuclideanSpace 𝕜 ι) := by
  rw [pos_iff_ne_zero]
  intro h
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  -- The real functional `g ↦ re ⟪e, g⟫_𝕜` would vanish almost surely, but its variance is
  -- the square of its norm, which is positive.
  let L : StrongDual ℝ (EuclideanSpace 𝕜 ι) :=
    RCLike.reCLM.comp ((innerSL 𝕜 e).restrictScalars ℝ)
  have hL : L =ᵐ[stdGaussian (EuclideanSpace 𝕜 ι)] 0 := by
    filter_upwards [h] with g hg
    have hg' : ‖⟪g, e⟫_𝕜‖ₑ ^ r = 0 := hg
    simp only [ENNReal.rpow_eq_zero_iff, eNorm_ne_top, false_and, or_false, eNorm_eq_zero] at hg'
    simp [L, ← inner_conj_symm e g, hg'.1]
  have hvar := variance_dual_stdGaussian L
  rw [variance_congr hL, variance_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hvar
  have hLe : L e = ‖e‖ ^ 2 := by simp [L]
  rw [hvar] at hLe
  exact he (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hLe.symm))

/-- Every nonnegative absolute moment of `⟪g, e⟫_𝕜` under the standard Gaussian measure is
finite. -/
theorem lintegral_eNorm_inner_rpow_stdGaussian_lt_top (e : EuclideanSpace 𝕜 ι) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫⁻ g, ‖⟪g, e⟫_𝕜‖ₑ ^ r ∂stdGaussian (EuclideanSpace 𝕜 ι) < ∞ := by
  have hm : MemLp (fun g : EuclideanSpace 𝕜 ι ↦ ⟪g, e⟫_𝕜) (ENNReal.ofReal r)
      (stdGaussian (EuclideanSpace 𝕜 ι)) :=
    (IsGaussian.memLp_id _ _ ENNReal.ofReal_ne_top).of_le_mul (c := ‖e‖)
      (by fun_prop) (ae_of_all _ fun g ↦ by
        simpa [mul_comm] using norm_inner_le_norm (𝕜 := 𝕜) g e)
  rcases hr.eq_or_lt with rfl | hr
  · simp
  simpa [ENNReal.toReal_ofReal hr.le] using
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top hm.eLpNorm_lt_top

/-- Every real power of `‖⟪g, v⟫_𝕜‖ₑ` has, under the standard Gaussian measure, integral
`‖v‖ₑ ^ r` times that for any fixed unit vector `e`. -/
theorem lintegral_eNorm_inner_rpow_stdGaussian {e : EuclideanSpace 𝕜 ι} (he : ‖e‖ = 1)
    (v : EuclideanSpace 𝕜 ι) (r : ℝ) :
    ∫⁻ g, ‖⟪g, v⟫_𝕜‖ₑ ^ r ∂stdGaussian (EuclideanSpace 𝕜 ι) =
      ‖v‖ₑ ^ r * ∫⁻ g, ‖⟪g, e⟫_𝕜‖ₑ ^ r ∂stdGaussian (EuclideanSpace 𝕜 ι) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rcases lt_trichotomy r 0 with hr | rfl | hr
    · have he0 : e ≠ 0 := by
        rw [← norm_ne_zero_iff, he]
        exact one_ne_zero
      simp [ENNReal.zero_rpow_of_neg hr,
        ENNReal.top_mul (lintegral_eNorm_inner_rpow_stdGaussian_pos he0 r).ne']
    · simp
    · simp [ENNReal.zero_rpow_of_pos hr]
  -- Write `v` as its norm times the unit vector `u`, which has the same law as `e`.
  set u : EuclideanSpace 𝕜 ι := (‖v‖⁻¹ : 𝕜) • v
  have hu : ‖u‖ = ‖e‖ := by
    rw [he, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hvu : v = (‖v‖ : 𝕜) • u := by
    rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)), one_smul]
  have hmeas (w : EuclideanSpace 𝕜 ι) : Measurable fun g : EuclideanSpace 𝕜 ι ↦ ⟪g, w⟫_𝕜 := by
    fun_prop
  calc ∫⁻ g, ‖⟪g, v⟫_𝕜‖ₑ ^ r ∂stdGaussian (EuclideanSpace 𝕜 ι)
      = ∫⁻ g, ‖v‖ₑ ^ r * ‖⟪g, u⟫_𝕜‖ₑ ^ r ∂stdGaussian (EuclideanSpace 𝕜 ι) := by
        refine lintegral_congr fun g ↦ ?_
        conv_lhs => rw [hvu, inner_smul_right, eNorm_mul,
          ENNReal.mul_rpow_of_ne_top eNorm_ne_top eNorm_ne_top]
        simp
    _ = ‖v‖ₑ ^ r *
          ∫⁻ z, ‖z‖ₑ ^ r ∂(stdGaussian (EuclideanSpace 𝕜 ι)).map (fun g ↦ ⟪g, u⟫_𝕜) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero (by simpa using hv)
          eNorm_ne_top), lintegral_map (by fun_prop) (hmeas u)]
    _ = _ := by
        rw [map_inner_stdGaussian_eq_of_norm_eq hu, lintegral_map (by fun_prop) (hmeas e)]

end EuclideanSpace
