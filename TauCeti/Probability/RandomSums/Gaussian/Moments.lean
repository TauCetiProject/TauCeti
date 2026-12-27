/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.StopLoss

/-!
# Moments of a standard Gaussian modulus and its excess

For a real or circular complex standard Gaussian `g`, the `Lᵖ` norm of `g` is at most `√(p - 1)`
for `p ≥ 2`. At every positive finite moment, the excess of its modulus over `t ≥ 0` has norm at
most `exp (-t² / (2p)) ‖g‖ₚ`. This exponential gain allows a logarithmic truncation threshold
in comparisons of Gaussian sums with sign or phase sums.

Both bounds use the gamma law of the squared modulus
(`MeasureTheory.Measure.IsStandardGaussianLaw.map_norm_sq`). The first uses log-convexity of
the Gamma function. The second follows from the excess bound for `‖g‖²`
(`MeasureTheory.Measure.IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_rpow_le`), which uses
the translated density estimate for shapes at most one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§7.1–7.2, pp. 71–73 and 82–85.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}
  {p t : ℝ}

private theorem integral_norm_rpow_eq_gamma (hν : IsStandardGaussianLaw ν) (p : ℝ) :
    ∫ z, ‖z‖ ^ p ∂ν = ∫ x, x ^ (p / 2) ∂gammaMeasure
      ((1 + ‖(RCLike.I : 𝕜)‖) / 2) ((1 + ‖(RCLike.I : 𝕜)‖) / 2) := by
  rw [← hν.map_norm_sq, integral_map (by fun_prop) (by fun_prop)]
  simp only [Real.sq_rpow_div_two (norm_nonneg _)]

/-- A standard real or circular complex Gaussian has `Lᵖ` norm at most `√(p - 1)` for `p ≥ 2`. -/
theorem IsStandardGaussianLaw.eLpNorm_id_le_sqrt_sub_one (hν : IsStandardGaussianLaw ν)
    (hp : 2 ≤ p) : eLpNorm id (.ofReal p) ν ≤ ENNReal.ofReal √(p - 1) := by
  let c := (1 + ‖(RCLike.I : 𝕜)‖) / 2
  have hc : 1 / 2 ≤ c := by unfold c; linarith [norm_nonneg (RCLike.I : 𝕜)]
  have hc₀ : 0 < c := by linarith
  have hp₀ : 0 < p := by linarith
  have h : (c + p / 2 - 1) / c ≤ p - 1 := by
    rw [div_le_iff₀ hc₀]
    nlinarith
  have hm : ∫ x, x ^ (p / 2) ∂gammaMeasure c c ≤ (p - 1) ^ (p / 2) := by
    rw [integral_rpow_gammaMeasure hc₀ hc₀ (by linarith), mul_div_assoc]
    calc
      _ ≤ c ^ (-(p / 2)) * (c + p / 2 - 1) ^ (p / 2) :=
        mul_le_mul_of_nonneg_left (Gamma_add_div_Gamma_le_rpow_of_one_le hc₀ (by linarith))
          (by positivity)
      _ = ((c + p / 2 - 1) / c) ^ (p / 2) := by
        rw [Real.div_rpow (by linarith) hc₀.le, Real.rpow_neg hc₀.le, ← div_eq_inv_mul]
      _ ≤ _ := Real.rpow_le_rpow (div_nonneg (by linarith) hc₀.le) h (by positivity)
  rw [(hν.memLp_id ENNReal.ofReal_ne_top).eLpNorm_eq_integral_rpow_norm (by positivity)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀.le]
  simp only [id_eq]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    ((integral_norm_rpow_eq_gamma hν p).trans_le hm) (by positivity : 0 ≤ p⁻¹)).trans_eq ?_)
  rw [Real.rpow_div_two_eq_sqrt _ (by linarith : 0 ≤ p - 1),
    Real.rpow_rpow_inv (sqrt_nonneg _) hp₀.ne']

/-- **Excess of a squared standard Gaussian modulus.** For `p > 0` and `s ≥ 0`, the moment of
order `p / 2` of the excess of `‖g‖²` over `s` is at most `exp (-s / 2)` times the `p`-th absolute
moment of `g`. -/
theorem IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_rpow_le
    (hν : IsStandardGaussianLaw ν) (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z, max (‖z‖ ^ 2 - s) 0 ^ (p / 2) ∂ν ≤ exp (-(s / 2)) * ∫ z, ‖z‖ ^ p ∂ν := by
  let c := (1 + ‖(RCLike.I : 𝕜)‖) / 2
  have hc : 1 / 2 ≤ c ∧ c ≤ 1 := by
    unfold c
    rw [RCLike.norm_I]
    split_ifs <;> norm_num
  calc
    _ = ∫ x, max (x - s) 0 ^ (p / 2) ∂gammaMeasure c c := by
      rw [← integral_map (φ := fun z : 𝕜 ↦ ‖z‖ ^ 2) (f := fun x ↦ max (x - s) 0 ^ (p / 2))
        (by fun_prop) (by fun_prop), hν.map_norm_sq]
    _ ≤ exp (-(c * s)) * ∫ z, ‖z‖ ^ p ∂ν := by
      rw [integral_norm_rpow_eq_gamma hν]
      exact integral_max_sub_zero_rpow_gammaMeasure_le (by linarith) hc.2 (by linarith) hs
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith))
      (integral_nonneg fun _ ↦ by positivity)

/-- At every positive order the moment of the excess of a standard Gaussian modulus over
`t ≥ 0` is at most `exp (-t² / 2)` times the full moment. -/
theorem IsStandardGaussianLaw.integral_max_norm_sub_zero_rpow_le (hν : IsStandardGaussianLaw ν)
    (hp : 0 < p) (ht : 0 ≤ t) :
    ∫ z, max (‖z‖ - t) 0 ^ p ∂ν ≤ exp (-t ^ 2 / 2) * ∫ z, ‖z‖ ^ p ∂ν := by
  have hint : Integrable (fun z ↦ ‖z‖ ^ p) ν := by
    simpa only [ENNReal.toReal_ofReal hp.le, id_eq] using
      (hν.memLp_id (p := .ofReal p) ENNReal.ofReal_ne_top).integrable_norm_rpow
        (by positivity) ENNReal.ofReal_ne_top
  have hdom : Integrable (fun z ↦ max (‖z‖ ^ 2 - t ^ 2) 0 ^ (p / 2)) ν := by
    refine hint.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← Real.sq_rpow_div_two (norm_nonneg z) p]
    exact Real.rpow_le_rpow (by positivity) (max_le (sub_le_self _ (sq_nonneg _))
      (sq_nonneg _)) (by positivity)
  rw [neg_div]
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hdom
    (.of_forall fun z ↦ ?_)).trans (hν.integral_max_norm_sq_sub_zero_rpow_le hp (sq_nonneg t))
  dsimp only
  rw [← Real.sq_rpow_div_two (le_max_right (‖z‖ - t) 0) p]
  refine Real.rpow_le_rpow (sq_nonneg _) ?_ (by positivity)
  rcases le_total ‖z‖ t with h | h
  · simp [max_eq_right (sub_nonpos.mpr h)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  exact le_max_of_le_left (by nlinarith)

/-- For `p > 0` and `t ≥ 0`, the `Lᵖ` norm of the excess `(‖g‖ - t)⁺` of a standard Gaussian
modulus over `t` is at most `exp (-t² / (2p)) ‖g‖ₚ`. -/
theorem IsStandardGaussianLaw.eLpNorm_excess_le (hν : IsStandardGaussianLaw ν)
    (hp : 0 < p) (ht : 0 ≤ t) :
    eLpNorm (fun z ↦ max (‖z‖ - t) 0) (.ofReal p) ν ≤
      ENNReal.ofReal (exp (-t ^ 2 / (2 * p))) * eLpNorm id (.ofReal p) ν := by
  have hm := hν.memLp_id (p := .ofReal p) ENNReal.ofReal_ne_top
  have he : MemLp (fun z ↦ max (‖z‖ - t) 0) (.ofReal p) ν := by
    refine hm.mono (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ ht) (norm_nonneg _)
  rw [he.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
    hm.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.ofReal_mul (exp_nonneg _)]
  simp only [Real.norm_of_nonneg (le_max_right _ _), id_eq]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    (hν.integral_max_norm_sub_zero_rpow_le hp ht) (by positivity : 0 ≤ p⁻¹)).trans_eq ?_)
  rw [Real.mul_rpow (exp_nonneg _) (integral_nonneg fun _ ↦ by positivity), ← Real.exp_mul,
    show -t ^ 2 / 2 * p⁻¹ = -t ^ 2 / (2 * p) by ring]

end MeasureTheory.Measure
