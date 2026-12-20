/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Basic
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# The generating function of the Legendre functions of the second kind

For `t > 1` the Legendre functions of the second kind of integer degree are Heine's integrals
`Qₙ(t) = ∫₀^∞ (t + √(t² - 1) cosh u)⁻⁽ⁿ⁺¹⁾ du` (`Complex.legendreQ`). Summing the geometric series
under the integral sign gives their generating function, for every complex `h` with
`‖h‖ < t + √(t² - 1)`,

`∑ₙ Qₙ(t) hⁿ = ∫₀^∞ (t + √(t² - 1) cosh u - h)⁻¹ du`.

For real `h < t - √(t² - 1)` the integral is elementary, and equals
`log ((t - h + R) / √(t² - 1)) / R` with `R = √(1 - 2 t h + h²)` (DLMF 14.7.22).

## Main results

* `Complex.hasSum_legendreQ_natCast_mul_pow`: the generating function as an integral.
* `Complex.hasSum_legendreQ_natCast_mul_ofReal_pow`: DLMF 14.7.22.

## References

* NIST *Digital Library of Mathematical Functions*, 14.7.22, <https://dlmf.nist.gov/14.7.E22>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., §15·3–15·31,
  pp. 316–317.
* B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMF/Legendre/FerrersFourier.lean`, has DLMF 14.7.22 (`associatedQ_generating`), with a different
  proof.
-/

public section

open MeasureTheory Set

namespace Complex

variable {t : ℝ}

/-- The integrand of Heine's integral for integer degree, times `hⁿ`. -/
private theorem cpow_neg_natCast_add_one_mul_pow (x : ℝ) (h : ℂ) (n : ℕ) :
    (x : ℂ) ^ (-((n : ℂ) + 1)) * h ^ n = (x : ℂ)⁻¹ * (h / x) ^ n := by
  rw [cpow_neg, ← Nat.cast_add_one, cpow_natCast, div_pow, pow_succ, mul_inv]
  ring

/-- For `-1 ≤ t ≤ 1` the integrand of `Complex.legendreQ` is constant, so the integral takes the
value `0` by convention. -/
private theorem legendreQ_eq_zero_of_le_one (ht₀ : -1 ≤ t) (ht : t ≤ 1) (ν : ℂ) :
    legendreQ ν t = 0 := by
  simp [legendreQ_def, Real.sqrt_eq_zero_of_nonpos (by nlinarith : t ^ 2 - 1 ≤ 0),
    measureReal_def]

/-- **The generating function of the `Qₙ` as an integral.** For complex `h` with
`‖h‖ < t + √(t² - 1)`, `∑ₙ Qₙ(t) hⁿ = ∫₀^∞ (t + √(t² - 1) cosh u - h)⁻¹ du`. The statement has
content for `t > 1`; for `t ≤ 1` the integrals diverge and both sides are `0` by convention. -/
theorem hasSum_legendreQ_natCast_mul_pow {h : ℂ} (hh : ‖h‖ < t + √(t ^ 2 - 1)) :
    HasSum (fun n : ℕ ↦ legendreQ n t * h ^ n)
      (∫ u in Ioi (0 : ℝ), (((t + √(t ^ 2 - 1) * Real.cosh u : ℝ) : ℂ) - h)⁻¹) := by
  rcases le_or_gt t 1 with ht | ht
  · have ht₀ : 0 ≤ t := by
      by_contra! h₀
      have : √(t ^ 2 - 1) ≤ -t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      linarith [norm_nonneg h]
    simp [legendreQ_eq_zero_of_le_one (by linarith) ht, measureReal_def,
      Real.sqrt_eq_zero_of_nonpos (by nlinarith : t ^ 2 - 1 ≤ 0)]
  have hs : 0 < √(t ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  set b : ℝ → ℝ := fun u ↦ t + √(t ^ 2 - 1) * Real.cosh u
  set ρ := t + √(t ^ 2 - 1)
  have hρ : 0 < ρ := by positivity
  have hb (u : ℝ) : ρ ≤ b u := by
    have := le_mul_of_one_le_right hs.le (Real.one_le_cosh u)
    simp only [b, ρ]
    linarith
  have hb₀ (u : ℝ) : 0 < b u := hρ.trans_le (hb u)
  have hint (n : ℕ) : Integrable (fun u ↦ (b u : ℂ)⁻¹ * (h / b u) ^ n) (volume.restrict (Ioi 0)) :=
    ((integrableOn_legendreQ_integrand (ν := n) (by simp; linarith [n.cast_nonneg (α := ℝ)])
      ht).mul_const (h ^ n)).congr (.of_forall fun u ↦ cpow_neg_natCast_add_one_mul_pow _ _ _)
  -- The terms are dominated by a geometric series times the integrable function `1 / b`.
  have hle (n : ℕ) (u : ℝ) : ‖(b u : ℂ)⁻¹ * (h / b u) ^ n‖ ≤ (b u)⁻¹ * (‖h‖ / ρ) ^ n := by
    rw [norm_mul, norm_pow, norm_div, norm_inv, norm_real,
      Real.norm_of_nonneg (hb₀ u).le]
    gcongr
    exact hb u
  have hsum : Summable fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖(b u : ℂ)⁻¹ * (h / b u) ^ n‖ := by
    have hbi := TauCeti.integrableOn_Ioi_inv_add_mul_cosh hs (a := t) (by linarith)
    refine .of_nonneg_of_le (fun n ↦ integral_nonneg fun u ↦ norm_nonneg _)
      (fun n ↦ integral_mono (hint n).norm (hbi.mul_const _) (hle n)) ?_
    simp only [integral_mul_const]
    exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ).2 hh)).mul_left _
  convert hasSum_integral_of_summable_integral_norm hint hsum using 1
  · funext n
    rw [legendreQ_def, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun u ↦ cpow_neg_natCast_add_one_mul_pow _ _ _)
  · refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hb' : (b u : ℂ) ≠ 0 := ofReal_ne_zero.2 (hb₀ u).ne'
    have hq : ‖h / b u‖ < 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg (hb₀ u).le, div_lt_one (hb₀ u)]
      exact hh.trans_le (hb u)
    simp only [tsum_mul_left]
    rw [tsum_geometric_of_norm_lt_one hq, ← mul_inv, mul_one_sub, mul_div_cancel₀ _ hb']

/-- **DLMF 14.7.22**: for real `h` with `-(t + √(t² - 1)) < h < t - √(t² - 1)`,
`∑ₙ Qₙ(t) hⁿ = log ((t - h + R) / √(t² - 1)) / R` with `R = √(1 - 2 t h + h²)`. In particular this
holds for `|h| < t - √(t² - 1)`. The statement has content for `t > 1`; for `t ≤ 1` both sides are
`0` by convention. -/
theorem hasSum_legendreQ_natCast_mul_ofReal_pow {h : ℝ}
    (h₁ : -(t + √(t ^ 2 - 1)) < h) (h₂ : h < t - √(t ^ 2 - 1)) :
    HasSum (fun n : ℕ ↦ legendreQ n t * (h : ℂ) ^ n)
      (Real.log ((t - h + √(1 - 2 * t * h + h ^ 2)) / √(t ^ 2 - 1)) /
        √(1 - 2 * t * h + h ^ 2) : ℝ) := by
  rcases le_or_gt t 1 with ht | ht
  · simp [legendreQ_eq_zero_of_le_one (by linarith) ht,
      Real.sqrt_eq_zero_of_nonpos (by nlinarith : t ^ 2 - 1 ≤ 0)]
  have hs₀ : 0 < t ^ 2 - 1 := by nlinarith
  have hs : 0 < √(t ^ 2 - 1) := Real.sqrt_pos.2 hs₀
  have hR : (t - h) ^ 2 - √(t ^ 2 - 1) ^ 2 = 1 - 2 * t * h + h ^ 2 := by
    rw [Real.sq_sqrt hs₀.le]
    ring
  convert hasSum_legendreQ_natCast_mul_pow (t := t) (h := h)
    (by rw [norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith) using 1
  rw [← hR, ← TauCeti.integral_Ioi_inv_add_mul_cosh hs (by linarith), ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  push_cast
  ring

end Complex
