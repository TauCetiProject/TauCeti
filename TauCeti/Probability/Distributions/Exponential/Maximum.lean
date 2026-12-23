/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Upper bounds for maxima of exponential variables

For finitely many exponential variables of common rate `r > 0`, the expected maximum is at
most `(log N + 1) / r`. No independence is required. The estimate follows by clipping each
variable at `log N / r` and summing the expected excesses, which memorylessness computes
exactly. In particular it bounds maxima of squared moduli of standard complex Gaussians.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144 (the Gaussian maximum estimate).
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

/-- The expected positive excess of an exponential variable above a nonnegative threshold.
This is the integral form of memorylessness applied to the identity function. -/
theorem integral_max_sub_zero_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ x, max (x - s) 0 ∂expMeasure r = exp (-(r * s)) / r := by
  have := isProbabilityMeasure_expMeasure hr
  have hI : Integrable (fun x : ℝ ↦ x) (expMeasure r) := by
    simpa using (integrable_pow_expMeasure (r := r) 1)
  have hpos : ∫⁻ x, ENNReal.ofReal x ∂expMeasure r = ENNReal.ofReal r⁻¹ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (by filter_upwards [ae_pos_expMeasure r] with x hx using hx.le), integral_id_expMeasure hr]
  have h := setLIntegral_Ioi_comp_sub_expMeasure (r := r) hs ENNReal.ofReal
  rw [hpos, measure_Ioi_expMeasure hr, ite_eq_left hs] at h
  have hclip : (fun x : ℝ ↦ ENNReal.ofReal (max (x - s) 0)) =
      (Ioi s).indicator (fun x ↦ ENNReal.ofReal (x - s)) := by
    ext x
    by_cases hx : s < x
    · simp [hx, max_eq_left (sub_nonneg.mpr hx.le)]
    · simp [hx, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
  have hclipI : Integrable (fun x ↦ max (x - s) 0) (expMeasure r) :=
    (hI.sub (integrable_const s)).sup (integrable_const 0)
  apply (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun x : ℝ ↦ le_max_right (x - s) (0 : ℝ)) (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hclipI (Filter.Eventually.of_forall fun _ ↦
    le_max_right _ _), hclip, lintegral_indicator measurableSet_Ioi, h, div_eq_mul_inv,
    ENNReal.ofReal_mul (exp_nonneg _)]

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
  {P : Measure Ω} {X : ι → Ω → ℝ} {r : ℝ}

/-- Clipping exponential variables at any nonnegative threshold bounds their expected maximum.
Only the marginal laws are prescribed; the variables may be dependent. -/
theorem integral_sup'_le_of_hasLaw_expMeasure (hr : 0 < r)
    (hX : ∀ i, HasLaw (X i) (expMeasure r) P) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P ≤
      s + Fintype.card ι * (exp (-(r * s)) / r) := by
  have := isProbabilityMeasure_expMeasure hr
  have := (hX (Classical.arbitrary ι)).isProbabilityMeasure
  have hI (i : ι) : Integrable (X i) P := by
    simpa using (hX i).integrable_pow_expMeasure 1
  have hclip (i : ι) : Integrable (fun ω ↦ max (X i ω - s) 0) P :=
    ((hI i).sub (integrable_const s)).sup (integrable_const 0)
  have hmean (i : ι) : ∫ ω, max (X i ω - s) 0 ∂P = exp (-(r * s)) / r := by
    rw [← Function.comp_def (f := fun x : ℝ ↦ max (x - s) 0),
      (hX i).integral_comp (by fun_prop), integral_max_sub_zero_expMeasure hr hs]
  calc
    _ ≤ ∫ ω, s + ∑ i, max (X i ω - s) 0 ∂P := by
      refine integral_mono (integrable_finset_sup' _ fun i _ ↦ hI i)
        ((integrable_const s).add (integrable_finsetSum Finset.univ fun i _ ↦ hclip i)) fun ω ↦ ?_
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hsum := Finset.single_le_sum (f := fun j ↦ max (X j ω - s) 0)
        (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)
      linarith [le_max_left (X i ω - s) 0]
    _ = _ := by
      rw [integral_add (integrable_const s) (integrable_finsetSum Finset.univ fun i _ ↦ hclip i),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_finsetSum _ fun i _ ↦ hclip i]
      simp only [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The expected maximum of `N ≥ 1` exponential variables with rate `r > 0` is at most
`(log N + 1) / r`, without any independence assumption. -/
theorem integral_sup'_le_log_card_add_one_div_of_hasLaw_expMeasure (hr : 0 < r)
    (hX : ∀ i, HasLaw (X i) (expMeasure r) P) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P ≤
      (log (Fintype.card ι) + 1) / r := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : 0 ≤ log (Fintype.card ι) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h := integral_sup'_le_of_hasLaw_expMeasure hr hX (div_nonneg hlog hr.le)
  rw [mul_div_cancel₀ _ hr.ne', exp_neg, exp_log hN] at h
  convert h using 1
  field_simp

end TauCeti.Probability
