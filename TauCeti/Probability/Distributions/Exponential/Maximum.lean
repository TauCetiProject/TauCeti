/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.MeasureTheory.Integral.StopLoss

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

variable {Ω ι : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : ι → Ω → ℝ} {r : ℝ} {s : Finset ι}

/-- For any threshold `t ≥ 0`, the expected maximum of rate-`r` exponential variables indexed by
`s` is at most `t + #s * (exp (-(r * t)) / r)`. Only the marginal laws are prescribed. -/
theorem integral_sup'_le_of_hasLaw_expMeasure (hr : 0 < r) (hs : s.Nonempty)
    (hX : ∀ i ∈ s, HasLaw (X i) (expMeasure r) P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂P ≤
      t + s.card * (exp (-(r * t)) / r) := by
  have := isProbabilityMeasure_expMeasure hr
  obtain ⟨i, hi⟩ := hs
  have := (hX i hi).isProbabilityMeasure
  have hI (i : ι) (hi : i ∈ s) : Integrable (X i) P := by
    simpa using (hX i hi).integrable_pow_expMeasure 1
  calc
    _ ≤ t + ∑ i ∈ s, ∫ ω, max (X i ω - t) 0 ∂P :=
      TauCeti.integral_sup'_le_add_sum_integral_max_sub_zero ⟨i, hi⟩ hI t
    _ = _ := by
      rw [Finset.sum_congr rfl (fun i hi ↦ (hX i hi).integral_max_sub_zero_expMeasure hr ht),
        Finset.sum_const, nsmul_eq_mul]

/-- The expected maximum of `N ≥ 1` exponential variables with rate `r > 0` is at most
`(log N + 1) / r`, without any independence assumption. -/
theorem integral_sup'_le_log_card_add_one_div_of_hasLaw_expMeasure (hr : 0 < r)
    (hs : s.Nonempty) (hX : ∀ i ∈ s, HasLaw (X i) (expMeasure r) P) :
    ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂P ≤ (log s.card + 1) / r := by
  have hN : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hlog : 0 ≤ log s.card := log_nonneg (by exact_mod_cast hs.card_pos)
  have h := integral_sup'_le_of_hasLaw_expMeasure hr hs hX (div_nonneg hlog hr.le)
  rw [mul_div_cancel₀ _ hr.ne', exp_neg, exp_log hN] at h
  convert h using 1
  field_simp

end TauCeti.Probability
