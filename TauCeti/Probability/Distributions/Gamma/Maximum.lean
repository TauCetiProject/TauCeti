/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.StopLoss
import TauCeti.MeasureTheory.Integral.StopLoss

/-!
# Upper bounds for maxima of gamma variables of shape at most one

For finitely many gamma variables of common shape `0 < a ≤ 1` and rate `r > 0`, the expected
maximum is at most `(log N + a) / r`. No independence is required. The estimate follows by
clipping each variable at `log N / r` and summing the expected excesses, bounded by the gamma
stop-loss estimate. Shape one gives the exponential maximum bound; shape and rate both equal
to one half give the maximum bound for squared real standard Gaussians.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144 (the Gaussian maximum estimate).
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : ι → Ω → ℝ} {a r : ℝ} {s : Finset ι}

/-- For any threshold `t ≥ 0`, the expected maximum of gamma variables of shape `0 < a ≤ 1`
and rate `r > 0` indexed by `s` is at most `t + #s * exp (-(r * t)) * (a / r)`.
Only the marginal laws are prescribed. -/
theorem integral_sup'_le_of_hasLaw_gammaMeasure (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r)
    (hs : s.Nonempty) (hX : ∀ i ∈ s, HasLaw (X i) (gammaMeasure a r) P)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂P ≤
      t + s.card * (exp (-(r * t)) * (a / r)) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := (hX hs.choose hs.choose_spec).isProbabilityMeasure
  have hI (i : ι) (hi : i ∈ s) : Integrable (X i) P := by
    simpa only [pow_one] using (hX i hi).integrable_pow_gammaMeasure ha hr 1
  have hexcess (i : ι) (hi : i ∈ s) :
      ∫ ω, max (X i ω - t) 0 ∂P ≤ exp (-(r * t)) * (a / r) := by
    rw [← Function.comp_def (f := fun x : ℝ ↦ max (x - t) 0),
      (hX i hi).integral_comp (by fun_prop)]
    exact integral_max_sub_zero_gammaMeasure_le ha ha₁ hr ht
  calc
    _ ≤ t + ∑ i ∈ s, ∫ ω, max (X i ω - t) 0 ∂P :=
      TauCeti.integral_sup'_le_add_sum_integral_max_sub_zero hs hI t
    _ ≤ t + ∑ _i ∈ s, exp (-(r * t)) * (a / r) :=
      add_le_add le_rfl (Finset.sum_le_sum hexcess)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The expected maximum of `N ≥ 1` gamma variables with shape `0 < a ≤ 1` and rate `r > 0`
is at most `(log N + a) / r`, without any independence assumption. -/
theorem integral_sup'_le_log_card_add_shape_div_of_hasLaw_gammaMeasure
    (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r) (hs : s.Nonempty)
    (hX : ∀ i ∈ s, HasLaw (X i) (gammaMeasure a r) P) :
    ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂P ≤ (log s.card + a) / r := by
  have hN : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hlog : 0 ≤ log s.card := log_nonneg (by exact_mod_cast hs.card_pos)
  have h := integral_sup'_le_of_hasLaw_gammaMeasure ha ha₁ hr hs hX (div_nonneg hlog hr.le)
  rw [mul_div_cancel₀ _ hr.ne', exp_neg, exp_log hN] at h
  convert h using 1
  field_simp

end TauCeti.Probability
