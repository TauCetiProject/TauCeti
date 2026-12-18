/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.Probability.Moments.Poisson.MGF
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Log.Bennett
import TauCeti.Probability.Moments.Poisson.Chernoff

/-!
# Multiplicative Chernoff tails under a Poisson moment bound

Let `S` be a real random variable with the upper (lower) Poisson moment bound with parameter `m`,
`TauCeti.Probability.HasPoissonUpperMGF S m μ` (`TauCeti.Probability.HasPoissonLowerMGF S m μ`):
`E exp (t S) ≤ exp (m (e^t - 1))` for every `t ≥ 0` (every `t ≤ 0`). This holds for sums of
independent `[0, 1]`-valued variables with mean sum `m`, and for sums under the
Panconesi-Srinivasan condition. This file turns these bounds into the multiplicative Chernoff
tail bounds, with explicit constants and nothing else assumed about `S` or `μ`:

* for `δ ≥ 0`, `P(S ≥ (1 + δ) m) ≤ exp (-m klFun (1 + δ)) = (e^δ / (1 + δ)^(1 + δ))^m`, which is
  at most `exp (-δ² m / (2 + δ))`, and at most `exp (-δ² m / 3)` when `δ ≤ 1`;
* for `R ≥ 6 m`, `P(S ≥ R) ≤ 2^(-R)`;
* for `0 ≤ δ ≤ 1`, `P(S ≤ (1 - δ) m) ≤ exp (-m klFun (1 - δ)) = (e^(-δ) / (1 - δ)^(1 - δ))^m`;
* for every `δ ≥ 0`, `P(S ≤ (1 - δ) m) ≤ exp (-δ² m / 2)`.

Here `InformationTheory.klFun x = x log x + 1 - x`. Either predicate forces `μ` to be a finite
measure of mass at most `1`, so no probability hypothesis is needed, and the bounds also hold,
trivially, for `m < 0`. The lower predicate also forces `S ≥ 0` almost surely: `P(S ≤ c) = 0` for
every `c < 0`.

The exact forms come from Chernoff's method at the optimal parameter
(`TauCeti.Probability.measureReal_ge_le_rpow_mul_exp_of_mgf_le` and
`TauCeti.Probability.measureReal_le_le_rpow_mul_exp_of_mgf_le`); the quadratic forms come from the
comparison `u² / (2 (1 + u / 3)) ≤ klFun (1 + u)` for `u ≥ -1` (`Real.sq_div_le_bennettH`).

## Main statements

* `TauCeti.Probability.HasPoissonUpperMGF.measureReal_ge_le_exp_neg_mul_klFun`,
  `TauCeti.Probability.HasPoissonUpperMGF.measureReal_ge_le_exp_neg_sq_mul_div_two_add` and
  `TauCeti.Probability.HasPoissonUpperMGF.measureReal_ge_le_exp_neg_sq_mul_div_three`:
  the multiplicative upper tail.
* `TauCeti.Probability.HasPoissonUpperMGF.measureReal_ge_le_two_rpow_neg`: the far upper tail.
* `TauCeti.Probability.HasPoissonLowerMGF.measureReal_le_le_exp_neg_mul_klFun`: the
  multiplicative lower tail.
* `TauCeti.Probability.HasPoissonLowerMGF.measureReal_le_le_exp_neg_sq_mul_div_two`: the quadratic
  lower tail.

## References

* M. Mitzenmacher and E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University Press
  (2017), Chapter 4, Theorems 4.4 and 4.5.
* M. Goemans, *Chernoff bounds, and some applications*, MIT 18.310 lecture notes (2015),
  Theorem 4.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018), Section 2.3,
  Exercise 2.3.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real InformationTheory
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {S : Ω → ℝ} {m δ : ℝ}

/-- Under a finite measure of mass at most `1`, every probability is at most `exp (-x)` for
`x ≤ 0`; this covers the cases of the tail bounds whose right-hand side is at least `1`. -/
private theorem measureReal_le_exp_neg_of_nonpos [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ 1)
    (s : Set Ω) {x : ℝ} (hx : x ≤ 0) : μ.real s ≤ exp (-x) :=
  (measureReal_mono (Set.subset_univ s)).trans (hμ.trans (one_le_exp (neg_nonneg.2 hx)))

/-! ### Upper tails -/

/-- **Multiplicative Chernoff bound, exact form.** If `S` has the upper Poisson moment bound with
parameter `m` and `δ ≥ 0`, then `P(S ≥ (1 + δ) m) ≤ exp (-m klFun (1 + δ))`, that is,
`(e^δ / (1 + δ)^(1 + δ))^m`. -/
theorem HasPoissonUpperMGF.measureReal_ge_le_exp_neg_mul_klFun (h : HasPoissonUpperMGF S m μ)
    (hδ : 0 ≤ δ) : μ.real {ω | (1 + δ) * m ≤ S ω} ≤ exp (-(m * klFun (1 + δ))) := by
  have := h.isFiniteMeasure
  rcases le_or_gt m 0 with hm | hm
  · exact measureReal_le_exp_neg_of_nonpos h.measureReal_univ_le_one _
      (mul_nonpos_of_nonpos_of_nonneg hm (klFun_nonneg (by linarith)))
  have key := measureReal_ge_le_rpow_mul_exp_of_mgf_le (t := (1 + δ) * m) hm.le
    (le_mul_of_one_le_left hm.le (by linarith)) (fun _ ↦ h.integrable_exp_mul) fun _ ↦ h.mgf_le
  rwa [rpow_mul_exp_eq_exp_neg_mul_bennettH hm (by positivity), bennettH_eq_klFun,
    show ((1 + δ) * m - m) / m = δ by field_simp; ring] at key

/-- **Multiplicative Chernoff bound.** If `S` has the upper Poisson moment bound with parameter
`m` and `δ ≥ 0`, then `P(S ≥ (1 + δ) m) ≤ exp (-δ² m / (2 + δ))`. -/
theorem HasPoissonUpperMGF.measureReal_ge_le_exp_neg_sq_mul_div_two_add
    (h : HasPoissonUpperMGF S m μ) (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * m ≤ S ω} ≤ exp (-(δ ^ 2 * m / (2 + δ))) := by
  have := h.isFiniteMeasure
  rcases le_or_gt m 0 with hm | hm
  · exact measureReal_le_exp_neg_of_nonpos h.measureReal_univ_le_one _
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hm)
        (by linarith))
  refine (h.measureReal_ge_le_exp_neg_mul_klFun hδ).trans (exp_le_exp.2 (neg_le_neg ?_))
  -- `δ² / (2 + δ) ≤ δ² / (2 (1 + δ / 3)) ≤ klFun (1 + δ)`.
  have hB := sq_div_le_bennettH (u := δ) (by linarith)
  rw [bennettH_eq_klFun] at hB
  have hcmp : δ ^ 2 / (2 + δ) ≤ δ ^ 2 / (2 * (1 + δ / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)
  rw [mul_div_right_comm, mul_comm m]
  exact mul_le_mul_of_nonneg_right (hcmp.trans hB) hm.le

/-- **Multiplicative Chernoff bound for `δ ≤ 1`.** If `S` has the upper Poisson moment bound with
parameter `m` and `0 ≤ δ ≤ 1`, then `P(S ≥ (1 + δ) m) ≤ exp (-δ² m / 3)`. -/
theorem HasPoissonUpperMGF.measureReal_ge_le_exp_neg_sq_mul_div_three
    (h : HasPoissonUpperMGF S m μ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    μ.real {ω | (1 + δ) * m ≤ S ω} ≤ exp (-(δ ^ 2 * m / 3)) := by
  have := h.isFiniteMeasure
  rcases le_or_gt m 0 with hm | hm
  · exact measureReal_le_exp_neg_of_nonpos h.measureReal_univ_le_one _
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hm)
        zero_le_three)
  refine (h.measureReal_ge_le_exp_neg_sq_mul_div_two_add hδ).trans
    (exp_le_exp.2 (neg_le_neg ?_))
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- If `S` has the upper Poisson moment bound with a parameter `m ≤ 0`, then `S` exceeds no
positive level: `P(S ≥ R) = 0` for `R > 0`. -/
theorem HasPoissonUpperMGF.measureReal_ge_eq_zero (h : HasPoissonUpperMGF S m μ) (hm : m ≤ 0)
    {R : ℝ} (hR : 0 < R) : μ.real {ω | R ≤ S ω} = 0 := by
  have := h.isFiniteMeasure
  have h₀ := h.mono hm
  refine le_antisymm ?_ measureReal_nonneg
  simpa [zero_rpow hR.ne'] using measureReal_ge_le_rpow_mul_exp_of_mgf_le le_rfl hR.le
    (fun _ ↦ h₀.integrable_exp_mul) fun _ ↦ h₀.mgf_le

/-- **The far upper tail.** If `S` has the upper Poisson moment bound with parameter `m` and
`R ≥ 6 m`, then `P(S ≥ R) ≤ 2^(-R)`. -/
theorem HasPoissonUpperMGF.measureReal_ge_le_two_rpow_neg (h : HasPoissonUpperMGF S m μ)
    {R : ℝ} (hR : 6 * m ≤ R) : μ.real {ω | R ≤ S ω} ≤ (2 : ℝ) ^ (-R) := by
  have := h.isFiniteMeasure
  rw [rpow_def_of_pos two_pos, mul_neg]
  rcases le_or_gt R 0 with hR₀ | hR₀
  · exact measureReal_le_exp_neg_of_nonpos h.measureReal_univ_le_one _
      (mul_nonpos_of_nonneg_of_nonpos (log_nonneg one_le_two) hR₀)
  rcases le_or_gt m 0 with hm | hm
  · rw [h.measureReal_ge_eq_zero hm hR₀]
    positivity
  -- Apply the exact bound at `1 + δ = R / m ≥ 6`.
  have hRm : 6 ≤ R / m := (le_div_iff₀ hm).2 hR
  have key := h.measureReal_ge_le_exp_neg_mul_klFun (δ := R / m - 1) (by linarith)
  rw [add_sub_cancel, div_mul_cancel₀ _ hm.ne'] at key
  refine key.trans (exp_le_exp.2 ?_)
  -- `m klFun (R / m) = R log (R / m) + m - R ≥ R (log 6 - 1) ≥ R log 2`, as `e < 3`.
  have hlog : log 2 + 1 ≤ log (R / m) := by
    have h3 : 1 ≤ log 3 := (le_log_iff_exp_le three_pos).2 exp_one_lt_three.le
    have h6 : log 6 = log 2 + log 3 := by
      rw [← log_mul two_ne_zero three_ne_zero]
      norm_num
    linarith [log_le_log (by norm_num) hRm]
  have hkl : m * klFun (R / m) = R * log (R / m) + m - R := by
    rw [klFun_apply]
    field_simp
  rw [hkl]
  nlinarith

/-! ### Lower tails -/

/-- A variable with the lower Poisson moment bound is almost surely nonnegative, in the form
`P(S ≤ c) = 0` for every `c < 0`. -/
theorem HasPoissonLowerMGF.measureReal_le_eq_zero (h : HasPoissonLowerMGF S m μ) {c : ℝ}
    (hc : c < 0) : μ.real {ω | S ω ≤ c} = 0 := by
  have := h.isFiniteMeasure
  have key (t : ℝ) (ht : t ≤ 0) :
      μ.real {ω | S ω ≤ c} ≤ exp (-t * c) * exp (m * (exp t - 1)) :=
    (measure_le_le_exp_mul_mgf c ht (h.integrable_exp_mul ht)).trans
      (mul_le_mul_of_nonneg_left (h.mgf_le ht) (exp_pos _).le)
  -- As `t → -∞`, `e^(-t c) → 0` while `exp (m (e^t - 1)) → e^(-m)`.
  have hlim : Tendsto (fun t ↦ exp (-t * c) * exp (m * (exp t - 1))) atBot
      (𝓝 (0 * exp (m * (0 - 1)))) := by
    refine Tendsto.mul ?_ ((continuous_exp.tendsto _).comp
      ((tendsto_exp_atBot.sub_const 1).const_mul m))
    refine tendsto_exp_atBot.comp ?_
    simpa [neg_mul, mul_neg] using tendsto_id.atBot_mul_const (neg_pos.2 hc)
  rw [zero_mul] at hlim
  exact le_antisymm (ge_of_tendsto hlim (eventually_atBot.2 ⟨0, key⟩)) measureReal_nonneg

/-- **Multiplicative Chernoff bound for the lower tail, exact form.** If `S` has the lower Poisson
moment bound with parameter `m` and `0 ≤ δ ≤ 1`, then
`P(S ≤ (1 - δ) m) ≤ exp (-m klFun (1 - δ))`, that is, `(e^(-δ) / (1 - δ)^(1 - δ))^m`; at `δ = 1`
this is `P(S ≤ 0) ≤ e^(-m)`. -/
theorem HasPoissonLowerMGF.measureReal_le_le_exp_neg_mul_klFun (h : HasPoissonLowerMGF S m μ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    μ.real {ω | S ω ≤ (1 - δ) * m} ≤ exp (-(m * klFun (1 - δ))) := by
  have := h.isFiniteMeasure
  rcases le_or_gt m 0 with hm | hm
  · exact measureReal_le_exp_neg_of_nonpos h.measureReal_univ_le_one _
      (mul_nonpos_of_nonpos_of_nonneg hm (klFun_nonneg (by linarith)))
  have key := measureReal_le_le_rpow_mul_exp_of_mgf_le (t := (1 - δ) * m) (m := m)
    (mul_nonneg (by linarith) hm.le) (mul_le_of_le_one_left hm.le (by linarith))
    (fun _ ↦ h.integrable_exp_mul) fun _ ↦ h.mgf_le
  rwa [rpow_mul_exp_eq_exp_neg_mul_bennettH hm (mul_nonneg (by linarith) hm.le),
    bennettH_eq_klFun, show ((1 - δ) * m - m) / m = -δ by field_simp; ring, ← sub_eq_add_neg]
    at key

/-- **The quadratic lower tail.** If `S` has the lower Poisson moment bound with parameter `m`,
then `P(S ≤ (1 - δ) m) ≤ exp (-δ² m / 2)` for every `δ ≥ 0`. -/
theorem HasPoissonLowerMGF.measureReal_le_le_exp_neg_sq_mul_div_two
    (h : HasPoissonLowerMGF S m μ) (hδ : 0 ≤ δ) :
    μ.real {ω | S ω ≤ (1 - δ) * m} ≤ exp (-(δ ^ 2 * m / 2)) := by
  have := h.isFiniteMeasure
  rcases le_or_gt m 0 with hm | hm
  · exact measureReal_le_exp_neg_of_nonpos h.measureReal_univ_le_one _
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hm)
        zero_le_two)
  rcases le_or_gt δ 1 with hδ₁ | hδ₁
  · refine (h.measureReal_le_le_exp_neg_mul_klFun hδ hδ₁).trans (exp_le_exp.2 (neg_le_neg ?_))
    -- `δ² / 2 ≤ δ² / (2 (1 - δ / 3)) ≤ klFun (1 - δ)`.
    have hB := sq_div_le_bennettH (u := -δ) (by linarith)
    rw [bennettH_eq_klFun, ← sub_eq_add_neg, neg_sq] at hB
    have hcmp : δ ^ 2 / 2 ≤ δ ^ 2 / (2 * (1 + -δ / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg δ) (by linarith) (by linarith)
    rw [mul_div_right_comm, mul_comm m]
    exact mul_le_mul_of_nonneg_right (hcmp.trans hB) hm.le
  -- For `δ > 1` the level `(1 - δ) m` is negative, and `S ≥ 0` almost surely.
  rw [h.measureReal_le_eq_zero (mul_neg_of_neg_of_pos (by linarith) hm)]
  positivity

end TauCeti.Probability
