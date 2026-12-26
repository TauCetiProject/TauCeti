/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.Bennett
import TauCeti.Probability.Moments.Basic

/-!
# Chernoff bounds under a Poisson-type moment generating function

Let `X` be a real random variable whose moment generating function is dominated by that of a
Poisson law of mean `m`, `E e^(s X) ≤ exp (m (e^s - 1))`. Then, with `t` real,

* `P(X ≥ t) ≤ (m / t)^t e^(t - m)` for `0 ≤ m ≤ t`, if the domination holds for `s ≥ 0`;
* `P(X ≤ t) ≤ (m / t)^t e^(t - m)` for `0 ≤ t ≤ m`, if it holds for `s ≤ 0`.

Here `(m / t)^t` is the real power, so that the right-hand side is `1` at `m = t = 0` and `e^(-m)`
at `t = 0`. A sum of independent indicators of total mean `μ`, in particular a binomial law,
satisfies the domination for every `m ≥ μ` on `s ≥ 0` and for every `m ≤ μ` on `s ≤ 0`, by
`1 + x ≤ e^x`. The bounds then control the tails of such sums on either side of their mean
through any upper or lower estimate of the mean.

The proof is Chernoff's: Markov's inequality for `e^(s X)` (Mathlib's
`ProbabilityTheory.measure_ge_le_exp_mul_mgf` and `ProbabilityTheory.measure_le_le_exp_mul_mgf`),
evaluated at `s = log (t / m)`, and a limit `s → ±∞` in the degenerate cases `m = 0` and `t = 0`.

For comparison with a centred Poisson variable, we assume integrability of `exp (s X)`
and the corresponding MGF bound for every `s ≥ 0`. Integrability at zero already forces
the measure to be finite. For a positive Poisson mean, shifting by that mean gives the
upper tail in terms of Bennett's rate function.

## Main results

* `TauCeti.Probability.rpow_mul_exp_le_exp_neg_mul_mul_exp`: the optimized bound
  `(m / t)^t e^(t - m)` is at most the Chernoff bound `e^(-s t) exp (m (e^s - 1))` at any `s`;
* `TauCeti.Probability.measureReal_ge_le_rpow_mul_exp_of_mgf_le`: the upper tail bound;
* `TauCeti.Probability.measureReal_le_le_rpow_mul_exp_of_mgf_le`: the lower tail bound.
* `TauCeti.Probability.measureReal_ge_le_exp_neg_mul_bennettH_of_mgf_le`: the upper tail
  under a centred Poisson MGF bound.

## References

* M. Mitzenmacher, A. W. Richa, R. Sitaraman, *The power of two random choices: a survey of
  techniques and results*, in Handbook of Randomized Computing, Kluwer, 2001, Lemma 3.
* M. Mitzenmacher, E. Upfal, *Probability and Computing*, Cambridge University Press, 2005,
  Theorems 4.4 and 4.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
  {m t : ℝ}

/-- The Chernoff bound `e^(-s t) exp (m (e^s - 1))` at the optimal parameter `s = log (t / m)`. -/
private lemma exp_neg_log_div_mul_mul_exp_eq (hm : 0 < m) (ht : 0 < t) :
    exp (-log (t / m) * t) * exp (m * (exp (log (t / m)) - 1)) = (m / t) ^ t * exp (t - m) := by
  rw [exp_log (div_pos ht hm), rpow_def_of_pos (div_pos hm ht), ← exp_add, ← exp_add,
    log_div ht.ne' hm.ne', log_div hm.ne' ht.ne']
  congr 1
  field_simp
  ring

/-- **Optimality of the Chernoff parameter.** The optimized Chernoff bound `(m / t)^t e^(t - m)`
is at most the bound `e^(-s t) exp (m (e^s - 1))` at any real parameter `s`. -/
theorem rpow_mul_exp_le_exp_neg_mul_mul_exp (hm : 0 ≤ m) (ht : 0 ≤ t) (s : ℝ) :
    (m / t) ^ t * exp (t - m) ≤ exp (-s * t) * exp (m * (exp s - 1)) := by
  rcases hm.eq_or_lt with rfl | hm
  · rcases ht.eq_or_lt with rfl | ht
    · simp
    · rw [zero_div, zero_rpow ht.ne', zero_mul]
      positivity
  rw [rpow_mul_exp_eq_exp_neg_mul_bennettH hm ht, ← exp_add, exp_le_exp]
  have hu : -1 ≤ (t - m) / m := by
    rw [le_div_iff₀ hm]
    linarith
  have h := mul_le_mul_of_nonneg_left (mul_sub_le_bennettH hu s) hm.le
  rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hm.ne'] at h
  linarith

/-- **Chernoff bound, upper tail.** If the moment generating function of `X` is at most
`exp (m (e^s - 1))` for every `s ≥ 0`, with `0 ≤ m ≤ t`, then
`P(X ≥ t) ≤ (m / t)^t e^(t - m)`. -/
theorem measureReal_ge_le_rpow_mul_exp_of_mgf_le (hm : 0 ≤ m) (hmt : m ≤ t)
    (h_int : ∀ s, 0 ≤ s → Integrable (fun ω ↦ exp (s * X ω)) μ)
    (h_mgf : ∀ s, 0 ≤ s → mgf X μ s ≤ exp (m * (exp s - 1))) :
    μ.real {ω | t ≤ X ω} ≤ (m / t) ^ t * exp (t - m) := by
  have key (s : ℝ) (hs : 0 ≤ s) :
      μ.real {ω | t ≤ X ω} ≤ exp (-s * t) * exp (m * (exp s - 1)) :=
    (measure_ge_le_exp_mul_mgf t hs (h_int s hs)).trans
      (mul_le_mul_of_nonneg_left (h_mgf s hs) (exp_pos _).le)
  rcases hm.eq_or_lt with rfl | hm
  · rcases hmt.eq_or_lt with rfl | ht
    · simpa using key 0 le_rfl
    -- For `m = 0 < t` the bound `e^(-s t)` tends to `0` as `s → ∞`.
    rw [zero_div, zero_rpow ht.ne', zero_mul]
    have hlim : Tendsto (fun s ↦ exp (-s * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const ht)
    exact ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun s hs ↦ by simpa using key s hs⟩)
  · have ht := hm.trans_le hmt
    rw [← exp_neg_log_div_mul_mul_exp_eq hm ht]
    exact key _ (log_nonneg ((one_le_div hm).2 hmt))

/-- **Chernoff bound, lower tail.** If the moment generating function of `X` is at most
`exp (m (e^s - 1))` for every `s ≤ 0`, with `0 ≤ t ≤ m`, then
`P(X ≤ t) ≤ (m / t)^t e^(t - m)`; for `t = 0` the bound is `e^(-m)`. -/
theorem measureReal_le_le_rpow_mul_exp_of_mgf_le (ht : 0 ≤ t) (htm : t ≤ m)
    (h_int : ∀ s, s ≤ 0 → Integrable (fun ω ↦ exp (s * X ω)) μ)
    (h_mgf : ∀ s, s ≤ 0 → mgf X μ s ≤ exp (m * (exp s - 1))) :
    μ.real {ω | X ω ≤ t} ≤ (m / t) ^ t * exp (t - m) := by
  have key (s : ℝ) (hs : s ≤ 0) :
      μ.real {ω | X ω ≤ t} ≤ exp (-s * t) * exp (m * (exp s - 1)) :=
    (measure_le_le_exp_mul_mgf t hs (h_int s hs)).trans
      (mul_le_mul_of_nonneg_left (h_mgf s hs) (exp_pos _).le)
  rcases ht.eq_or_lt with rfl | ht
  · -- For `t = 0` the bound `exp (m (e^s - 1))` tends to `e^(-m)` as `s → -∞`.
    rw [rpow_zero, one_mul, zero_sub]
    have hlim : Tendsto (fun s ↦ exp (m * (exp s - 1))) atBot (𝓝 (exp (-m))) := by
      have h := (continuous_exp.tendsto _).comp ((tendsto_exp_atBot.sub_const 1).const_mul m)
      rwa [zero_sub, mul_neg_one] at h
    exact ge_of_tendsto hlim (eventually_atBot.2 ⟨0, fun s hs ↦ by simpa using key s hs⟩)
  · have hm := ht.trans_le htm
    rw [← exp_neg_log_div_mul_mul_exp_eq hm ht]
    exact key _ (log_nonpos (div_pos ht hm).le ((div_le_one hm).2 htm))

omit [IsFiniteMeasure μ] in
/-- **Chernoff bound under a centred Poisson MGF bound.** Suppose that for every `s ≥ 0`,
`exp (s X)` is integrable and `E exp (s X) ≤ exp (m (exp s - s - 1))`. Then the upper tail
at `t ≥ 0` is at most `exp (-m h(t / m))` for Bennett's function `h`. When `m = 0` the bound
is one. -/
theorem measureReal_ge_le_exp_neg_mul_bennettH_of_mgf_le (ht : 0 ≤ t)
    (h_int : ∀ s, 0 ≤ s → Integrable (fun ω ↦ exp (s * X ω)) μ)
    (h_mgf : ∀ s, 0 ≤ s → mgf X μ s ≤ exp (m * (exp s - s - 1))) :
    μ.real {ω | t ≤ X ω} ≤ exp (-(m * bennettH (t / m))) := by
  have : IsFiniteMeasure μ := by
    rw [← zero_mem_integrableExpSet_iff (X := X), integrableExpSet, Set.mem_ofPred_eq]
    exact h_int 0 le_rfl
  rcases le_or_gt m 0 with hm | hm
  · -- Domination by the zero-mean Poisson MGF gives a null tail for positive t.
    have h := measureReal_ge_le_rpow_mul_exp_of_mgf_le le_rfl ht h_int fun s hs ↦
      (h_mgf s hs).trans (exp_le_exp.2 (by
        rw [zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hm (by linarith [add_one_le_exp s])))
    rcases ht.eq_or_lt with rfl | ht
    · simpa only [zero_div, rpow_zero, sub_zero, one_mul, bennettH_zero, mul_zero, neg_zero]
        using h
    · rw [zero_div, zero_rpow ht.ne', zero_mul] at h
      exact h.trans (exp_pos _).le
  have h := measureReal_ge_le_rpow_mul_exp_of_mgf_le (X := fun ω ↦ X ω + m) (μ := μ)
    hm.le (le_add_of_nonneg_left ht)
    (fun s hs ↦ by
      simpa only [sub_neg_eq_add] using
        (integrable_exp_mul_sub_const_iff (c := -m)).2 (h_int s hs))
    (fun s hs ↦ by
      rw [mgf_add_const]
      refine (mul_le_mul_of_nonneg_right (h_mgf s hs) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring)
  rw [rpow_mul_exp_eq_exp_neg_mul_bennettH hm (add_nonneg ht hm.le), add_sub_cancel_right] at h
  simpa only [add_le_add_iff_right] using h

end TauCeti.Probability
