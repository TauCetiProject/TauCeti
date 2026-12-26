/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticApproximation.Asynchronous
import Mathlib.Analysis.PSeries

/-!
# Checks for asynchronous stochastic approximation

Both checks have a single coordinate, no noise and the steps `1 / (t + 1)`.

* **The growth factor `1` does not give boundedness.** The map `F y = y + 1` satisfies
  `weightedMaxNorm 1 (F y) ≤ 1 * weightedMaxNorm 1 y + 1`. Without delays the iterates from `0` are
  the harmonic numbers, which are unbounded. So `β < 1` cannot be replaced by `β ≤ 1` in
  `TauCeti.ae_bddAbove_asyncSA`.
* **Delays must tend to infinity.** The map `F y = y / 2` contracts towards `0` with the factor
  `1 / 2`. If every update sees the initial value `1`, then the iterates are `1 / 2` from the time
  `1` on and do not converge to `0`.
-/

public section

open Filter Finset MeasureTheory Topology

namespace TauCeti.Examples.AsyncSA

/-- The steps `1 / (t + 1)` have a divergent sum. -/
theorem not_summable_step : ¬Summable fun t : ℕ ↦ (1 / (t + 1) : ℝ) := by
  exact_mod_cast (summable_nat_add_iff 1).not.2 Real.not_summable_one_div_natCast

/-- The squared steps `1 / (t + 1)` are summable. -/
theorem summable_step_sq : Summable fun t : ℕ ↦ (1 / (t + 1) : ℝ) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa only [one_div, inv_pow, Nat.cast_add, Nat.cast_one] using h

/-- The steps `1 / (t + 1)` lie in `[0, 1]`. -/
theorem step_mem (t : ℕ) : (1 / (t + 1) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]) (by positivity)⟩

/-- **The growth factor `1` does not give boundedness.** For the map `F y = y + 1`, which satisfies
the growth bound with the factor `1` and the constant `1`, there is an asynchronous stochastic
approximation without noise and delays whose iterates are unbounded on every path. -/
example : ∃ x α w : ℕ → Unit → Unit → ℝ,
    (∀ y : Unit → ℝ, weightedMaxNorm 1 (y + 1) ≤ 1 * weightedMaxNorm 1 y + 1) ∧
      IsAsyncSA (Measure.dirac ()) (Filtration.const ℕ ⊤ le_rfl) (fun y ↦ y + 1) x α w
        (fun t _ _ _ ↦ t) 0 0 ∧
      ∀ ω, ¬BddAbove (Set.range fun t ↦ ‖x t ω‖) := by
  refine ⟨fun t _ _ ↦ ∑ s ∈ range t, (1 / (s + 1) : ℝ), fun t _ _ ↦ 1 / (t + 1), fun _ _ _ ↦ 0,
    fun y ↦ ?_, ?_, fun ω h ↦ ?_⟩
  · simpa using weightedMaxNorm_add_le 1 y 1
  · exact
      { adapted_x := fun _ ↦ measurable_const
        adapted_step := fun _ ↦ measurable_const
        step_mem := fun t _ _ ↦ step_mem t
        step_not_summable := fun _ ↦ .of_forall fun _ ↦ not_summable_step
        step_sq_summable := fun _ ↦ .of_forall fun _ ↦ summable_step_sq
        delay_le := fun _ _ _ _ ↦ le_rfl
        delay_tendsto := fun _ _ ↦ .of_forall fun _ ↦ tendsto_id
        measurable_noise := fun _ ↦ measurable_const
        memLp_noise := fun _ _ ↦ memLp_const 0
        condExp_noise := fun _ _ ↦ by exact .of_eq condExp_zero
        condExp_noise_sq := fun _ _ ↦ by
          simp only [zero_pow two_ne_zero, zero_mul, add_zero]
          exact (Filter.EventuallyEq.of_eq condExp_zero).le
        update := fun t _ _ ↦ by simp [sum_range_succ] }
  · obtain ⟨K, hK⟩ := h
    obtain ⟨t, ht⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop K).exists
    refine ht.not_ge (le_trans ?_ (hK ⟨t, rfl⟩))
    exact (le_abs_self _).trans
      (norm_le_pi_norm (fun _ : Unit ↦ ∑ s ∈ range t, (1 / (s + 1) : ℝ)) ())

/-- **Delays must tend to infinity.** For the map `F y = y / 2`, the iteration
`x (t + 1) = x t + 1 / (t + 1) * (F (x 0) - x t)` from `x 0 = 1`, in which every update sees the
initial value, is `1 / 2` from the time `1` on, so it converges to `1 / 2` and not to the fixed
point `0` of `F`. -/
example {x : ℕ → ℝ} (h0 : x 0 = 1) (hx : ∀ t, x (t + 1) = x t + 1 / (t + 1) * (x 0 / 2 - x t)) :
    Tendsto x atTop (𝓝 (1 / 2)) := by
  have h (t : ℕ) : x (t + 1) = 1 / 2 := by
    induction t with
    | zero => rw [hx, h0]; norm_num
    | succ t ih => rw [hx, ih, h0]; ring
  exact (tendsto_add_atTop_iff_nat 1).1 (by simpa only [h] using tendsto_const_nhds)

end TauCeti.Examples.AsyncSA
