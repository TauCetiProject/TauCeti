/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Normed.Group.ENorm
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Integrability of the truncated norm

For an almost everywhere strongly measurable `f`, finiteness of the truncated integral
`∫ min (‖f‖, 1) dμ` is the same as integrability of the real function `min (‖f‖, 1)`. This
truncated integral is the integrability condition for integrals against a Poisson random measure.
If moreover the masses of the sets where `‖f‖ > n + 1` are natural numbers, then `f` itself is
integrable: these masses are finite and decrease to `0`, so one of them is `0`, and `f` is almost
everywhere bounded.

## Main results

* `MeasureTheory.AEStronglyMeasurable.integrable_min_norm_one`: `min (‖f‖, 1)` is integrable when
  `∫ min (‖f‖, 1) dμ < ∞`.
* `MeasureTheory.AEStronglyMeasurable.integrable_of_integrable_min_norm_one`: `f` is integrable when
  `min (‖f‖, 1)` is and the masses of the sets where `‖f‖ > n + 1` are natural numbers.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.AEStronglyMeasurable

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [SeminormedAddGroup E] {f : X → E}

/-- If `∫ min (‖f‖, 1) dμ < ∞` for an almost everywhere strongly measurable `f`, then
`min (‖f‖, 1)` is integrable. -/
theorem integrable_min_norm_one (hf : AEStronglyMeasurable f μ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) :
    Integrable (fun x ↦ min ‖f x‖ 1) μ := by
  refine ⟨(continuous_norm.min continuous_const).comp_aestronglyMeasurable hf, ?_⟩
  simpa only [hasFiniteIntegral_iff_eNorm, TauCeti.eNorm_min_norm_one] using hfin

/-- Let `f` be almost everywhere strongly measurable and `min (‖f‖, 1)` integrable. If the masses of
the sets where `‖f‖ > n + 1` are natural numbers, then `f` is integrable. -/
theorem integrable_of_integrable_min_norm_one (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ min ‖f x‖ 1) μ)
    (hnat : ∀ n : ℕ, μ {x | (n : ℝ) + 1 < ‖f x‖} < ∞ → ∃ m : ℕ, μ {x | (n : ℝ) + 1 < ‖f x‖} = m) :
    Integrable f μ := by
  let S (n : ℕ) : Set X := {x | (n : ℝ) + 1 < ‖f x‖}
  -- The set `A` where the truncated norm is `1` has finite mass and contains every `S n`.
  let A : Set X := {x | 1 ≤ min ‖f x‖ 1}
  have hSA (n : ℕ) : S n ⊆ A := fun x (hx : (n : ℝ) + 1 < ‖f x‖) ↦ by
    have h1 : 1 ≤ ‖f x‖ := by linarith [n.cast_nonneg (α := ℝ)]
    exact le_min h1 le_rfl
  have hA : μ A < ∞ := hint.measure_ge_lt_top one_pos
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  -- So the masses of the sets `S n` tend to `0`, and one of them is less than `1`, hence `0`.
  obtain ⟨n, hn⟩ := (((tendsto_measure_dist_ge_atTop (hf.restrict (s := A)) 0).comp
    tendsto_natCast_atTop_atTop).eventually_lt_const one_pos).exists
  replace hn : μ (S n) < 1 := by
    rw [← Measure.restrict_eq_self μ (hSA n)]
    have hsub : S n ⊆ {x | (n : ℝ) ≤ dist (f x) 0} := fun x (hx : (n : ℝ) + 1 < ‖f x‖) ↦ by
      rw [mem_ofPred_eq, dist_zero_right]
      linarith
    exact (measure_mono hsub).trans_lt hn
  obtain ⟨m, hm⟩ := hnat n ((measure_mono (hSA n)).trans_lt hA)
  have hSn : μ (S n) = 0 := by
    rw [hm, Nat.cast_lt_one] at hn
    rw [hm, hn, Nat.cast_zero]
  -- So `‖f‖ ≤ n + 1` almost everywhere, and then `‖f‖ ≤ (n + 1) min (‖f‖, 1)`.
  refine (hint.const_mul ((n : ℝ) + 1)).mono_eNorm hf ?_
  have hbdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ (n : ℝ) + 1 := by simpa only [ae_iff, not_le] using hSn
  filter_upwards [hbdd] with x hx
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.le_norm_self _))
  rcases le_total ‖f x‖ 1 with h1 | h1
  · rw [min_eq_left h1]
    nlinarith [norm_nonneg (f x), n.cast_nonneg (α := ℝ)]
  · rwa [min_eq_right h1, mul_one]

end MeasureTheory.AEStronglyMeasurable
