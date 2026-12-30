/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Normed.Group.ENorm

/-!
# Integrability of the truncated norm

For an almost everywhere strongly measurable `f`, finiteness of the truncated integral
`∫ min (‖f‖, 1) dμ` is the same as integrability of the real function `min (‖f‖, 1)`. This
truncated integral is the integrability condition for integrals against a Poisson random measure.
There the measure is integer-valued, so that `f` itself is integrable: only finitely many points of
the measure lie where `‖f‖ > 1`.

## Main results

* `MeasureTheory.AEStronglyMeasurable.integrable_min_norm_one`: `min (‖f‖, 1)` is integrable when
  `∫ min (‖f‖, 1) dμ < ∞`.
* `MeasureTheory.AEStronglyMeasurable.integrable_of_integrable_min_norm_one`: `f` is integrable when
  `min (‖f‖, 1)` is and the masses of the sets where `‖f‖ > n + 1` are natural numbers.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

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
  have hS (n : ℕ) : NullMeasurableSet (S n) μ := nullMeasurableSet_lt aestronglyMeasurable_const
    (continuous_norm.comp_aestronglyMeasurable hf)
  have hanti : Antitone S := fun m n hmn x (hx : (n : ℝ) + 1 < ‖f x‖) ↦
    (add_le_add_left (Nat.cast_le.2 hmn) 1).trans_lt hx
  have hSfin (n : ℕ) : μ (S n) < ∞ := by
    have hsub : S n ⊆ {x | 1 ≤ min ‖f x‖ 1} := fun x (hx : (n : ℝ) + 1 < ‖f x‖) ↦ by
      have h1 : 1 ≤ ‖f x‖ := by linarith [n.cast_nonneg (α := ℝ)]
      exact le_min h1 le_rfl
    exact (measure_mono hsub).trans_lt (hint.measure_ge_lt_top one_pos)
  -- The masses of the sets `S n` decrease to `0`, so one of them is less than `1`, hence `0`.
  have hlim : Tendsto (μ ∘ S) atTop (𝓝 0) := by
    have hempty : ⋂ n, S n = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖f x‖
      have hxn : (n : ℝ) + 1 < ‖f x‖ := mem_iInter.1 hx n
      linarith
    simpa only [hempty, measure_empty] using
      tendsto_measure_iInter_atTop hS hanti ⟨0, (hSfin 0).ne⟩
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const one_pos).exists
  obtain ⟨m, hm⟩ := hnat n (hSfin n)
  have hSn : μ (S n) = 0 := by
    rw [Function.comp_apply, hm, Nat.cast_lt_one] at hn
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
