/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Probability.Moments.Basic

/-!
# Exponential integrals of a random field and of its mean

Let `y` be a random field on a countable set `S`, let `μ` be a measure on `S`, and let `m` be a
function on `S` with `E |y s - m s| ≤ K` for all `s`. If `∫ exp (y s) dμ(s)` is finite with positive
probability, then `∫ exp (m s) dμ(s)` is finite. For example, `m s` can be the mean of `y s`, if the
variances of the field are bounded.

The converse is false. On `S = ℕ` with `μ {s} = 2 ^ (-s)`, let the `y s` be independent, equal to
`s` with probability `1 / (s + 1)` and to `0` otherwise. Then `E |y s - 0| ≤ 1`, but almost surely
`y s = s` for infinitely many `s`, so that `∑ s, 2 ^ (-s) exp (y s) = ∞`.

## Main results

* `ProbabilityTheory.integrable_exp_of_integral_abs_sub_le`: the statement above.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

variable {S Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

/-- Let `y` be a random field on a countable set `S`, and let `E |y s - m s| ≤ K` for all `s`. If
`∫ exp (y s) dμ(s)` is finite with positive probability, then `∫ exp (m s) dμ(s)` is finite. -/
theorem integrable_exp_of_integral_abs_sub_le [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {μ : Measure S} {y : S → Ω → ℝ} (hy : ∀ s, Integrable (y s) P)
    {m : S → ℝ} {K : ℝ} (hK : ∀ s, ∫ ω, |y s ω - m s| ∂P ≤ K)
    (h : P {ω | Integrable (fun s ↦ exp (y s ω)) μ} ≠ 0) :
    Integrable (fun s ↦ exp (m s)) μ := by
  let Z (ω : Ω) : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (exp (y s ω)) ∂μ
  have hm (s : S) : AEMeasurable (fun ω ↦ ENNReal.ofReal (exp (y s ω))) P :=
    (hy s).aestronglyMeasurable.aemeasurable.exp.ennreal_ofReal
  -- an event of positive probability on which the integral is bounded
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P {ω | Z ω ≤ n} ≠ 0 := by
    by_contra! h0
    refine h (measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null h0))
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (Integrable.lintegral_lt_top hω).ne
    exact mem_iUnion.2 ⟨n, hn.le⟩
  set A := {ω | Z ω ≤ n}
  set c := K / P.real A
  have hA : 0 < P.real A := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hmean (s : S) : m s - c ≤ ⨍ ω in A, y s ω ∂P := by
    have h1 : ∫ ω in A, (m s - y s ω) ∂P ≤ K := by
      have hi : Integrable (fun ω ↦ |y s ω - m s|) P := ((hy s).sub (integrable_const _)).abs
      refine (integral_mono ((integrable_const _).sub (hy s).restrict) hi.restrict fun ω ↦ ?_).trans
        ((setIntegral_le_integral hi (.of_forall fun _ ↦ abs_nonneg _)).trans (hK s))
      exact (le_abs_self _).trans_eq (abs_sub_comm _ _)
    rw [integral_sub (integrable_const _) (hy s).restrict, setIntegral_const, smul_eq_mul] at h1
    have hc : c * P.real A = K := div_mul_cancel₀ _ hA.ne'
    rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hA]
    linear_combination h1 - hc
  have hle : ∫⁻ s, ENNReal.ofReal (exp (m s - c)) * P A ∂μ ≤ n * P A :=
    calc _ ≤ ∑' s, ∫⁻ ω in A, ENNReal.ofReal (exp (y s ω)) * μ {s} ∂P := by
          rw [lintegral_countable']
          refine tsum_le_tsum fun s ↦ ?_
          rw [lintegral_mul_const'' _ (hm s).restrict]
          gcongr
          refine le_trans ?_ (hy s).restrict.ofReal_exp_average_mul_le_lintegral
          rw [Measure.restrict_apply_univ]
          gcongr
          exact hmean s
      _ = ∫⁻ ω in A, Z ω ∂P := by
          simp only [Z, lintegral_countable']
          exact (lintegral_tsum fun s ↦ ((hm s).mul_const _).restrict).symm
      _ ≤ n * P A := by
          refine (setLIntegral_mono_ae aemeasurable_const (.of_forall fun ω hω ↦ hω)).trans_eq ?_
          rw [setLIntegral_const]
  have hfin : ∫⁻ s, ENNReal.ofReal (exp (m s - c)) ∂μ < ∞ := by
    rw [lintegral_mul_const' _ _ (measure_ne_top _ _)] at hle
    exact ((ENNReal.mul_le_mul_iff_left hn (measure_ne_top _ _)).1 hle).trans_lt
      (ENNReal.natCast_lt_top n)
  have hi : Integrable (fun s ↦ exp (m s - c)) μ :=
    ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun s ↦ (exp_pos _).le)).2 hfin⟩
  simpa [← exp_add] using hi.mul_const (exp c)

end ProbabilityTheory
