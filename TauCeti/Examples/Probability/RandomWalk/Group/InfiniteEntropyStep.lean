/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.Analysis.PSeries.LogPower
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A step law on `ℤ` with infinite entropy and infinite first moment

A probability measure `μ` on a finitely generated group whose word length is `μ`-integrable has
finite Shannon entropy `H(μ)`: the ball of radius `n` has at most exponentially many elements in
`n`, so a finite first moment bounds the entropy. This file shows that the
first-moment hypothesis cannot simply be dropped. The step law `invMulLogSqStep` on `ℤ` gives the
integer `n` mass proportional to `(|n| log² |n|)⁻¹` for `|n| ≥ 2` and no mass to `-1`, `0`, `1`.
Since `∑ 1 / (n log² n)` converges while `∑ 1 / (n log n)` and `∑ 1 / log² n` diverge:

* `TauCeti.Examples.RandomWalk.lintegral_natAbs_invMulLogSqStep`: the first moment
  `∑ |n| μ{n}` is infinite, and `not_integrable_abs_invMulLogSqStep` is its form as a failure of
  integrability;
* `TauCeti.Examples.RandomWalk.countablePartitionEntropy_invMulLogSqStep`: the entropy
  `H(μ) = ∑ -μ{n} log μ{n}` is infinite;
* `TauCeti.Examples.RandomWalk.avezEntropy_map_ofAdd_invMulLogSqStep`: hence the Avez entropy of
  the random walk on `ℤ` (written multiplicatively) with this step law is infinite too.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.9(i) and its proof, p. 475.
-/

public section

open MeasureTheory Real Filter TauCeti
open scoped ENNReal

namespace TauCeti.Examples.RandomWalk

/-- The weight `(|n| log² |n|)⁻¹` of an integer; it vanishes at `n = -1, 0, 1`. -/
private noncomputable def weight (n : ℤ) : ℝ := ((n.natAbs : ℝ) * log n.natAbs ^ 2)⁻¹

private theorem weight_nonneg (n : ℤ) : 0 ≤ weight n := by
  unfold weight
  positivity

private theorem summable_weight : Summable weight := by
  have h := (summable_inv_natCast_mul_log_pow_iff 2).2 one_lt_two
  exact .of_nat_of_neg (by simpa [weight] using h) (by simpa [weight] using h)

/-- The normalising constant `∑ₙ (|n| log² |n|)⁻¹`. -/
private noncomputable def normalizer : ℝ := ∑' n, weight n

/-- The normalising constant is at least the contribution `(log² 2)⁻¹` of `n = ±2`. -/
private theorem inv_log_two_sq_le_normalizer : (log 2 ^ 2)⁻¹ ≤ normalizer := by
  have h := summable_weight.sum_le_tsum {2, -2} fun n _ ↦ weight_nonneg n
  have hw : weight 2 + weight (-2) = (log 2 ^ 2)⁻¹ := by
    simp only [weight, Int.natAbs_neg]
    norm_num
    ring
  rw [Finset.sum_pair (by decide)] at h
  exact hw ▸ h

private theorem normalizer_pos : 0 < normalizer :=
  (inv_pos.2 (pow_pos (log_pos one_lt_two) 2)).trans_le inv_log_two_sq_le_normalizer

private theorem tsum_ofReal_weight : ∑' n, ENNReal.ofReal (weight n) = ENNReal.ofReal normalizer :=
  (ENNReal.ofReal_tsum_of_nonneg weight_nonneg summable_weight).symm

/-- The **step law** on `ℤ` giving `n` mass proportional to `(|n| log² |n|)⁻¹`. The weights vanish
at `n = -1, 0, 1` and their sum converges, so normalising them gives a probability measure; see
`TauCeti.Examples.RandomWalk.exists_measureReal_singleton_invMulLogSqStep`. -/
noncomputable def invMulLogSqStep : Measure ℤ :=
  (PMF.normalize (fun n ↦ ENNReal.ofReal (weight n))
    (by rw [tsum_ofReal_weight]; exact ENNReal.ofReal_pos.2 normalizer_pos |>.ne')
    (by rw [tsum_ofReal_weight]; exact ENNReal.ofReal_ne_top)).toMeasure

instance : IsProbabilityMeasure invMulLogSqStep := by
  unfold invMulLogSqStep
  infer_instance

private theorem invMulLogSqStep_real_singleton (n : ℤ) :
    invMulLogSqStep.real {n} = weight n / normalizer := by
  rw [measureReal_def, invMulLogSqStep,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n), PMF.normalize_apply,
    tsum_ofReal_weight, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (weight_nonneg n), ENNReal.toReal_ofReal normalizer_pos.le,
    div_eq_mul_inv]

/-- `invMulLogSqStep` gives each integer `n` mass `c (|n| log² |n|)⁻¹` for a constant `c > 0`. -/
theorem exists_measureReal_singleton_invMulLogSqStep :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℤ,
      invMulLogSqStep.real {n} = c * ((n.natAbs : ℝ) * log n.natAbs ^ 2)⁻¹ :=
  ⟨normalizer⁻¹, inv_pos.2 normalizer_pos, fun n ↦ by
    rw [invMulLogSqStep_real_singleton, div_eq_inv_mul, weight]⟩

private theorem invMulLogSqStep_singleton (n : ℤ) :
    invMulLogSqStep {n} = ENNReal.ofReal (weight n / normalizer) := by
  rw [← invMulLogSqStep_real_singleton, ofReal_measureReal]

/-- **Infinite first moment.** `∑ₙ |n| μ{n} = ∞` for `μ = invMulLogSqStep`. -/
theorem lintegral_natAbs_invMulLogSqStep :
    ∫⁻ n, (n.natAbs : ℝ≥0∞) ∂invMulLogSqStep = ∞ := by
  -- For `|n| ≥ 2` the terms are `|n| μ{n} = 1 / (c log² |n|) ≥ 1 / (4 c |n|)`, where
  -- `c = normalizer` is the normalising constant.
  rw [lintegral_countable']
  refine eq_top_mono (tsum_comp_le_tsum_of_injective (f := fun k : ℕ ↦ ((k + 2 : ℕ) : ℤ))
    (fun a b h ↦ by simpa using h) _) ?_
  -- Compare with the divergent series `∑ (4 c (k + 2))⁻¹`, `c = normalizer`.
  have hc := normalizer_pos
  refine eq_top_mono (tsum_le_tsum (f := fun k : ℕ ↦
    ENNReal.ofReal ((4 * normalizer)⁻¹ * ((k : ℝ) + 2)⁻¹)) fun k ↦ ?_) ?_
  · have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [k.cast_nonneg (α := ℝ)]
    have hlog := log_pos hk
    -- `log² x ≤ 4 x` for `x ≥ 1`, from `log x = 2 log √x ≤ 2 √x`.
    have hsq : log ((k : ℝ) + 2) ^ 2 ≤ 4 * ((k : ℝ) + 2) := by
      have h0 : (0 : ℝ) ≤ k + 2 := by positivity
      have h := log_le_sub_one_of_pos (Real.sqrt_pos.2 (zero_lt_one.trans hk))
      rw [log_sqrt h0] at h
      calc log ((k : ℝ) + 2) ^ 2 ≤ (2 * √((k : ℝ) + 2)) ^ 2 :=
            pow_le_pow_left₀ hlog.le (by linarith) 2
        _ = 4 * ((k : ℝ) + 2) := by rw [mul_pow, Real.sq_sqrt h0]; norm_num
    simp only [Int.natAbs_natCast, invMulLogSqStep_singleton, weight]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    calc (4 * normalizer)⁻¹ * ((k : ℝ) + 2)⁻¹ = normalizer⁻¹ * (4 * ((k : ℝ) + 2))⁻¹ := by
          rw [mul_inv, mul_inv]; ring
      _ ≤ normalizer⁻¹ * (log ((k : ℝ) + 2) ^ 2)⁻¹ := by gcongr
      _ = ((k : ℝ) + 2) * ((((k : ℝ) + 2) * log ((k : ℝ) + 2) ^ 2)⁻¹ / normalizer) := by
          field_simp
  · refine not_not.1 ((ENNReal.tsum_ofReal_ne_top_iff fun k ↦ by positivity).not.2 ?_)
    rw [summable_mul_left_iff (inv_ne_zero (mul_pos four_pos hc).ne')]
    exact_mod_cast (summable_nat_add_iff 2).not.2 Real.not_summable_natCast_inv

/-- **Infinite first moment**, as a failure of integrability: `n ↦ |n|` is not integrable for
`invMulLogSqStep`. -/
theorem not_integrable_abs_invMulLogSqStep :
    ¬ Integrable (fun n : ℤ ↦ |(n : ℝ)|) invMulLogSqStep := by
  intro h
  have h' := h.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ abs_nonneg _)] at h'
  refine h'.ne ?_
  rw [← lintegral_natAbs_invMulLogSqStep]
  refine lintegral_congr fun n ↦ ?_
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]

/-- `negMulLog (μ{k}) ≥ (c k log k)⁻¹` for the natural numbers `k`, where `c = normalizer` is the
normalising constant (so `μ{k} = (c k log² k)⁻¹`); the proof uses `μ{k} ≤ 1 / k`. -/
private theorem inv_mul_inv_mul_log_le_negMulLog (k : ℕ) :
    normalizer⁻¹ * ((k : ℝ) * log k)⁻¹ ≤ negMulLog (invMulLogSqStep.real {(k : ℤ)}) := by
  rcases lt_or_ge k 2 with hk | hk
  · -- For `k = 0, 1` the left side vanishes.
    have : log k = 0 := by interval_cases k <;> simp
    simp only [this, mul_zero, inv_zero]
    exact negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hlog := log_pos hk1
  have hc := normalizer_pos
  have hp : invMulLogSqStep.real {(k : ℤ)} = normalizer⁻¹ * ((k : ℝ) * log k ^ 2)⁻¹ := by
    rw [invMulLogSqStep_real_singleton, div_eq_inv_mul, weight, Int.natAbs_natCast]
  -- `μ{k} ≤ 1 / k`, because `c ≥ (log² 2)⁻¹ ≥ (log² k)⁻¹`.
  have hpk : invMulLogSqStep.real {(k : ℤ)} ≤ (k : ℝ)⁻¹ := by
    rw [hp, mul_inv, ← mul_assoc, mul_comm _ (k : ℝ)⁻¹, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← mul_inv, inv_le_one₀ (by positivity)]
    calc 1 = (log 2 ^ 2)⁻¹ * log 2 ^ 2 := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ normalizer * log k ^ 2 := by
        gcongr
        · exact inv_log_two_sq_le_normalizer
        · exact_mod_cast hk
  have hp0 : 0 < invMulLogSqStep.real {(k : ℤ)} := by rw [hp]; positivity
  -- So `-log μ{k} ≥ log k` and `negMulLog μ{k} ≥ μ{k} log k = (c k log k)⁻¹`.
  have hlogp : log k ≤ -log (invMulLogSqStep.real {(k : ℤ)}) := by
    rw [← log_inv]
    exact log_le_log (by positivity) ((le_inv_comm₀ hp0 (by positivity)).1 hpk)
  calc normalizer⁻¹ * ((k : ℝ) * log k)⁻¹
      = invMulLogSqStep.real {(k : ℤ)} * log k := by
        rw [hp]
        field_simp
    _ ≤ invMulLogSqStep.real {(k : ℤ)} * -log (invMulLogSqStep.real {(k : ℤ)}) :=
        mul_le_mul_of_nonneg_left hlogp hp0.le
    _ = negMulLog (invMulLogSqStep.real {(k : ℤ)}) := by rw [negMulLog, neg_mul, mul_neg]

/-- **Infinite entropy.** The step law `invMulLogSqStep` has infinite Shannon entropy
`H(μ) = ∑ₙ -μ{n} log μ{n} = ∞`. -/
theorem countablePartitionEntropy_invMulLogSqStep :
    countablePartitionEntropy invMulLogSqStep id = ∞ := by
  -- For `n ≥ 2` the terms are at least `1 / (c n log n)`, where `c = normalizer` is the
  -- normalising constant, and `∑ 1 / (n log n)` diverges.
  rw [countablePartitionEntropy_def]
  simp only [Set.preimage_id]
  refine eq_top_mono
    (tsum_comp_le_tsum_of_injective (f := fun k : ℕ ↦ (k : ℤ)) Nat.cast_injective _) ?_
  refine eq_top_mono (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
    (inv_mul_inv_mul_log_le_negMulLog k)) ?_
  have hc := normalizer_pos
  refine not_not.1 ((ENNReal.tsum_ofReal_ne_top_iff fun k ↦ by positivity).not.2 ?_)
  rw [summable_mul_left_iff (inv_ne_zero hc.ne')]
  simpa using (summable_inv_natCast_mul_log_pow_iff 1).not.2 (lt_irrefl 1)

/-- **Infinite Avez entropy.** The random walk on `ℤ`, written multiplicatively, whose step law is
`invMulLogSqStep` has infinite Avez entropy: its step law has infinite entropy. -/
theorem avezEntropy_map_ofAdd_invMulLogSqStep :
    (invMulLogSqStep.map Multiplicative.ofAdd).avezEntropy = ∞ := by
  rw [Measure.avezEntropy_eq_top_iff, ← countablePartitionEntropy_invMulLogSqStep,
    ← countablePartitionEntropy_comp_of_measurePreserving
      (measurable_ofAdd.measurePreserving invMulLogSqStep) measurable_id]
  exact countablePartitionEntropy_comp_of_injective _ Multiplicative.ofAdd.injective

end TauCeti.Examples.RandomWalk
