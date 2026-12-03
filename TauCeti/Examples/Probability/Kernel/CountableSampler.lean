/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.CountableSampler
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Quantile.Discrete
import Mathlib.Tactic.NormNum

/-!
# Examples: endpoint conventions of cumulative-weight samplers

Worked values of `MeasureTheory.Measure.countableSampler` and
`MeasureTheory.Measure.natSampler`, which send a uniform variable `u ∈ [0,1)` to the state
whose left-closed, right-open cumulative-mass interval contains `u`.

* For the weights `1/2, 0, 1/2` on `{0, 1, 2}`, enumerated in their natural order, the sampler
  sends `[0, 1/2)` to `0` and `[1/2, 1)` to `2`, and never returns the weight-zero state `1`.
  With closed intervals the point `1/2` would lie in the intervals of all three states, the
  degenerate interval `{1/2}` of the state `1` included, so a closed-interval rule is not even
  well defined there. At the level `1/2` the sampler returns `2`, the upper quantile of the
  index law, while its lower quantile is `0`.
* For the geometric weights `2^{-(k+1)}` on `ℕ` (`halfGeometric`), the cumulative masses are
  `1 - 2^{-k}`, and `[1 - 2^{-k}, 1 - 2^{-k-1})` goes to `k`. These intervals cover `[0,1)`
  exactly: every `u < 1` lies in one of them and `u = 1` in none, which is why the sampler is
  defined on `[0,1)`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.1, for simulating a chain
  from cumulative weights.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.CountableSampler

/-! ### Weights `1/2, 0, 1/2` on `{0, 1, 2}` -/

/-- The law on `{0, 1, 2}` with weights `1/2`, `0` and `1/2`. -/
def halfZeroHalf : Measure (Fin 3) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 2)

/-- The mass of a set under `halfZeroHalf` collects `1/2` from each of the states `0` and `2`
it contains. -/
theorem halfZeroHalf_real (s : Set (Fin 3)) [DecidablePred (· ∈ s)] :
    halfZeroHalf.real s = (if 0 ∈ s then 1 / 2 else 0) + (if 2 ∈ s then 1 / 2 else 0) := by
  simp only [measureReal_def, halfZeroHalf, smul_apply, add_apply,
    Measure.dirac_apply, indicator_apply, Pi.one_apply, smul_eq_mul]
  split_ifs <;> norm_num [ENNReal.toReal_inv]

instance : IsProbabilityMeasure halfZeroHalf := by
  refine ⟨(ENNReal.toReal_eq_one_iff _).1 ?_⟩
  rw [← measureReal_def, halfZeroHalf_real]
  norm_num

-- The interval `[0, 1/2)` goes to the state `0`.
example (u : Ico (0 : ℝ) 1) :
    halfZeroHalf.countableSampler Fin.valEmbedding u = 0 ↔ (u : ℝ) < 1 / 2 := by
  rw [Measure.countableSampler_eq_iff, halfZeroHalf_real, halfZeroHalf_real]
  simp [u.property.1]

-- The interval `[1/2, 1)` goes to the state `2`.
example (u : Ico (0 : ℝ) 1) :
    halfZeroHalf.countableSampler Fin.valEmbedding u = 2 ↔ 1 / 2 ≤ (u : ℝ) := by
  rw [Measure.countableSampler_eq_iff, halfZeroHalf_real, halfZeroHalf_real]
  norm_num [u.property.2]

-- The weight-zero state `1` is never returned, for any `u` and not only almost every `u`.
example (u : Ico (0 : ℝ) 1) : halfZeroHalf.countableSampler Fin.valEmbedding u ≠ 1 := by
  intro h
  have hpos := halfZeroHalf.measureReal_singleton_countableSampler_pos Fin.valEmbedding u
  rw [h, halfZeroHalf_real] at hpos
  norm_num at hpos

-- With closed intervals `[c_k, c_{k+1}]`, the point `1/2` lies in the interval of every state,
-- including the degenerate interval `{1/2}` of the weight-zero state `1`.
example (a : Fin 3) :
    (1 / 2 : ℝ) ∈ Icc (halfZeroHalf.real {b | Fin.valEmbedding b < Fin.valEmbedding a})
      (halfZeroHalf.real {b | Fin.valEmbedding b ≤ Fin.valEmbedding a}) := by
  fin_cases a <;> norm_num [halfZeroHalf_real]

-- At the level `1/2` the sampler returns the upper quantile `2` of the index law, while the
-- lower quantile is `0`.
example :
    (halfZeroHalf.map fun a => (Fin.valEmbedding a : ℝ)).upperQuantile (1 / 2) = 2 ∧
      (halfZeroHalf.map fun a => (Fin.valEmbedding a : ℝ)).quantile (1 / 2) = 0 := by
  have hu : (1 / 2 : ℝ) ∈ Ico 0 1 := by norm_num
  have hmap : (halfZeroHalf.map fun a => (Fin.valEmbedding a : ℝ)) =
      (halfZeroHalf.map Fin.valEmbedding).map (Nat.cast : ℕ → ℝ) := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      Function.comp_def]
  constructor
  · have h := halfZeroHalf.upperQuantile_map_eq_apply_countableSampler Fin.valEmbedding ⟨_, hu⟩
    have h2 : halfZeroHalf.countableSampler Fin.valEmbedding ⟨_, hu⟩ = 2 := by
      rw [Measure.countableSampler_eq_iff, halfZeroHalf_real, halfZeroHalf_real]
      norm_num
    rw [h, h2]
    simp
  · rw [hmap, ← Nat.cast_zero (R := ℝ),
      Measure.quantile_map_natCast_eq_iff _ (u := 1 / 2) ⟨by norm_num, by norm_num⟩]
    refine ⟨?_, fun j _ => Nat.zero_le j⟩
    classical
    rw [mem_ofPred_eq, map_measureReal_apply (measurable_of_countable _) .of_discrete,
      halfZeroHalf_real]
    norm_num

/-! ### Geometric weights `2^{-(k+1)}` on `ℕ` -/

/-- The geometric law of parameter `1/2`, with weights `2^{-(k+1)}` on `ℕ`. -/
def halfGeometric : Measure ℕ := geometricMeasure ⟨1 / 2, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure halfGeometric := by
  unfold halfGeometric
  infer_instance

private theorem one_sub_half_pow (k : ℕ) : (1 - 1 / 2 : ℝ) ^ k = (2 ^ k)⁻¹ := by
  rw [← inv_pow]
  norm_num

/-- The cumulative mass of `halfGeometric` strictly below `k` is `1 - 2^{-k}`. -/
theorem halfGeometric_real_Iio (k : ℕ) : halfGeometric.real (Iio k) = 1 - (2 ^ k)⁻¹ := by
  rw [← Iio_def, halfGeometric, geometricMeasure_real_Iio (by simp [← unitInterval.coe_ne_zero]),
    Subtype.coe_mk, one_sub_half_pow]

/-- The cumulative mass of `halfGeometric` up to `k` is `1 - 2^{-(k+1)}`. -/
theorem halfGeometric_real_Iic (k : ℕ) :
    halfGeometric.real (Iic k) = 1 - (2 ^ (k + 1))⁻¹ := by
  rw [← Iic_def, halfGeometric, geometricMeasure_real_Iic (by simp [← unitInterval.coe_ne_zero]),
    Subtype.coe_mk, one_sub_half_pow]

-- The weights are `2^{-(k+1)}`.
example (k : ℕ) : halfGeometric.real {k} = (2 ^ (k + 1))⁻¹ := by
  rw [halfGeometric, geometricMeasure_real_singleton (by simp [← unitInterval.coe_ne_zero]),
    Subtype.coe_mk, pow_succ, mul_inv, ← one_sub_half_pow]
  norm_num

-- The interval `[1 - 2^{-k}, 1 - 2^{-k-1})` goes to `k`.
example (u : Ico (0 : ℝ) 1) (k : ℕ) :
    halfGeometric.natSampler u = k ↔ (u : ℝ) ∈ Ico (1 - (2 ^ k)⁻¹) (1 - (2 ^ (k + 1))⁻¹) := by
  rw [Measure.natSampler_eq_iff_mem_Ico, halfGeometric_real_Iio, halfGeometric_real_Iic]

-- Every `u < 1` lies in one of these intervals, namely that of the sampled state, and `u = 1`
-- lies in none.
example : ⋃ k : ℕ, Ico (1 - (2 ^ k)⁻¹ : ℝ) (1 - (2 ^ (k + 1))⁻¹) = Ico 0 1 := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨le_trans ?_ hk.1, hk.2.trans_le ?_⟩
    · simpa using inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    · simp
  · intro hx
    have h := (halfGeometric.natSampler_eq_iff_mem_Ico ⟨x, hx⟩ _).1 rfl
    rw [halfGeometric_real_Iio, halfGeometric_real_Iic] at h
    exact ⟨_, h⟩

end TauCeti.Examples.CountableSampler
