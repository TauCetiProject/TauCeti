/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Bernoulli.Lattice
public import TauCeti.Probability.Renewal.Bernoulli.Measure
public import TauCeti.Probability.Renewal.Bernoulli.OneOrTwo
public import TauCeti.Probability.Renewal.Lattice.Blackwell
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Examples: renewal masses of lattice laws

Worked values of the lattice renewal theorem
`MeasureTheory.Measure.IsLatticeSpan.tendsto_renewalMeasure_real_mul`, which says that at the
greatest span `a` the renewal masses `U({n a})` tend to `a / μ` for the mean `μ` of the increments.

* For increments uniform on `{1, 2}` the mean is `3/2` and `U({n}) = 2/3 + (1/3) (-1/2)ⁿ`:
  `1, 1/2, 3/4, 5/8, …`, which tends to `2/3 = 1 / (3/2)`.
* For increments uniform on `{2, 4}` the greatest span is `2` and the mean is `3`: `U({2n})`
  tends to `2/3`, the greatest span divided by the mean, and `U` vanishes at the odd integers. The
  span `1` is not the greatest, and the prediction `1/3` it would give for `U({n})` is wrong: the
  masses at the integers do not converge.
* For increments in `{0, 1}` taking the value `1` with probability `q > 0`, the greatest span is
  `1`, the mean is `q` and `U({n}) = 1/q` at every `n`: the clusters of zero increments add the
  factor `1/q`.

## References

* Vincent Tassion, *Applied Stochastic Processes*, lecture notes, ETH Zürich, 2025, Theorem 5.12.
* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third
  edition (1968), Chapter XIII.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.LatticeRenewal

/-- The success probability `1/2`. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The value of `half`. -/
theorem coe_half : (half : ℝ) = 1 / 2 := (rfl)

/-- The success probability `half` is less than one. -/
theorem coe_half_lt_one : (half : ℝ) < 1 := by
  norm_num [coe_half]

/-- The closed form `2/3 + (1/3) (-1/2)ⁿ` shared by both uniform laws tends to `2/3`. -/
theorem tendsto_two_thirds_add_mul_pow :
    Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) + 1 / 3 * (-1 / 2) ^ n) atTop (𝓝 (2 / 3)) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (by norm_num [abs_div] : |(-1 / 2 : ℝ)| < 1)).const_mul (1 / 3)).const_add (2 / 3)
  rwa [mul_zero, add_zero] at h

/-! ### Increments uniform on `{1, 2}` -/

-- The mean is `3/2`.
example : ∫⁻ t, (t : ℝ≥0∞) ∂(bernoulliMeasure (2 : ℝ≥0) 1 half) = 3 / 2 := by
  rw [lintegral_coe_bernoulliMeasure, coe_half,
    (by norm_num : (1 / 2 : ℝ) * ((2 : ℝ≥0) : ℝ) + (1 - 1 / 2) * ((1 : ℝ≥0) : ℝ) = 3 / 2),
    ENNReal.ofReal_div_of_pos two_pos]
  simp

/-- For increments uniform on `{1, 2}`, the renewal masses are `2/3 + (1/3) (-1/2)ⁿ`. -/
theorem renewalMeasure_real_uniform_one_two (n : ℕ) :
    (bernoulliMeasure (2 : ℝ≥0) 1 half).renewalMeasure.real {(n : ℝ≥0)} =
      2 / 3 + 1 / 3 * (-1 / 2) ^ n := by
  have h := renewalMeasure_bernoulliMeasure_two_mul_real_singleton_mul half one_ne_zero n
  simp only [mul_one] at h
  rw [h, coe_half]
  ring

-- The first masses are `1, 1/2, 3/4, 5/8`.
example : (List.range 4).map (fun n : ℕ ↦
    (bernoulliMeasure (2 : ℝ≥0) 1 half).renewalMeasure.real {(n : ℝ≥0)}) =
      [1, 1 / 2, 3 / 4, 5 / 8] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map,
    renewalMeasure_real_uniform_one_two]
  norm_num

-- The masses tend to `2/3`.
example : Tendsto (fun n : ℕ ↦
    (bernoulliMeasure (2 : ℝ≥0) 1 half).renewalMeasure.real {(n : ℝ≥0)}) atTop
      (𝓝 (2 / 3)) := by
  simp_rw [renewalMeasure_real_uniform_one_two]
  exact tendsto_two_thirds_add_mul_pow

-- The lattice renewal theorem, at the greatest span `a = 1`, predicts the same limit
-- `a / μ = 1 / (3/2) = 2/3`.
example : Tendsto (fun n : ℕ ↦
    (bernoulliMeasure (2 : ℝ≥0) 1 half).renewalMeasure.real {(n : ℝ≥0)}) atTop
      (𝓝 (2 / 3)) := by
  have hmax := isGreatest_setOf_isLatticeSpan_bernoulliMeasure_two_mul one_pos
    coe_half_lt_one
  have h := hmax.1.tendsto_renewalMeasure_real_mul hmax
  rw [lintegral_coe_bernoulliMeasure, coe_half, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by norm_num)] at h
  simp only [mul_one] at h
  convert h using 2
  norm_num

/-! ### Increments uniform on `{2, 4}` -/

/-- Increments uniform on `{2, 4}` have greatest span `2`. -/
theorem isGreatest_setOf_isLatticeSpan_uniform_two_four :
    IsGreatest {b | (bernoulliMeasure (4 : ℝ≥0) 2 half).IsLatticeSpan b} 2 := by
  have h := isGreatest_setOf_isLatticeSpan_bernoulliMeasure_two_mul two_pos
    coe_half_lt_one
  rwa [(by norm_num : (2 * 2 : ℝ≥0) = 4)] at h

-- The mean is `3`.
example : ∫⁻ t, (t : ℝ≥0∞) ∂(bernoulliMeasure (4 : ℝ≥0) 2 half) = 3 := by
  rw [lintegral_coe_bernoulliMeasure, coe_half,
    (by norm_num : (1 / 2 : ℝ) * ((4 : ℝ≥0) : ℝ) + (1 - 1 / 2) * ((2 : ℝ≥0) : ℝ) = 3)]
  simp

/-- For increments uniform on `{2, 4}`, the renewal masses at the even integers are
`2/3 + (1/3) (-1/2)ⁿ`. -/
theorem renewalMeasure_real_uniform_two_four (n : ℕ) :
    (bernoulliMeasure (4 : ℝ≥0) 2 half).renewalMeasure.real {(n : ℝ≥0) * 2} =
      2 / 3 + 1 / 3 * (-1 / 2) ^ n := by
  have h := renewalMeasure_bernoulliMeasure_two_mul_real_singleton_mul half two_ne_zero n
  rw [(by norm_num : (2 * 2 : ℝ≥0) = 4)] at h
  rw [h, coe_half]
  ring

-- The masses at the even integers tend to `2/3`.
example : Tendsto (fun n : ℕ ↦
    (bernoulliMeasure (4 : ℝ≥0) 2 half).renewalMeasure.real {(n : ℝ≥0) * 2}) atTop
      (𝓝 (2 / 3)) := by
  simp_rw [renewalMeasure_real_uniform_two_four]
  exact tendsto_two_thirds_add_mul_pow

/-- For increments uniform on `{2, 4}`, the renewal measure vanishes at the odd integers. -/
theorem renewalMeasure_uniform_two_four_odd (n : ℕ) :
    (bernoulliMeasure (4 : ℝ≥0) 2 half).renewalMeasure {((2 * n + 1 : ℕ) : ℝ≥0)} = 0 := by
  have hspan := isGreatest_setOf_isLatticeSpan_uniform_two_four.1.renewalMeasure
  by_contra h
  obtain ⟨m, hm⟩ := hspan.exists_nat_mul_eq_of_measure_singleton_ne_zero h
  have hm' : m * 2 = 2 * n + 1 := by exact_mod_cast hm
  omega

/-- For increments uniform on `{2, 4}`, the renewal masses at the integers do not converge: they
vanish at the odd integers and tend to `2/3` along the even integers. -/
theorem not_exists_tendsto_renewalMeasure_real_uniform_two_four :
    ¬ ∃ L, Tendsto (fun n : ℕ ↦
      (bernoulliMeasure (4 : ℝ≥0) 2 half).renewalMeasure.real {(n : ℝ≥0)}) atTop (𝓝 L) := by
  rintro ⟨L, h⟩
  have hodd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (by omega : n ≤ 2 * n + 1)) tendsto_id
  have heven : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (by omega : n ≤ 2 * n)) tendsto_id
  have hzero := h.comp hodd
  simp only [Function.comp_def, measureReal_def, renewalMeasure_uniform_two_four_odd,
    ENNReal.toReal_zero] at hzero
  have htwo : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) + 1 / 3 * (-1 / 2) ^ n) atTop (𝓝 L) := by
    refine (h.comp heven).congr fun n ↦ ?_
    rw [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, mul_comm,
      renewalMeasure_real_uniform_two_four]
  have hL := tendsto_nhds_unique tendsto_two_thirds_add_mul_pow htwo
  rw [← tendsto_const_nhds_iff.1 hzero] at hL
  norm_num at hL

-- With the span `1`, which is not the greatest span, the lattice renewal theorem would predict
-- `1 / 3` at every integer. That prediction fails, since the masses at the integers do not
-- converge at all.
example : ¬ Tendsto (fun n : ℕ ↦
    (bernoulliMeasure (4 : ℝ≥0) 2 half).renewalMeasure.real {(n : ℝ≥0)}) atTop
      (𝓝 (1 / 3)) :=
  fun h ↦ not_exists_tendsto_renewalMeasure_real_uniform_two_four ⟨_, h⟩

/-! ### Increments in `{0, 1}` -/

section ZeroOne

variable {q : unitInterval}

-- The mean is `q`.
example : ∫⁻ t, (t : ℝ≥0∞) ∂(bernoulliMeasure (1 : ℝ≥0) 0 q) = ENNReal.ofReal q := by
  rw [lintegral_coe_bernoulliMeasure]
  simp

-- The greatest span is `1`.
example (hq : 0 < (q : ℝ)) : IsGreatest {b | (bernoulliMeasure (1 : ℝ≥0) 0 q).IsLatticeSpan b} 1 :=
  have hspan : (bernoulliMeasure (1 : ℝ≥0) 0 q).IsLatticeSpan 1 := by
    simpa using isLatticeSpan_bernoulliMeasure_natCast_mul (q := q) 1 0 one_pos
  hspan.isGreatest_of_measure_singleton_pos
    (pos_iff_ne_zero.2 (bernoulliMeasure_singleton_left_ne_zero hq))

-- The renewal mass is `1/q` at every integer, which is `a / μ` for the greatest span `a = 1`.
example (hq : 0 < (q : ℝ)) (n : ℕ) :
    (bernoulliMeasure (1 : ℝ≥0) 0 q).renewalMeasure {(n : ℝ≥0)} = (ENNReal.ofReal q)⁻¹ := by
  have h := renewalMeasure_bernoulliMeasure_apply_singleton_nsmul (a := (1 : ℝ≥0)) hq n
    (measurableSet_singleton _) (fun m hm ↦ by simpa using hm)
  rwa [nsmul_one] at h

end ZeroOne

end TauCeti.Examples.LatticeRenewal
