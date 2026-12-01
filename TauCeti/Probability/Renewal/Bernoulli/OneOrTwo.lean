/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Countdown.Mass
public import TauCeti.Probability.Renewal.Lattice.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Renewal masses for increments of one or two lattice steps

Let the increments equal `2a` with probability `q` and `a` otherwise, that is, have the law
`Ber(2a, a, q)`. The renewal measure is carried by the multiples of `a`, and its masses
`uₙ := U({n a})` solve the two-step linear recursion

```text
u₀ = 1,   u₁ = 1 - q,   uₙ₊₂ = (1 - q) uₙ₊₁ + q uₙ,
```

whose characteristic roots are `1` and `-q`. Hence

```text
U({n a}) = (1 + q (-q)ⁿ) / (1 + q)   for every n ≥ 0 and every q ∈ [0, 1].
```

For `q < 1` the masses converge to `1 / (1 + q)`, alternately from above and below when `q > 0`.
The limit is the greatest span `a` divided by the mean `a (1 + q)`, as the lattice renewal theorem
predicts. For `q = 1/2` the masses are `2/3 + (1/3) (-1/2)ⁿ`: `1, 1/2, 3/4, 5/8, …`. For `q = 1`
the law is the point mass at `2a`, whose greatest span is `2a`, and the masses alternate between
`1` and `0`.

## Main results

* `TauCeti.Probability.renewalMeasure_bernoulliMeasure_two_one_apply_singleton` — the closed form
  on `ℕ` for the law `Ber(2, 1, q)`.
* `TauCeti.Probability.renewalMeasure_bernoulliMeasure_two_nsmul_apply_singleton_nsmul` — the
  closed form at the multiples `n • a` of a step `a` in an additive monoid.
* `TauCeti.Probability.renewalMeasure_bernoulliMeasure_two_mul_real_singleton_mul` — the closed
  form at the multiples `n a` of a nonzero step `a` in `ℝ≥0`, as real masses.
* `TauCeti.Probability.isLatticeSpan_bernoulliMeasure_natCast_mul` — a two-point law on the
  multiples of a positive `a` has span `a`.
* `TauCeti.Probability.isGreatest_setOf_isLatticeSpan_bernoulliMeasure_two_mul` — for `q < 1` the
  greatest span is `a`, so the lattice renewal theorem applies with span `a`.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third
  edition (1968), Chapter XIII, recurrent events and the renewal equation for integer-valued
  waiting times.
* Vincent Tassion, *Applied Stochastic Processes*, lecture notes, ETH Zürich, 2025, Theorem 5.12.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable (q : unitInterval)

/-- The closed form `(1 + q (-q)ⁿ) / (1 + q)` is nonnegative. -/
private theorem renewalMass_nonneg (n : ℕ) : 0 ≤ (1 + q * (-q : ℝ) ^ n) / (1 + q) := by
  have hq0 : (0 : ℝ) ≤ q := unitInterval.nonneg q
  have hq1 : (q : ℝ) ≤ 1 := unitInterval.le_one q
  have hpow : |(-q : ℝ) ^ n| ≤ 1 := by
    rw [abs_pow, abs_neg, abs_of_nonneg hq0]
    exact pow_le_one₀ hq0 hq1
  have hprod : -1 ≤ (q : ℝ) * (-q : ℝ) ^ n := by
    have h := neg_abs_le ((q : ℝ) * (-q : ℝ) ^ n)
    rw [abs_mul, abs_of_nonneg hq0] at h
    nlinarith
  exact div_nonneg (by linarith) (by linarith)

/-- The law `Ber(2, 1, q)` on `ℕ` is `Ber(1, 0, q)` shifted by one. -/
private theorem map_succ_bernoulliMeasure_one_zero :
    (bernoulliMeasure (1 : ℕ) 0 q).map Nat.succ = bernoulliMeasure (2 : ℕ) 1 q := by
  simp

/-- The mass of `Ber(1, 0, q)` at zero is `1 - q`. -/
private theorem bernoulliMeasure_one_zero_singleton_zero :
    bernoulliMeasure (1 : ℕ) 0 q {0} = ENNReal.ofReal (1 - q) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton _) (by simp) rfl,
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- The two-step recursion `uₙ₊₂ = (1 - q) uₙ₊₁ + q uₙ` of the renewal masses of `Ber(2, 1, q)`
on `ℕ`, with `Ber(1, 0, q)` as the law of the increment minus one. -/
private theorem renewalMeasure_bernoulliMeasure_two_one_apply_add_two (n : ℕ) :
    (bernoulliMeasure (2 : ℕ) 1 q).renewalMeasure {n + 2} =
      ENNReal.ofReal (1 - q) * (bernoulliMeasure (2 : ℕ) 1 q).renewalMeasure {n + 1} +
        ENNReal.ofReal q * (bernoulliMeasure (2 : ℕ) 1 q).renewalMeasure {n} := by
  rw [← map_succ_bernoulliMeasure_one_zero, Measure.renewalMeasure_map_succ_apply_succ,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero (j : ℕ) : bernoulliMeasure (1 : ℕ) 0 q {j + 2} = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem q (measurableSet_singleton _) (by simp)
      (by simp)
  have h1 : bernoulliMeasure (1 : ℕ) 0 q {1} = ENNReal.ofReal q := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton _) rfl (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  simp only [hzero, zero_mul, Finset.sum_const_zero, zero_add,
    bernoulliMeasure_one_zero_singleton_zero, h1, Nat.sub_zero]
  rw [add_comm, Nat.add_sub_cancel]

/-- **Renewal masses for increments one or two.** For increments equal to `2` with probability `q`
and `1` otherwise, the renewal mass at `n` is `(1 + q (-q)ⁿ) / (1 + q)`. It counts the artificial
arrival at time zero, so it is `1` at `n = 0`. -/
theorem renewalMeasure_bernoulliMeasure_two_one_apply_singleton (n : ℕ) :
    (bernoulliMeasure (2 : ℕ) 1 q).renewalMeasure {n} =
      ENNReal.ofReal ((1 + q * (-q : ℝ) ^ n) / (1 + q)) := by
  have hq0 : (0 : ℝ) ≤ q := unitInterval.nonneg q
  have hq1 : (q : ℝ) ≤ 1 := unitInterval.le_one q
  have hpos : (0 : ℝ) < 1 + q := by linarith
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [← map_succ_bernoulliMeasure_one_zero, Measure.renewalMeasure_map_succ_apply_zero,
      pow_zero, mul_one, div_self hpos.ne', ENNReal.ofReal_one]
  | one =>
    have hval : (1 + q * (-q : ℝ) ^ 1) / (1 + q) = 1 - q := by
      field_simp
      ring
    rw [← map_succ_bernoulliMeasure_one_zero, Measure.renewalMeasure_map_succ_apply_succ,
      Finset.sum_range_one, Nat.sub_zero, Measure.renewalMeasure_map_succ_apply_zero, mul_one,
      bernoulliMeasure_one_zero_singleton_zero, hval]
  | more n ih ih' =>
    rw [renewalMeasure_bernoulliMeasure_two_one_apply_add_two, ih', ih,
      ← ENNReal.ofReal_mul (sub_nonneg.2 hq1), ← ENNReal.ofReal_mul hq0,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hq1) (renewalMass_nonneg q _))
        (mul_nonneg hq0 (renewalMass_nonneg q _))]
    congr 1
    field_simp
    ring

section AddMonoid

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α] {a : α}

/-- **Renewal masses for increments of one or two steps.** In an additive monoid with jointly
measurable addition, take increments equal to `2 • a` with probability `q` and `a` otherwise. A
measurable singleton `{n • a}` whose index `n` is unique has renewal mass
`(1 + q (-q)ⁿ) / (1 + q)`. -/
theorem renewalMeasure_bernoulliMeasure_two_nsmul_apply_singleton_nsmul (n : ℕ)
    (hs : MeasurableSet ({n • a} : Set α)) (hn : ∀ m : ℕ, m • a = n • a → m = n) :
    (bernoulliMeasure (2 • a) a q).renewalMeasure {n • a} =
      ENNReal.ofReal ((1 + q * (-q : ℝ) ^ n) / (1 + q)) := by
  have hf : Measurable (multiplesHom α a) := measurable_of_countable _
  have hlaw : (bernoulliMeasure (2 : ℕ) 1 q).map (multiplesHom α a) =
      bernoulliMeasure (2 • a) a q := by
    simp [map_bernoulliMeasure' _ _ hf]
  have hpre : multiplesHom α a ⁻¹' {n • a} = {n} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨by simp, ?_⟩
    simpa only [mem_preimage, mem_singleton_iff, multiplesHom_apply] using hn
  rw [← hlaw, ← Measure.map_renewalMeasure _ _ hf, Measure.map_apply hf hs, hpre,
    renewalMeasure_bernoulliMeasure_two_one_apply_singleton]

end AddMonoid

/-- For a nonzero step `a` in `ℝ≥0` and increments equal to `2a` with probability `q` and `a`
otherwise, the renewal mass at `n a` is `(1 + q (-q)ⁿ) / (1 + q)`. The renewal measure is carried
by the multiples of `a` (`MeasureTheory.Measure.IsLatticeSpan.renewalMeasure`), so these masses
determine it. -/
theorem renewalMeasure_bernoulliMeasure_two_mul_real_singleton_mul {a : ℝ≥0} (ha : a ≠ 0)
    (n : ℕ) :
    (bernoulliMeasure (2 * a) a q).renewalMeasure.real {(n : ℝ≥0) * a} =
      (1 + q * (-q : ℝ) ^ n) / (1 + q) := by
  have h := renewalMeasure_bernoulliMeasure_two_nsmul_apply_singleton_nsmul q (a := a) n
    (measurableSet_singleton _) fun m hm ↦ by simpa [nsmul_eq_mul, ha] using hm
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal (renewalMass_nonneg q n)]

variable {q}

/-- For a positive step `a`, a two-point law on multiples of `a` has span `a`. -/
theorem isLatticeSpan_bernoulliMeasure_natCast_mul {a : ℝ≥0} (m k : ℕ) (ha : 0 < a) :
    (bernoulliMeasure ((m : ℝ≥0) * a) ((k : ℝ≥0) * a) q).IsLatticeSpan a :=
  ⟨ha, mem_ae_iff.2 (bernoulliMeasure_apply_of_notMem_of_notMem q
    (countable_range _).measurableSet.compl (fun h ↦ h ⟨m, rfl⟩) fun h ↦ h ⟨k, rfl⟩)⟩

/-- For a positive step `a`, increments equal to `2a` with probability `q` and `a` otherwise have
span `a`. -/
theorem isLatticeSpan_bernoulliMeasure_two_mul {a : ℝ≥0} (ha : 0 < a) :
    (bernoulliMeasure (2 * a) a q).IsLatticeSpan a := by
  simpa using isLatticeSpan_bernoulliMeasure_natCast_mul (q := q) 2 1 ha

/-- For a positive step `a` and `q < 1`, the law of increments equal to `2a` with probability `q`
and `a` otherwise has greatest span `a`. For `q = 1` it is the point mass at `2a`, whose greatest
span is `2a`. -/
theorem isGreatest_setOf_isLatticeSpan_bernoulliMeasure_two_mul {a : ℝ≥0} (ha : 0 < a)
    (hq : (q : ℝ) < 1) :
    IsGreatest {b | (bernoulliMeasure (2 * a) a q).IsLatticeSpan b} a :=
  (isLatticeSpan_bernoulliMeasure_two_mul ha).isGreatest_of_measure_singleton_pos
    (pos_iff_ne_zero.2 (bernoulliMeasure_singleton_right_ne_zero hq))

end TauCeti.Probability
