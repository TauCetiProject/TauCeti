/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Bernoulli.Basic
public import TauCeti.Probability.Renewal.Bernoulli.Measure
public import TauCeti.Topology.UnitInterval.Half
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum

/-!
# Examples: renewal processes with increments `0` or `a`

Worked values for increments equal to `a > 0` or to `0`, each with probability `1/2`. The count
`N_t` runs over the closed interval `[0, t]`, so the zero increments before the first positive
increment are genuine arrivals at time zero.

* The count at time zero is geometric, `P(N₀ = j) = 2^(-(j+1))`, and the renewal function is
  `m(0) = 1`.
* At `t = 3a/2` the count has mass `P(N_t = j) = j / 2^(j+1)`, and `m(3a/2) = 3`.
* A count that ignored the zero increments would only see the increments `a`, that is `q = 1`.
  It would give `m(0) = 0` and `m(3a/2) = 1`.
* The renewal measure gives mass `2 = 1/q` to every multiple `n a`.

## References

* Vincent Tassion, *Applied Stochastic Processes*, lecture notes, ETH Zürich, 2025,
  Propositions 5.1 and 5.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open scoped ENNReal NNReal

namespace TauCeti.Examples.BernoulliRenewal

variable {a : ℝ≥0}

/-- At `t = 3a/2` one positive increment fits: `⌊(3a/2)/a⌋₊ = 1`. -/
theorem natFloor_three_mul_div_two_div (ha : 0 < a) : ⌊3 * a / 2 / a⌋₊ = 1 := by
  rw [div_right_comm, mul_div_cancel_right₀ _ ha.ne', Nat.floor_div_ofNat]
  simp

/-! ### The renewal function at `q = 1/2` -/

-- `m(0) = 1`: on average one zero increment precedes the first increment `a`.
example (ha : 0 < a) : (bernoulliMeasure a 0 half).renewalFunction 0 = 1 := by
  rw [renewalFunction_bernoulliMeasure ha (by norm_num)]
  norm_num [coe_half]

-- `m(3a/2) = 3`.
example (ha : 0 < a) : (bernoulliMeasure a 0 half).renewalFunction (3 * a / 2) = 3 := by
  rw [renewalFunction_bernoulliMeasure ha (by norm_num),
    natFloor_three_mul_div_two_div ha]
  norm_num [coe_half]

/-! ### Ignoring the zero increments

Without the zero increments only the increments `a` remain, the case `q = 1`. Then nothing arrives
at time zero, and `[0, 3a/2]` holds only the arrival at `a`. -/

-- `m(0) = 0` without zero increments.
example (ha : 0 < a) : (bernoulliMeasure a 0 1).renewalFunction 0 = 0 := by
  rw [renewalFunction_bernoulliMeasure ha (by simp)]
  simp

-- `m(3a/2) = 1` without zero increments.
example (ha : 0 < a) : (bernoulliMeasure a 0 1).renewalFunction (3 * a / 2) = 1 := by
  rw [renewalFunction_bernoulliMeasure ha (by simp),
    natFloor_three_mul_div_two_div ha]
  norm_num

/-! ### The count law at `q = 1/2` -/

section Count

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}

-- The count at time zero is geometric: `P(N₀ = j) = 2^(-(j+1))`.
example (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) (bernoulliMeasure a 0 half) P) (ha : 0 < a) (j : ℕ) :
    P.real {ω | renewalCountNat T 0 ω = j} = (1 / 2) ^ (j + 1) := by
  rw [measureReal_renewalCountNat_eq_of_bernoulliMeasure hT hindep hlaw ha (by norm_num)]
  norm_num [coe_half, pow_succ, mul_comm]

-- The expected count at time zero is `1`, in agreement with `m(0) = 1`.
example (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) (bernoulliMeasure a 0 half) P) (ha : 0 < a) :
    ∫ ω, (renewalCountNat T 0 ω : ℝ) ∂P = 1 := by
  rw [integral_renewalCountNat_of_bernoulliMeasure hT hindep hlaw ha (by norm_num)]
  norm_num [coe_half]

-- At `t = 3a/2` the count has mass `P(N_t = j) = j / 2^(j+1)`; in particular `P(N_t = 0) = 0`.
example (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) (bernoulliMeasure a 0 half) P) (ha : 0 < a) (j : ℕ) :
    P.real {ω | renewalCountNat T (3 * a / 2) ω = j} = j / 2 ^ (j + 1) := by
  rw [measureReal_renewalCountNat_eq_of_bernoulliMeasure hT hindep hlaw ha (by norm_num),
    natFloor_three_mul_div_two_div ha, coe_half, Nat.choose_one_right]
  rcases j with _ | j
  · simp
  · norm_num [div_pow]
    field_simp
    ring

-- The expected count at `t = 3a/2` is `3`, in agreement with `m(3a/2) = 3`.
example (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) (bernoulliMeasure a 0 half) P) (ha : 0 < a) :
    ∫ ω, (renewalCountNat T (3 * a / 2) ω : ℝ) ∂P = 3 := by
  rw [integral_renewalCountNat_of_bernoulliMeasure hT hindep hlaw ha (by norm_num),
    natFloor_three_mul_div_two_div ha]
  norm_num [coe_half]

end Count

/-! ### The renewal measure at `q = 1/2` -/

-- The renewal measure gives mass `2 = 1/q` to every multiple `n a`.
example (ha : 0 < a) (n : ℕ) : (bernoulliMeasure a 0 half).renewalMeasure {n • a} = 2 := by
  rw [renewalMeasure_bernoulliMeasure_apply_singleton_nsmul (by norm_num) n
    (measurableSet_singleton _) fun m hm ↦ by simpa [ha.ne'] using hm, coe_half,
    ENNReal.ofReal_div_of_pos two_pos]
  simp

end TauCeti.Examples.BernoulliRenewal
