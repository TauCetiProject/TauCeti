/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

/-!
# Exponentials of linear forms over binary configurations

For a linear form `z ↦ ∑ i, bit z i * x i` in the `{0, 1}` encoding of configurations
`z : σ → Bool`, the exponential weight `exp (∑ i, bit z i * x i)` factors over the units. Summed
over all configurations it gives `∏ i, (1 + exp (x i))`, and normalised by that sum it is a
product of logistic probabilities `sigmoid (±x i)`. These are the partition function and the
law of independent binary units in an external field, as in the layers of a restricted
Boltzmann machine.

With `x i = a * (2 * bit z₀ i - 1)` and `a` large, the exponential weight concentrates on the
single configuration `z₀`: every other configuration loses at least `a` in the exponent. So such
weights separate any nonnegative vector `q` from a probability vector `p` with `p z₀ < q z₀`.

## Main results

* `TauCeti.sum_exp_sum_bit_mul`: `∑ z, exp (∑ i, bit z i * x i) = ∏ i, (1 + exp (x i))`.
* `TauCeti.prod_sigmoid_ite_eq_exp_div`: `∏ i, sigmoid (±x i)` is the normalised weight
  `exp (∑ i, bit z i * x i) / ∏ i, (1 + exp (x i))`.
* `TauCeti.exists_sum_sub_mul_exp_sum_mul_bit_neg`: if `p v₀ < q v₀` for a probability vector
  `p` and a nonnegative vector `q`, some weights `exp (∑ j, w j * bit v j)` have a smaller mean
  under `p` than under `q`.
-/

public section

open Real

namespace TauCeti

variable {σ : Type*} [Fintype σ]

/-- Summing the exponential of a linear form over all `{0, 1}` configurations factors over the
units, each contributing `1 + exp (x i)`. -/
theorem sum_exp_sum_bit_mul [DecidableEq σ] (x : σ → ℝ) :
    ∑ z : σ → Bool, exp (∑ i, bit z i * x i) = ∏ i, (1 + exp (x i)) := by
  have h := Fintype.prod_sum fun i (b : Bool) ↦ exp ((if b then 1 else 0) * x i)
  simp only [Fintype.sum_bool, ↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, exp_zero] at h
  simp_rw [exp_sum, bit_def, ← h]
  exact Finset.prod_congr rfl fun i _ ↦ add_comm _ _

/-- A product of logistic probabilities is a normalised Boltzmann weight:
`∏ i, sigmoid (±x i) = exp (∑ i, bit z i * x i) / ∏ i, (1 + exp (x i))`, with sign `+` where
`z i` is true. -/
theorem prod_sigmoid_ite_eq_exp_div (x : σ → ℝ) (z : σ → Bool) :
    ∏ i, sigmoid (if z i then x i else -x i) =
      exp (∑ i, bit z i * x i) / ∏ i, (1 + exp (x i)) := by
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity), ← Finset.prod_mul_distrib,
    exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [bit_def, sigmoid_def]
  cases z i
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, zero_mul, exp_zero]
    field_simp
  · simp only [↓reduceIte, exp_neg, one_mul]
    field_simp
    ring

/-- Exponentials of linear forms separate a nonnegative vector from a probability vector on
binary configurations: if `p` is a probability vector, `q` is nonnegative and `p v₀ < q v₀`, then
some `w` gives `∑ v, (p v - q v) * exp (∑ j, w j * bit v j) < 0`. -/
theorem exists_sum_sub_mul_exp_sum_mul_bit_neg [DecidableEq σ] {p q : (σ → Bool) → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hq : ∀ v, 0 ≤ q v) {v₀ : σ → Bool}
    (hv₀ : p v₀ < q v₀) :
    ∃ w : σ → ℝ, ∑ v, (p v - q v) * exp (∑ j, w j * bit v j) < 0 := by
  -- Take `w j = a * (2 * bit v₀ j - 1)` with `a` large, so the weights concentrate on `v₀`.
  set δ := q v₀ - p v₀
  have hδ : 0 < δ := sub_pos.2 hv₀
  set a := 2 / δ
  have ha : 0 < a := div_pos two_pos hδ
  have hea : exp (-a) < δ / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos a) (half_pos hδ), inv_div]
    linarith [add_one_le_exp a]
  set s : (σ → Bool) → ℝ := fun v ↦ ∑ j, a * (2 * bit v₀ j - 1) * bit v j
  -- Away from `v₀` the exponent drops by at least `a`, one unit of `a` per differing coordinate.
  have hs (v : σ → Bool) (hv : v ≠ v₀) : s v - s v₀ ≤ -a := by
    have hterm (j : σ) : a * (2 * bit v₀ j - 1) * bit v j - a * (2 * bit v₀ j - 1) * bit v₀ j =
        -(a * if v j = v₀ j then 0 else 1) := by
      simp only [bit_def]
      cases v j <;> cases v₀ j <;> norm_num
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    have h1 : a ≤ ∑ j, a * if v j = v₀ j then 0 else 1 :=
      le_of_eq_of_le (by simp [hj]) (Finset.single_le_sum (f := fun j ↦ a * if v j = v₀ j then 0
        else 1) (fun j _ ↦ by positivity) (Finset.mem_univ j))
    simp only [s, ← Finset.sum_sub_distrib, hterm, Finset.sum_neg_distrib]
    linarith
  have hbound (v : σ → Bool) : (p v - q v) * exp (s v - s v₀) ≤
      (if v = v₀ then p v₀ - q v₀ else 0) + p v * exp (-a) := by
    by_cases hv : v = v₀
    · subst hv
      simp only [sub_self, exp_zero, mul_one, ↓reduceIte]
      have := mul_nonneg (hp v) (exp_pos (-a)).le
      linarith
    · simp only [hv, ↓reduceIte, zero_add]
      calc (p v - q v) * exp (s v - s v₀) ≤ p v * exp (s v - s v₀) :=
            mul_le_mul_of_nonneg_right (by linarith [hq v]) (exp_pos _).le
        _ ≤ p v * exp (-a) := mul_le_mul_of_nonneg_left (exp_le_exp.2 (hs v hv)) (hp v)
  have hneg : ∑ v, (p v - q v) * exp (s v - s v₀) < 0 := by
    refine (Finset.sum_le_sum fun v _ ↦ hbound v).trans_lt ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_mul, hp1]
    simp only [Finset.mem_univ, ↓reduceIte, one_mul]
    linarith
  refine ⟨fun j ↦ a * (2 * bit v₀ j - 1), ?_⟩
  have hexp (v : σ → Bool) : exp (∑ j, a * (2 * bit v₀ j - 1) * bit v j) =
      exp (s v₀) * exp (s v - s v₀) := by
    rw [← exp_add, add_sub_cancel]
  simp only [hexp, mul_left_comm _ (exp (s v₀)), ← Finset.mul_sum]
  exact mul_neg_of_pos_of_neg (exp_pos _) hneg

end TauCeti
