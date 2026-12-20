/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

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
Dropping the term of one unit `l` from the form, the weight instead concentrates on the edge
`{z | ∀ i ≠ l, z i = z₀ i}` of the cube, and an affine term in `bit z l` then prescribes its
limits at the two points of the edge.

## Main results

* `TauCeti.sum_exp_sum_bit_mul`: `∑ z, exp (∑ i, bit z i * x i) = ∏ i, (1 + exp (x i))`.
* `TauCeti.prod_sigmoid_ite_eq_exp_div`: `∏ i, sigmoid (±x i)` is the normalised weight
  `exp (∑ i, bit z i * x i) / ∏ i, (1 + exp (x i))`.
* `TauCeti.exists_sum_sub_mul_exp_sum_mul_bit_neg`: if `p v₀ < q v₀` for a probability vector
  `p` and a nonnegative vector `q`, some weights `exp (∑ j, w j * bit v j)` have a smaller mean
  under `p` than under `q`.
* `TauCeti.exists_tendsto_exp_add_sum_mul_bit`: exponentials of affine forms
  `c n + ∑ j, w n j * bit v j` converge to any nonnegative function of `v l` on the edge
  `{v | ∀ j ≠ l, v j = y j}` and to `0` off it.
-/

public section

open Real Filter Topology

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

/-- **Exponentials of affine forms approximate a function on an edge of the cube.** For a
configuration `y`, a unit `l` and nonnegative values `g b`, some affine forms
`c n + ∑ j, w n j * bit v j` have exponentials converging to `g (v l)` at every `v` of the edge
`{v | ∀ j ≠ l, v j = y j}` and to `0` at every other configuration. -/
theorem exists_tendsto_exp_add_sum_mul_bit [DecidableEq σ] (y : σ → Bool) (l : σ)
    {g : Bool → ℝ} (hg : ∀ b, 0 ≤ g b) :
    ∃ (w : ℕ → σ → ℝ) (c : ℕ → ℝ), ∀ v, Tendsto (fun n ↦ exp (c n + ∑ j, w n j * bit v j))
      atTop (𝓝 (if ∀ j, j ≠ l → v j = y j then g (v l) else 0)) := by
  -- The exponent is `β n (v l) - n * D v`, where `exp (β n b) = g b + exp (-n)` and `D v` counts
  -- the units `j ≠ l` at which `v` differs from `y`.
  set β : ℕ → Bool → ℝ := fun n b ↦ log (g b + exp (-n))
  set D : (σ → Bool) → ℝ := fun v ↦ ∑ j, if j = l ∨ v j = y j then 0 else 1
  set w : ℕ → σ → ℝ := fun n j ↦ if j = l then β n true - β n false else n * (2 * bit y j - 1)
  set c : ℕ → ℝ := fun n ↦ β n false - ∑ j, if j = l then 0 else n * (2 * bit y j - 1) * bit y j
  refine ⟨w, c, fun v ↦ ?_⟩
  have hexp (n : ℕ) : exp (c n + ∑ j, w n j * bit v j) =
      (g (v l) + exp (-n)) * exp (-(n * D v)) := by
    have hterm (j : σ) : w n j * bit v j - (if j = l then 0 else n * (2 * bit y j - 1) * bit y j) =
        (if j = l then (β n true - β n false) * bit v j else 0) -
          n * (if j = l ∨ v j = y j then 0 else 1) := by
      by_cases hj : j = l
      · simp [w, hj]
      · simp only [w, hj, ↓reduceIte, false_or, bit_def]
        cases v j <;> cases y j <;> norm_num
    have hsum : ∑ j, w n j * bit v j - ∑ j, (if j = l then 0 else n * (2 * bit y j - 1) * bit y j)
        = (β n true - β n false) * bit v l - n * D v := by
      rw [← Finset.sum_sub_distrib]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum, D]
    have hβ : β n false + (β n true - β n false) * bit v l = β n (v l) := by
      cases h : v l <;> simp [h]
    have hβexp : exp (β n (v l)) = g (v l) + exp (-n) :=
      exp_log (add_pos_of_nonneg_of_pos (hg _) (exp_pos _))
    rw [← hβexp, ← exp_add, ← hβ]
    congr 1
    linarith
  simp_rw [hexp]
  have hg' : Tendsto (fun n : ℕ ↦ g (v l) + exp (-(n : ℝ))) atTop (𝓝 (g (v l))) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_add
      (g (v l))
  have hD : 0 ≤ D v := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  split_ifs with hv
  · -- On the edge `D v = 0`.
    have hD0 : D v = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j = l <;> simp [hj, hv j]
    simpa [hD0] using hg'
  · -- Off the edge `D v > 0`, so `exp (-(n * D v)) → 0`.
    have hDpos : 0 < D v := by
      refine hD.lt_of_ne fun h ↦ hv fun j hj ↦ ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by split_ifs <;> norm_num).1 h.symm j
        (Finset.mem_univ j)
      simpa [hj] using this
    have hexp0 : Tendsto (fun n : ℕ ↦ exp (-(n * D v))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hDpos)
    simpa using hg'.mul hexp0

end TauCeti
