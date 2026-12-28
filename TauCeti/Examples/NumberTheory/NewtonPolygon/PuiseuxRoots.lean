/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.Puiseux

/-!
# Counting Puiseux roots of nonnegative order

Over an algebraically closed field `K` of characteristic zero, the number of roots of nonnegative
order of a polynomial `∑ Fᵢ Yⁱ` over the Puiseux field, with coefficients of nonnegative order not
all positive, is the largest `j` with `ord Fⱼ = 0`. Two quadratics test this count.

* `t Y ^ 2 - Y + 1` is the equation of the Catalan series. Here `ord F₂ = 1` and
  `ord F₁ = ord F₀ = 0`, so exactly one root, the Catalan series, has nonnegative order; the other
  has order `-1`.
* `Y ^ 2 - Y` has the roots `0` and `1`, both of nonnegative order, and `ord F₂ = 0`. The root `0`
  has to be counted.
-/

public section

open Polynomial TauCeti.puiseuxField

namespace TauCeti.PuiseuxRootsExample

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The Catalan equation `t Y ^ 2 - Y + 1 = 0` has exactly one Puiseux root of nonnegative order. -/
theorem card_filter_roots_catalan :
    ((C (single K 1 1) * X ^ 2 - X + 1 : (puiseuxField K)[X]).roots.filter
      (0 ≤ addVal K ·)).card = 1 := by
  have ht : addVal K (single K 1 1) = 1 := addVal_single 1 one_ne_zero
  have hcoeff (i : ℕ) :
      addVal K ((C (single K 1 1) * X ^ 2 - X + 1 : (puiseuxField K)[X]).coeff i) =
        if i ≤ 1 then 0 else if i = 2 then 1 else ⊤ := by
    match i with
    | 0 | 1 | 2 | i + 3 => simp [-addVal_apply, coeff_X, coeff_one, ht]
  refine (isGreatest_card_filter_roots_addVal_nonneg_of_isAlgClosed (fun i ↦ ?_)
    ⟨0, by rw [hcoeff]; simp⟩).unique ⟨by rw [Set.mem_ofPred_eq, hcoeff]; simp, fun j hj ↦ ?_⟩
  · rw [hcoeff]
    split_ifs <;> simp
  · rw [Set.mem_ofPred_eq, hcoeff] at hj
    by_contra h
    split_ifs at hj <;> simp_all

/-- Both roots `0` and `1` of `Y ^ 2 - Y` are counted as roots of nonnegative order. -/
theorem card_filter_roots_X_sq_sub_X :
    ((X ^ 2 - X : (puiseuxField K)[X]).roots.filter (0 ≤ addVal K ·)).card = 2 := by
  have hcoeff (i : ℕ) : addVal K ((X ^ 2 - X : (puiseuxField K)[X]).coeff i) =
      if i = 1 ∨ i = 2 then 0 else ⊤ := by
    match i with
    | 0 | 1 | 2 | i + 3 => simp [-addVal_apply, coeff_X, coeff_X_pow]
  refine (isGreatest_card_filter_roots_addVal_nonneg_of_isAlgClosed (fun i ↦ ?_)
    ⟨1, by rw [hcoeff]; simp⟩).unique ⟨by rw [Set.mem_ofPred_eq, hcoeff]; simp, fun j hj ↦ ?_⟩
  · rw [hcoeff]
    split_ifs <;> simp
  · rw [Set.mem_ofPred_eq, hcoeff] at hj
    split_ifs at hj with h
    · omega
    · exact absurd hj WithTop.top_ne_zero

end TauCeti.PuiseuxRootsExample
