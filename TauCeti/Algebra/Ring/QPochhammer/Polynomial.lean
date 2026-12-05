/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.Algebra.Ring.QPochhammer.Basic

import TauCeti.Algebra.Polynomial.Reverse

/-!
# Polynomial reflection and degree bounds for `q`-Pochhammer products

For scalars `x, q` in a commutative ring `A`, the polynomial `q`-Pochhammer product
`TauCeti.qPochhammer (C x * X) (C q) s = ∏ l ∈ range s, (1 - C (x * q ^ l) * X)` has degree
at most `s` and degree-`s` reflection `∏ l ∈ range s, (X - C (x * q ^ l))`.

## Main results

* `Polynomial.reflect_qPochhammer`: the degree-`s` reflection of `qPochhammer (C x * X) (C q) s`
  is `∏ l ∈ range s, (X - C (x * q ^ l))`.
* `Polynomial.natDegree_qPochhammer_le`: `natDegree (qPochhammer (C x * X) (C q) s) ≤ s`.
-/

public section

namespace Polynomial

open Finset TauCeti

/-- The degree-`s` reflection of the `q`-Pochhammer polynomial
`TauCeti.qPochhammer (C x * X) (C q) s` is `∏ l ∈ range s, (X - C (x * q ^ l))`. -/
theorem reflect_qPochhammer {A : Type*} [CommRing A] (x q : A) (s : ℕ) :
    (qPochhammer (C x * X) (C q) s).reflect s = ∏ l ∈ range s, (X - C (x * q ^ l)) := by
  apply (Function.Involutive.injective (f := reflect s) fun _ ↦ reflect_reflect)
  rw [reflect_reflect, qPochhammer_def]
  have href := reflect_prod (range s) (fun l ↦ X - C (x * q ^ l)) (fun _ ↦ 1)
    (fun _ _ ↦ natDegree_X_sub_C_le _)
  rw [sum_const_nat (fun _ _ ↦ rfl), card_range, mul_one] at href
  rw [href]
  refine prod_congr rfl fun l _ ↦ ?_
  rw [reflect_sub, reflect_one_X, reflect_C, pow_one, C_mul, map_pow]
  ring

/-- The polynomial `TauCeti.qPochhammer (C x * X) (C q) s` has degree at most `s`. -/
theorem natDegree_qPochhammer_le {A : Type*} [CommRing A] (x q : A) (s : ℕ) :
    (qPochhammer (C x * X) (C q) s).natDegree ≤ s := by
  rw [← reflect_reflect (N := s) (p := qPochhammer (C x * X) (C q) s), reflect_qPochhammer]
  exact natDegree_reflect_le_of_natDegree_le <|
    (natDegree_prod_le _ _).trans <|
      (sum_le_card_nsmul _ _ 1 fun _ _ ↦ natDegree_X_sub_C_le _).trans (by simp)

end Polynomial
