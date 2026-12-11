/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.PrimeModel

/-!
# Examples of the finite centered prime model

* For `P = {2, 3}` and unit weights, the model fourth moment is `203 / 432`: the multiplicity
  vectors `(4, 0)`, `(2, 2)` and `(0, 4)` contribute `1 / 16`, `6 · (1 / 4) (2 / 9) = 1 / 3` and
  `2 / 27`, while `(3, 1)` and `(1, 3)` contribute `0` since `ν_p(1) = 0`. The paired vector
  `(2, 2)` alone gives only `1 / 3`.
* For empty `P` every positive-order model moment vanishes.
-/

open Finset TauCeti.Probability

-- The unit-weight model fourth moment of `P = {2, 3}`, computed over the five multiplicity
-- vectors `α` with `α 2 + α 3 = 4`.
example : ∑ t ∈ Fintype.piFinset fun _ : Fin 4 => ({2, 3} : Finset ℕ), (∏ _j : Fin 4, (1 : ℝ)) *
    ∏ p ∈ univ.image t, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ #{j | t j = p} +
      (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ #{j | t j = p}) = 203 / 432 := by
  rw [sum_piFinset_prod_mul_prod_image_eq_sum_piAntidiag _ fun _ => 1]
  rw [← sum_nbij' (s := antidiagonal 4) (fun x p => if p = 2 then x.1 else if p = 3 then x.2 else 0)
    (fun α => (α 2, α 3)) ?_ ?_ ?_ ?_ fun _ _ => rfl]
  · simp [Nat.antidiagonal_succ, Nat.multinomial_insert, Nat.choose]
    norm_num
  · rintro ⟨a, b⟩ hx
    simp_all [mem_piAntidiag]
    grind
  · intro α hα
    simp_all [mem_piAntidiag]
  · rintro ⟨a, b⟩ _
    simp
  · intro α hα
    simp only [mem_piAntidiag, mem_insert, mem_singleton] at hα
    funext p
    grind

-- For empty `P` there are no multiplicity vectors of positive total, so the model moment vanishes.
example (a : ℕ → ℝ) (k : ℕ) (hk : k ≠ 0) :
    ∑ t ∈ Fintype.piFinset fun _ : Fin k => (∅ : Finset ℕ), (∏ j, a (t j)) *
      ∏ p ∈ univ.image t, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ #{j | t j = p} +
        (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ #{j | t j = p}) = 0 := by
  rw [sum_piFinset_prod_mul_prod_image_eq_sum_piAntidiag, piAntidiag_empty_of_ne_zero hk,
    sum_empty]
