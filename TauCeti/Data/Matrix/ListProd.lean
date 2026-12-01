/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Entries of products of matrices as sums over paths

Over a commutative semiring, the entries of a product `F₀ * ⋯ * Fₙ₋₁` of square matrices indexed
by `X` are sums over the paths `x₀ → x₁ → ⋯ → xₙ` of indices of the products
`F₀ x₀ x₁ * ⋯ * Fₙ₋₁ xₙ₋₁ xₙ` of entries along the path. This file states it for a row vector `φ`
multiplied by the ordered product `(List.ofFn F).prod`. It is the form in which operations
evaluated along the paths of generators of a type `D` structure, as in
`TauCeti.UngradedAInfinityRightModule.matrixAct`, become matrix products.

## Main results

* `Matrix.vecMul_prod_ofFn_apply_eq_sum`: the `z`-entry of `φ ᵥ* (F₀ * ⋯ * Fₙ₋₁)` is the sum, over
  the paths `x₀ → ⋯ → xₙ = z`, of `φ x₀ * F₀ x₀ x₁ * ⋯ * Fₙ₋₁ xₙ₋₁ xₙ`.
-/

public section

open scoped Matrix

namespace Matrix

variable {R X : Type*} [CommSemiring R] [Fintype X] [DecidableEq X]

/-- **A row vector times a product of matrices as a sum over paths.** The `z`-entry of
`φ ᵥ* (F₀ * ⋯ * Fₙ₋₁)` is the sum, over the paths `x₀ → ⋯ → xₙ = z` of indices, of
`φ x₀ * F₀ x₀ x₁ * ⋯ * Fₙ₋₁ xₙ₋₁ xₙ`. -/
theorem vecMul_prod_ofFn_apply_eq_sum {n : ℕ} (F : Fin n → Matrix X X R) (φ : X → R) (z : X) :
    (φ ᵥ* (List.ofFn F).prod) z = ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then φ (x 0) * ∏ l : Fin n, F l (x l.castSucc) (x l.succ) else 0 := by
  induction n generalizing z with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
    simp
  | succ n ih =>
    -- Split off the last index `z` of a path, and sum its penultimate index against `F (last n)`.
    conv_rhs => rw [← (Fin.snocEquiv fun _ ↦ X).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last]
    rw [Finset.sum_eq_single z (fun y _ hy ↦ by simp [hy]) (by simp), List.ofFn_succ',
      List.prod_concat, ← vecMul_vecMul, vecMul, dotProduct]
    simp only [ih, Finset.sum_mul, ite_mul, zero_mul, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.prod_univ_castSucc,
      Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc, mul_assoc]

end Matrix
