/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp

/-!
# Arithmetic cost model for Fourier transforms

`Matrix.mulVecCost` counts real multiplications and additions, in that order.
`List.factorizationCost` adds these counts for a list of factors, so that one
can compare different factorizations of the same transform.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser,
  2018, §5.2.5, Remark 5.10 and Example 5.11, pp. 250–253.
-/

public section

open Finset Matrix Complex
open scoped Real

noncomputable section

namespace Complex

/-- Cost of multiplying by a complex constant. Fourth roots of unity are free,
primitive eighth roots cost two operations of each kind, and other constants cost three.
Sparse products skip zero entries before applying this rule. -/
def constMulCost (c : ℂ) : ℕ × ℕ :=
  if c ^ 4 = 1 then 0 else if c ^ 8 = 1 then (2, 2) else (3, 3)

/-- Cost by fourth and eighth power tests, useful for roots of unity. -/
theorem constMulCost_def (c : ℂ) :
    c.constMulCost = if c ^ 4 = 1 then 0 else if c ^ 8 = 1 then (2, 2) else (3, 3) :=
  constMulCost.eq_def c

/-- The counting rule in terms of signs, quarter turns, and primitive eighth roots. -/
theorem constMulCost_eq_ite_fourth_root (c : ℂ) :
    c.constMulCost = if c = 1 ∨ c = -1 ∨ c = I ∨ c = -I then 0
      else if c ^ 4 = -1 then (2, 2) else (3, 3) := by
  have h4 : c ^ 4 = (c ^ 2) ^ 2 := by ring
  have h8 : c ^ 8 = (c ^ 4) ^ 2 := by ring
  have h : c ^ 4 = 1 ↔ c = 1 ∨ c = -1 ∨ c = I ∨ c = -I := by
    rw [h4, sq_eq_one_iff, sq_eq_one_iff, ← I_sq, sq_eq_sq_iff_eq_or_eq_neg, or_assoc]
  simp only [constMulCost, ← h]
  split
  · rfl
  · rename_i hn
    simp [hn, sq_eq_one_iff, h8]

/-- The arithmetic cost of a Fourier phase can be read off from divisibility
of its exponent, without evaluating the complex exponential. -/
theorem constMulCost_exp_neg {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    (cexp (-(2 * π * I * j / N))).constMulCost =
      if N ∣ j * 4 then 0 else if N ∣ j * 8 then (2, 2) else (3, 3) := by
  have h (k : ℕ) : cexp (-(2 * π * I * j / N)) ^ k = 1 ↔ N ∣ j * k := by
    rw [Complex.exp_neg, inv_pow, inv_eq_one, mul_div_assoc, ← TauCeti.exp_two_pi_I_div_pow,
      ← pow_mul, (Complex.isPrimitiveRoot_exp N hN).pow_eq_one_iff_dvd]
  simp only [constMulCost_def, h]

@[simp] theorem constMulCost_one : (1 : ℂ).constMulCost = 0 := by simp [constMulCost]

@[simp] theorem constMulCost_I : I.constMulCost = 0 := by simp [constMulCost_eq_ite_fourth_root]

@[simp] theorem constMulCost_neg (c : ℂ) : (-c).constMulCost = c.constMulCost := by
  simp only [constMulCost, (by decide : Even 4).neg_pow, (by decide : Even 8).neg_pow]

end Complex

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Real multiplication and addition counts for a sparse matrix-vector product.
A row with `k` nonzero entries requires `k - 1` complex additions. -/
def mulVecCost (A : Matrix ι κ ℂ) : ℕ × ℕ :=
  ∑ i, ((0, 2 * (#{j | A i j ≠ 0} - 1)) + ∑ j with A i j ≠ 0, (A i j).constMulCost)

theorem mulVecCost_def (A : Matrix ι κ ℂ) :
    A.mulVecCost =
      ∑ i, ((0, 2 * (#{j | A i j ≠ 0} - 1)) + ∑ j with A i j ≠ 0, (A i j).constMulCost) :=
  mulVecCost.eq_def A

@[simp] theorem mulVecCost_zero : (0 : Matrix ι κ ℂ).mulVecCost = 0 := by
  simp [mulVecCost_def]

/-- A diagonal matrix only incurs the costs of its nonzero diagonal entries. -/
@[simp] theorem mulVecCost_diagonal [DecidableEq ι] (d : ι → ℂ) :
    (diagonal d).mulVecCost = ∑ i with d i ≠ 0, (d i).constMulCost := by
  rw [mulVecCost_def, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : d i = 0
  · simp [diagonal_apply, h]
  · have hs : {j ∈ (univ : Finset ι) | diagonal d i j ≠ 0} = ({i} : Finset ι) := by
      ext j
      simp [diagonal_apply, h, eq_comm]
    rw [hs]
    simp [h, Prod.ext_iff]

@[simp] theorem mulVecCost_one [DecidableEq ι] : (1 : Matrix ι ι ℂ).mulVecCost = 0 := by
  rw [← diagonal_one, mulVecCost_diagonal]
  simp

/-- Reindexing rows and columns by equivalences does not change the arithmetic cost. -/
@[simp] theorem mulVecCost_submatrix_equiv {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (A : Matrix ι κ ℂ) (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    (A.submatrix e e').mulVecCost = A.mulVecCost := by
  rw [mulVecCost_def, mulVecCost_def]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [card_filter, sum_filter]
  congr 1
  · congr 3
    exact Fintype.sum_equiv e' _ _ fun _ => by rw [submatrix_apply]
  · exact Fintype.sum_equiv e' _ _ fun _ => by rw [submatrix_apply]

/-- Reordering entries is free in the arithmetic cost model. -/
@[simp] theorem mulVecCost_permMatrix [DecidableEq ι] (σ : Equiv.Perm ι) :
    (σ.permMatrix ℂ).mulVecCost = 0 := by
  have h : σ.permMatrix ℂ = (1 : Matrix ι ι ℂ).submatrix σ (Equiv.refl ι) := by
    ext i j
    simp [Equiv.Perm.permMatrix, Matrix.one_apply]
  rw [h, mulVecCost_submatrix_equiv, mulVecCost_one]

end Matrix

namespace List

variable {ι : Type*} [Fintype ι]

/-- Total arithmetic cost of applying the factors successively. -/
def factorizationCost (l : List (Matrix ι ι ℂ)) : ℕ × ℕ :=
  (l.map Matrix.mulVecCost).sum

theorem factorizationCost_def (l : List (Matrix ι ι ℂ)) :
    l.factorizationCost = (l.map Matrix.mulVecCost).sum :=
  factorizationCost.eq_def l

@[simp] theorem factorizationCost_nil : ([] : List (Matrix ι ι ℂ)).factorizationCost = 0 := by
  simp [factorizationCost]

@[simp] theorem factorizationCost_cons (A : Matrix ι ι ℂ) (l : List (Matrix ι ι ℂ)) :
    (A :: l).factorizationCost = A.mulVecCost + l.factorizationCost := by
  simp [factorizationCost]

@[simp] theorem factorizationCost_append (l l' : List (Matrix ι ι ℂ)) :
    (l ++ l').factorizationCost = l.factorizationCost + l'.factorizationCost := by
  simp [factorizationCost]

@[simp] theorem factorizationCost_reverse (l : List (Matrix ι ι ℂ)) :
    l.reverse.factorizationCost = l.factorizationCost := by
  simp [factorizationCost]

end List
