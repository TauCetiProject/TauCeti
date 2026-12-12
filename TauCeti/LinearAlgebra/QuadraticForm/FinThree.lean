/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.QuadraticForm.MvPolynomial

/-!
# Quadratic forms on `R³` in coordinates

A quadratic form `Q` on `R³` over a commutative ring `R` is determined by six values: `Q` at the
three standard basis vectors and its polar form at the three pairs of them. This holds in every
characteristic, also where `2` is not invertible. Conversely, each coefficient vector
`c : Fin 6 → R` gives the form `c₀ x² + c₁ y² + c₂ z² + c₃ xy + c₄ xz + c₅ yz`, and distinct
vectors give distinct forms.

## Main definitions

* `QuadraticMap.ternary`: the quadratic form on `R³` with a given coefficient vector.
* `QuadraticMap.coeffsFinThree`: the coefficient vector of a quadratic form on `R³`.

## Main statements

* `QuadraticMap.apply_fin_three`: the expansion
  `Q v = Σ vᵢ² Q(eᵢ) + Σ_{i < j} vᵢ vⱼ polar Q eᵢ eⱼ`.
* `QuadraticMap.ternary_coeffsFinThree`: each quadratic form on `R³` is `ternary` of its
  coefficient vector.
* `QuadraticMap.ternary_injective`: the coefficient vector of a quadratic form on `R³` is unique.

The expansion `QuadraticMap.apply_fin_three` is the case `Fin 3` of
`QuadraticMap.eval_toMvPolynomial` in `TauCeti.LinearAlgebra.QuadraticForm.MvPolynomial`, with
the `Sym2` sum written out.
-/

public section

namespace QuadraticMap

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The quadratic form `c₀ x² + c₁ y² + c₂ z² + c₃ xy + c₄ xz + c₅ yz` on `R³` with coefficient
vector `c`. -/
def ternary (c : Fin 6 → R) : QuadraticForm R (Fin 3 → R) :=
  c 0 • proj 0 0 + c 1 • proj 1 1 + c 2 • proj 2 2 + c 3 • proj 0 1 + c 4 • proj 0 2 +
    c 5 • proj 1 2

@[simp]
theorem ternary_apply (c : Fin 6 → R) (v : Fin 3 → R) :
    ternary c v = c 0 * v 0 ^ 2 + c 1 * v 1 ^ 2 + c 2 * v 2 ^ 2 + c 3 * (v 0 * v 1) +
      c 4 * (v 0 * v 2) + c 5 * (v 1 * v 2) := by
  simp only [ternary, add_apply, smul_apply, proj_apply, smul_eq_mul]
  ring

@[simp]
theorem ternary_zero : ternary (0 : Fin 6 → R) = 0 := by
  ext v
  simp

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- A quadratic form on `R³` in terms of its values and polar values on the standard basis. -/
theorem apply_fin_three (Q : QuadraticForm R (Fin 3 → R)) (v : Fin 3 → R) :
    Q v = v 0 ^ 2 * Q (Pi.single 0 1) + v 1 ^ 2 * Q (Pi.single 1 1)
      + v 2 ^ 2 * Q (Pi.single 2 1)
      + v 0 * v 1 * polar Q (Pi.single 0 1) (Pi.single 1 1)
      + v 0 * v 2 * polar Q (Pi.single 0 1) (Pi.single 2 1)
      + v 1 * v 2 * polar Q (Pi.single 1 1) (Pi.single 2 1) := by
  rw [← eval_toMvPolynomial, toMvPolynomial_def, Finset.sum_sym2_filter_not_isDiag,
    show {i ∈ (Finset.univ : Finset (Fin 3)).offDiag | i.1 < i.2} = {(0, 1), (0, 2), (1, 2)} by
      decide]
  simp only [map_add, map_sum, Fin.sum_univ_three, Sym2.lift_mk, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, map_pow]
  norm_num
  ring

/-- The coefficient vector of a quadratic form `Q` on `R³`: the values of `Q` at the standard
basis vectors, then the values of its polar form at the pairs `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
def coeffsFinThree (Q : QuadraticForm R (Fin 3 → R)) : Fin 6 → R :=
  ![Q (Pi.single 0 1), Q (Pi.single 1 1), Q (Pi.single 2 1),
    polar Q (Pi.single 0 1) (Pi.single 1 1), polar Q (Pi.single 0 1) (Pi.single 2 1),
    polar Q (Pi.single 1 1) (Pi.single 2 1)]

theorem ternary_coeffsFinThree (Q : QuadraticForm R (Fin 3 → R)) :
    ternary (coeffsFinThree Q) = Q := by
  ext v
  rw [ternary_apply, apply_fin_three Q v]
  simp only [coeffsFinThree, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- A quadratic form on `R³` has one coefficient vector: the six monomials
`x², y², z², xy, xz, yz` are linearly independent as functions on `R³`. -/
theorem ternary_injective : Function.Injective (ternary : (Fin 6 → R) → QuadraticForm R _) := by
  intro c d h
  have e (v : Fin 3 → R) : ternary c v = ternary d v := by rw [h]
  have e0 := e ![1, 0, 0]
  have e1 := e ![0, 1, 0]
  have e2 := e ![0, 0, 1]
  have e3 := e ![1, 1, 0]
  have e4 := e ![1, 0, 1]
  have e5 := e ![0, 1, 1]
  simp only [ternary_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one,
    mul_zero, add_zero, zero_add] at e0 e1 e2 e3 e4 e5
  have h3 : c 3 = d 3 := by linear_combination e3 - e0 - e1
  have h4 : c 4 = d 4 := by linear_combination e4 - e0 - e2
  have h5 : c 5 = d 5 := by linear_combination e5 - e1 - e2
  ext k
  fin_cases k
  exacts [e0, e1, e2, h3, h4, h5]

end CommRing

end QuadraticMap
