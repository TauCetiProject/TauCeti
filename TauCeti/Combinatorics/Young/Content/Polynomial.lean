/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Combinatorics.Young.HookLength.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The content polynomial of a Young diagram

The *content polynomial* of a Young diagram `μ` is the product `∏_{(i, j) ∈ μ} (X + (j - i))` in
`ℤ[X]`, where `j - i` is the content `YoungDiagram.cellContent` of the cell `(i, j)`. It is monic of
degree `|μ|`, and its roots, counted with multiplicity, are the negatives of the contents of the
cells of `μ`. At a natural number `n` its value is the product of the numbers `n + j - i` over the
cells, and here the subtraction can be taken in the natural numbers: if some `n + j - i` is
negative, then `μ` has more than `n` rows, and the cell `(n, 0)` contributes a factor `0` to both
products (`YoungDiagram.natCast_prod_cells_add_sub`).

Dividing by the product of the hook lengths gives the *hook-content polynomial* of `μ`, with
rational coefficients. Its value at `n` is the number of semistandard tableaux of shape `μ` with
entries below `n`, which is the value at `(1, …, 1)` of the Schur polynomial in `n` variables
(`TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT`); the equality with that value is proved in
`TauCeti/RingTheory/MvPolynomial/Symmetric/Schur/HookContent.lean`.

## Main definitions

* `YoungDiagram.contentPolynomial`: the content polynomial, in `ℤ[X]`.
* `YoungDiagram.hookContentPolynomial`: the content polynomial divided by the product of the hook
  lengths, in `ℚ[X]`.

## Main results

* `YoungDiagram.natDegree_contentPolynomial`, `YoungDiagram.natDegree_hookContentPolynomial`: both
  polynomials have degree `|μ|`.
* `YoungDiagram.roots_contentPolynomial`, `YoungDiagram.roots_hookContentPolynomial`: the roots of
  both, with multiplicity, are the negatives of the contents.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 1, Example 11, for the content polynomial, and Section 3, Example 4, for its quotient by
  the product of the hook lengths.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Corollary 7.21.4, where the quotient is a
  polynomial in `n` with only integer zeros. The hook-content polynomial is the one in the
  formalization of that corollary,
  `EnumerativeCombinatorics.exists_polynomial_evalOnes_schurFun_zeros_int`, by C. Defant
  (AxiomProver), in `EnumerativeCombinatorics/PlanePartition/HookContent.lean` of the repository
  AxiomMath/EnumerativeCombinatorics, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Finset Polynomial

namespace YoungDiagram

variable (μ : YoungDiagram)

/-! ### The content polynomial -/

/-- The **content polynomial** of a Young diagram: the product of `X + (j - i)` over its cells
`(i, j)`. -/
noncomputable def contentPolynomial : ℤ[X] :=
  ∏ c ∈ μ.cells, (X + C (cellContent c))

/-- The defining formula of `YoungDiagram.contentPolynomial`. -/
theorem contentPolynomial_def : μ.contentPolynomial = ∏ c ∈ μ.cells, (X + C (cellContent c)) :=
  (rfl)

/-- The empty diagram has content polynomial `1`. -/
@[simp]
theorem contentPolynomial_bot : (⊥ : YoungDiagram).contentPolynomial = 1 := by
  simp [contentPolynomial_def]

/-- The content polynomial over a ring `R`: the product of `X + (j - i)` over the cells `(i, j)`,
with the contents read in `R`. -/
theorem map_contentPolynomial (R : Type*) [CommRing R] :
    μ.contentPolynomial.map (Int.castRingHom R) = ∏ c ∈ μ.cells, (X + C (cellContent c : R)) := by
  simp [contentPolynomial_def, Polynomial.map_prod]

/-- The value of the content polynomial at an element `x` of a commutative ring is the product of
`x + (j - i)` over the cells `(i, j)`. -/
@[simp]
theorem aeval_contentPolynomial {A : Type*} [CommRing A] (x : A) :
    aeval x μ.contentPolynomial = ∏ c ∈ μ.cells, (x + cellContent c) := by
  simp [contentPolynomial_def]

/-- The value of the content polynomial at an integer `x` is the product of `x + (j - i)` over the
cells `(i, j)`. -/
@[simp]
theorem eval_contentPolynomial (x : ℤ) :
    μ.contentPolynomial.eval x = ∏ c ∈ μ.cells, (x + cellContent c) := by
  simp only [← coe_aeval_eq_eval, aeval_contentPolynomial, Int.cast_id]

/-- The content polynomial is monic. -/
theorem monic_contentPolynomial : μ.contentPolynomial.Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

/-- The degree of the content polynomial is the number of cells. -/
@[simp]
theorem natDegree_contentPolynomial : μ.contentPolynomial.natDegree = μ.card := by
  rw [contentPolynomial_def, natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, YoungDiagram.card]

/-- The roots of the content polynomial in an integral domain, with multiplicity, are the negatives
of the contents of the cells. -/
theorem roots_map_contentPolynomial (R : Type*) [CommRing R] [IsDomain R] :
    (μ.contentPolynomial.map (Int.castRingHom R)).roots =
      μ.cells.val.map fun c => -(cellContent c : R) := by
  rw [map_contentPolynomial]
  simpa only [C_neg, sub_neg_eq_add] using
    roots_prod_X_sub_C_map μ.cells fun c => -(cellContent c : R)

/-- The roots of the content polynomial, with multiplicity, are the negatives of the contents of
the cells. -/
@[simp]
theorem roots_contentPolynomial :
    μ.contentPolynomial.roots = μ.cells.val.map fun c => -cellContent c := by
  simpa using μ.roots_map_contentPolynomial ℤ

/-- Transposing the diagram replaces the variable `X` of the content polynomial by `-X`, up to the
sign `(-1)^|μ|`. -/
theorem contentPolynomial_transpose :
    μ.transpose.contentPolynomial = (-1) ^ μ.card * μ.contentPolynomial.comp (-X) := by
  rw [contentPolynomial_def, contentPolynomial_def, Polynomial.prod_comp, YoungDiagram.card,
    ← prod_const, ← prod_mul_distrib]
  simp [add_comm]

/-! ### The hook-content polynomial -/

/-- The **hook-content polynomial** of a Young diagram: its content polynomial divided by the
product of its hook lengths. -/
noncomputable def hookContentPolynomial : ℚ[X] :=
  C (∏ c ∈ μ.cells, (μ.hookLength c : ℚ))⁻¹ * μ.contentPolynomial.map (Int.castRingHom ℚ)

/-- The defining formula of `YoungDiagram.hookContentPolynomial`. -/
theorem hookContentPolynomial_def :
    μ.hookContentPolynomial =
      C (∏ c ∈ μ.cells, (μ.hookLength c : ℚ))⁻¹ * μ.contentPolynomial.map (Int.castRingHom ℚ) :=
  (rfl)

private theorem prod_hookLength_inv_ne_zero : (∏ c ∈ μ.cells, (μ.hookLength c : ℚ))⁻¹ ≠ 0 :=
  inv_ne_zero (by exact_mod_cast μ.prod_hookLength_pos.ne')

/-- The empty diagram has hook-content polynomial `1`. -/
@[simp]
theorem hookContentPolynomial_bot : (⊥ : YoungDiagram).hookContentPolynomial = 1 := by
  simp [hookContentPolynomial_def]

/-- The value of the hook-content polynomial at an element `x` of a commutative `ℚ`-algebra is the
product of `x + (j - i)` over the cells `(i, j)`, multiplied by the rational number inverse to the
product of the hook lengths. -/
@[simp]
theorem aeval_hookContentPolynomial {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    aeval x μ.hookContentPolynomial =
      (∏ c ∈ μ.cells, (μ.hookLength c : ℚ))⁻¹ • ∏ c ∈ μ.cells, (x + cellContent c) := by
  rw [hookContentPolynomial_def, map_contentPolynomial, map_mul, aeval_C, ← Algebra.smul_def]
  simp

/-- The value of the hook-content polynomial at an element `x` of a field containing `ℚ` is the
product of `x + (j - i)` over the cells `(i, j)`, divided by the product of the hook lengths. -/
theorem aeval_hookContentPolynomial_eq_div {K : Type*} [Field K] [Algebra ℚ K] (x : K) :
    aeval x μ.hookContentPolynomial =
      (∏ c ∈ μ.cells, (x + cellContent c)) / ∏ c ∈ μ.cells, (μ.hookLength c : K) := by
  simp [Algebra.smul_def, div_eq_inv_mul]

/-- The value of the hook-content polynomial at a rational number `x` is the product of
`x + (j - i)` over the cells `(i, j)`, divided by the product of the hook lengths. -/
@[simp]
theorem eval_hookContentPolynomial (x : ℚ) :
    μ.hookContentPolynomial.eval x =
      (∏ c ∈ μ.cells, (x + cellContent c)) / ∏ c ∈ μ.cells, (μ.hookLength c : ℚ) := by
  rw [← coe_aeval_eq_eval, aeval_hookContentPolynomial_eq_div]

/-- The degree of the hook-content polynomial is the number of cells. -/
@[simp]
theorem natDegree_hookContentPolynomial : μ.hookContentPolynomial.natDegree = μ.card := by
  rw [hookContentPolynomial_def, natDegree_C_mul μ.prod_hookLength_inv_ne_zero,
    μ.monic_contentPolynomial.natDegree_map, natDegree_contentPolynomial]

/-- The leading coefficient of the hook-content polynomial is the inverse of the product of the
hook lengths. -/
@[simp]
theorem leadingCoeff_hookContentPolynomial :
    μ.hookContentPolynomial.leadingCoeff = (∏ c ∈ μ.cells, (μ.hookLength c : ℚ))⁻¹ := by
  rw [hookContentPolynomial_def, (μ.monic_contentPolynomial.map _).leadingCoeff_C_mul]

/-- The roots of the hook-content polynomial, with multiplicity, are the negatives of the contents
of the cells. In particular they are all integers. -/
@[simp]
theorem roots_hookContentPolynomial :
    μ.hookContentPolynomial.roots = μ.cells.val.map fun c => -(cellContent c : ℚ) := by
  rw [hookContentPolynomial_def, roots_C_mul _ μ.prod_hookLength_inv_ne_zero,
    roots_map_contentPolynomial]

/-- Transposing the diagram replaces the variable `X` of the hook-content polynomial by `-X`, up to
the sign `(-1)^|μ|`. -/
theorem hookContentPolynomial_transpose :
    μ.transpose.hookContentPolynomial = (-1) ^ μ.card * μ.hookContentPolynomial.comp (-X) := by
  simp only [hookContentPolynomial_def, contentPolynomial_transpose, ← Nat.cast_prod,
    prod_hookLength_transpose, mul_comp, C_comp, Polynomial.map_mul, Polynomial.map_pow,
    map_comp, Polynomial.map_neg, Polynomial.map_one, map_X, mul_left_comm]

end YoungDiagram
