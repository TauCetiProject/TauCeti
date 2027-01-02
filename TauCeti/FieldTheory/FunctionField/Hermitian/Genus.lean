/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Radical.Infinity
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# The genus of a Hermitian function field

For Hermitian coordinates `y ^ q + y = x ^ (q + 1)` with `q > 1`, the projection to `y` is the
radical extension `x ^ (q + 1) = y ^ q + y` of `K(y)`, whose degree `q + 1` is prime to the degree
`q` of the radicand. So the place at infinity of `K(y)` is totally ramified, with a single rational
place `P_∞` above it, and the exact constant field is `K` in every characteristic. The poles of
`x` are poles of `y`, so they lie over infinity: `x` has exactly one pole, the rational place
`P_∞`, and `x` and `y` have pole orders `q` and `q + 1` there.

When moreover `q = 0` in the constant field, the projection to `y` is a tame radical extension,
its radicand `T ^ q + T` is squarefree, its zeros and its pole at infinity are totally ramified,
and the genus is `q(q - 1)/2`. For `y ^ 3 + y = x ^ 4` in characteristic `3` the genus is `3`.

## Main results

* `TauCeti.IsHermitianCoordinates.isIntegrallyClosedIn`: `K` is the exact constant field.
* `TauCeti.IsHermitianCoordinates.existsUnique_ord_x_neg`: `x` has exactly one pole.
* `TauCeti.IsHermitianCoordinates.degree_eq_one_of_ord_x_neg`,
  `TauCeti.IsHermitianCoordinates.ord_y_eq_of_ord_x_neg` and
  `TauCeti.IsHermitianCoordinates.ord_x_eq_of_ord_x_neg`: the pole of `x` is rational, and `y` and
  `x` have orders `-(q + 1)` and `-q` there.
* `TauCeti.IsHermitianCoordinates.ord_x_nonneg_of_ne` and
  `TauCeti.IsHermitianCoordinates.ord_y_nonneg_of_ne`: `x` and `y` are regular away from the pole
  of `x`.
* `TauCeti.IsHermitianCoordinates.two_mul_genus_eq`: `2g = q(q - 1)` when `q = 0` in `K`.
* `TauCeti.IsHermitianCoordinates.genus_eq_three`: `y ^ 3 + y = x ^ 4` in characteristic `3` has
  genus `3`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4 and Proposition 3.7.3.
-/

public section

open Polynomial
open TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace TauCeti.IsHermitianCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {q : ℕ} {x y : F} (h : IsHermitianCoordinates K q x y)
include h

omit h in
private theorem radicand_degree (hq : 1 < q) : (X ^ q + X : K[X]).natDegree = q := by
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  simpa using hq

omit h in
private theorem radicand_squarefree (hchar : (q : K) = 0) : Squarefree (X ^ q + X : K[X]) := by
  simpa using
    (separable_C_mul_X_pow_add_C_mul_X_add_C (1 : K) 1 0 hchar isUnit_one).squarefree

section RationalBase

variable (hq : 1 < q)

private theorem rational_equation :
    let := ratFuncAlgebraOfTranscendental h.transcendental_y
    x ^ (q + 1) = algebraMap (RatFunc K) F
      (algebraMap K[X] (RatFunc K) (X ^ q + X)) := by
  let := ratFuncAlgebraOfTranscendental h.transcendental_y
  simpa [map_add, map_pow, RatFunc.algebraMap_X] using h.equation.symm

/-- A Hermitian equation with `q > 1` acquires no new constants, in every characteristic. -/
theorem isIntegrallyClosedIn (hq : 1 < q) : IsIntegrallyClosedIn K F := by
  let := ratFuncAlgebraOfTranscendental h.transcendental_y
  let := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_y
  exact isIntegrallyClosedIn_of_pow_eq_of_coprime (by rw [radicand_degree hq]; simp)
    (adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_y h.adjoin_eq_top)
    h.rational_equation

/-- At a pole `P` of `x`: `P` is rational, `ord_P x = -q`, and `P` is the only pole of `x`. A
pole of `x` is a pole of `y`, the image of the variable of `K(y)`, so it lies over the place at
infinity of `K(y)`; that place is totally ramified, with a unique place above it, which is
rational. -/
private theorem degree_eq_one_and_ord_x_eq_and_unique (hq : 1 < q) {P : Place K F}
    (hP : P.ord x < 0) :
    P.degree = 1 ∧ P.ord x = -q ∧ ∀ Q : Place K F, Q.ord x < 0 → Q = P := by
  let := ratFuncAlgebraOfTranscendental h.transcendental_y
  let := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_y
  have hc : (q + 1).Coprime (X ^ q + X : K[X]).natDegree := by rw [radicand_degree hq]; simp
  have hgen := adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_y h.adjoin_eq_top
  have := finiteDimensional_ratFunc_of_pow_eq_of_coprime hc hgen h.rational_equation
  obtain ⟨P₀, -, hdeg, huniq⟩ :=
    Place.existsUnique_restrict_eq_infty_of_pow_eq_of_coprime hc hgen h.rational_equation
  have hinfty (Q : Place K F) (hQ : Q.ord x < 0) : Q.restrict K (RatFunc K) = Place.infty K := by
    by_contra hne
    have hX := (Place.algebraMap_X_mem_integers_iff Q).mpr hne
    rw [algebraMap_ratFuncAlgebraOfTranscendental_X, Q.mem_integers_iff_ord_nonneg] at hX
    nlinarith [h.mul_ord_y_eq hq hQ]
  have hPP₀ : P = P₀ := huniq P (hinfty P hP)
  refine ⟨hPP₀ ▸ hdeg, ?_, fun Q hQ ↦ (huniq Q (hinfty Q hQ)).trans hPP₀.symm⟩
  -- `P` is totally ramified over infinity, where the radicand `y ^ q + y` has order `-q`.
  have hx := Place.ord_eq_of_pow_eq_of_gcd_ord_eq_one K (RatFunc K) (P' := P)
    (finrank_ratFunc_eq_of_pow_eq_of_coprime hc hgen h.rational_equation) h.rational_equation
    (by omega) (by rw [hinfty P hP]; exact Place.gcd_ord_infty_algebraMap_eq_one_of_coprime hc)
  rwa [hinfty P hP, Place.ord_infty_algebraMap, radicand_degree hq] at hx

/-- **The pole of `x` is unique**: Hermitian coordinates `y ^ q + y = x ^ (q + 1)` with `q > 1`
have exactly one place at which `x` has a pole. -/
theorem existsUnique_ord_x_neg (hq : 1 < q) : ∃! P : Place K F, P.ord x < 0 := by
  obtain ⟨P, hP⟩ := Place.exists_ord_neg h.isFunctionField h.transcendental_x
  exact ⟨P, hP, (h.degree_eq_one_and_ord_x_eq_and_unique hq hP).2.2⟩

/-- **The pole of `x` is rational**: for Hermitian coordinates with `q > 1`, the place at which `x`
has its pole has degree one. -/
theorem degree_eq_one_of_ord_x_neg (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0) : P.degree = 1 :=
  (h.degree_eq_one_and_ord_x_eq_and_unique hq hP).1

/-- **The pole order of `x`**: for Hermitian coordinates with `q > 1`, `x` has a pole of order `q`
at its pole. -/
theorem ord_x_eq_of_ord_x_neg (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0) :
    P.ord x = -q :=
  (h.degree_eq_one_and_ord_x_eq_and_unique hq hP).2.1

/-- **The pole order of `y`**: for Hermitian coordinates with `q > 1`, `y` has a pole of order
`q + 1` at the pole of `x`. -/
theorem ord_y_eq_of_ord_x_neg (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0) :
    P.ord y = -(q + 1) := by
  have hy := h.mul_ord_y_eq hq hP
  rw [h.ord_x_eq_of_ord_x_neg hq hP] at hy
  exact mul_left_cancel₀ (by omega : (q : ℤ) ≠ 0) (by linear_combination hy)

/-- **`x` is regular away from its pole**: for Hermitian coordinates with `q > 1`, `x` has no pole
at any place other than the pole `P` of `x`. -/
theorem ord_x_nonneg_of_ne (hq : 1 < q) {P Q : Place K F} (hP : P.ord x < 0) (hQ : Q ≠ P) :
    0 ≤ Q.ord x :=
  not_lt.mp fun hlt ↦ hQ ((h.existsUnique_ord_x_neg hq).unique hlt hP)

/-- **`y` is regular away from the pole of `x`**: for Hermitian coordinates with `q > 1`, `y` has
no pole at any place other than the pole `P` of `x`. -/
theorem ord_y_nonneg_of_ne (hq : 1 < q) {P Q : Place K F} (hP : P.ord x < 0) (hQ : Q ≠ P) :
    0 ≤ Q.ord y :=
  h.ord_y_nonneg_of_ord_x_nonneg hq (h.ord_x_nonneg_of_ne hq hP hQ)

end RationalBase

/-- **The Hermitian genus formula**: `2g = q(q - 1)` when `q > 1` and `q = 0` in `K`. -/
theorem two_mul_genus_eq (hq : 1 < q) (hchar : (q : K) = 0) :
    2 * genus K F = q * (q - 1) := by
  let := ratFuncAlgebraOfTranscendental h.transcendental_y
  let := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_y
  have hg := two_mul_genus_eq_of_pow_eq_of_coprime
    (adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_y h.adjoin_eq_top)
    h.rational_equation (by simp [hchar]) (radicand_squarefree hchar)
    (by rw [radicand_degree hq]; simp)
  rw [radicand_degree hq] at hg
  have hg' : (2 * genus K F : ℤ) = (q : ℤ) * (q - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast at hg
    linear_combination hg
  exact_mod_cast hg'

/-- A Hermitian function field with parameter at least three has genus at least two. -/
theorem two_le_genus (hq : 3 ≤ q) (hchar : (q : K) = 0) : 2 ≤ genus K F := by
  have hg := h.two_mul_genus_eq (by omega) hchar
  have hq1 := Nat.sub_add_cancel (by omega : 1 ≤ q)
  nlinarith

omit h in
/-- **The Hermitian curve `y ^ 3 + y = x ^ 4` in characteristic `3`** has genus `3`. -/
theorem genus_eq_three (h : IsHermitianCoordinates K 3 x y) (hchar : (3 : K) = 0) :
    genus K F = 3 := by
  have := h.two_mul_genus_eq (by norm_num) (by exact_mod_cast hchar)
  omega

end TauCeti.IsHermitianCoordinates
