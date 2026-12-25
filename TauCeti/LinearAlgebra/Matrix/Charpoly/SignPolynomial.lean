/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Sign.Defs
public import TauCeti.RingTheory.Polynomial.RootEnumeration
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.MarkedReflection
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Sign polynomials at the characteristic roots of a matrix

For a matrix `y` over a commutative ring `R` and a ring homomorphism `φ : R →+* ℂ`, the complex
roots of the image of the characteristic polynomial of `y` under `φ` are numbered once and for all
by the index type `n` (`Polynomial.rootEnumeration`). For signs `ε : n → SignType`, the *sign
polynomial* `Matrix.signPolynomial φ y ε` is the Lagrange interpolation polynomial of the values
`ε i` at the numbered roots. When the image of the characteristic polynomial is separable, the
roots are distinct and the sign polynomial takes the value `ε i` at the `i`-th root.

## Main definitions

* `Matrix.signPolynomial φ y ε`: the Lagrange interpolation polynomial of the values `ε i` at the
  numbered complex roots of the characteristic polynomial of `y` under `φ`.

## Main results

* `Matrix.eval_signPolynomial_rootEnumeration`: the sign polynomial takes the value `ε i` at the
  `i`-th root when the image of the characteristic polynomial under `φ` is separable.
* `Matrix.degree_signPolynomial_lt`, `Matrix.eq_signPolynomial_of_eval_eq`: under the same
  hypothesis, it is the unique polynomial of degree less than the size of `y` with these values.
* `Matrix.signPolynomial_one`: under the same hypothesis, the sign polynomial of the signs `1`
  is `1`.
* `Matrix.GeneralLinearGroup.aeval_signPolynomial_eq_markedReflection`: the sign polynomial of the
  signs `1` at `j` and `-1` elsewhere gives the marked reflection at `j`.

## Provenance

The interpolation construction follows grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/Adelic/TraceFormula/ChangingSigns.lean`;
the formal proofs here are written independently.
-/

public section

open Polynomial Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The **sign polynomial** of `ε : n → SignType` for a matrix `y` over `R` and a ring
homomorphism `φ : R →+* ℂ`: the Lagrange interpolation polynomial of the values `ε i` at the
complex roots of the characteristic polynomial of `y` under `φ`, in the numbering
`Polynomial.rootEnumeration` of these roots. It takes the value `ε i` at the `i`-th root when these
roots are distinct (`Matrix.eval_signPolynomial_rootEnumeration`). -/
noncomputable def signPolynomial (φ : R →+* ℂ) (y : Matrix n n R) (ε : n → SignType) : ℂ[X] :=
  Lagrange.interpolate univ ((y.charpoly.map φ).rootEnumeration ℂ n) fun i ↦ (ε i : ℂ)

/-- The sign polynomial only depends on the characteristic polynomial of the matrix. -/
theorem signPolynomial_congr {φ : R →+* ℂ} {y y' : Matrix n n R} (h : y.charpoly = y'.charpoly)
    (ε : n → SignType) : signPolynomial φ y ε = signPolynomial φ y' ε := by
  rw [signPolynomial, signPolynomial, h]

/-- If the image of the characteristic polynomial of `y` under `φ` is separable, the sign
polynomial of `ε` takes the value `ε i` at the `i`-th complex root under `φ`. -/
@[simp]
theorem eval_signPolynomial_rootEnumeration {φ : R →+* ℂ} {y : Matrix n n R}
    (hy : (y.charpoly.map φ).Separable) (ε : n → SignType) (i : n) :
    (signPolynomial φ y ε).eval ((y.charpoly.map φ).rootEnumeration ℂ n i) = ε i :=
  Lagrange.eval_interpolate_at_node _
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy).injOn (mem_univ i)

/-- The sign polynomial has degree less than the size of the matrix, when the image of the
characteristic polynomial under `φ` is separable. -/
theorem degree_signPolynomial_lt {φ : R →+* ℂ} {y : Matrix n n R}
    (hy : (y.charpoly.map φ).Separable) (ε : n → SignType) :
    (signPolynomial φ y ε).degree < Fintype.card n :=
  card_univ (α := n) ▸ Lagrange.degree_interpolate_lt _
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy).injOn

/-- **Uniqueness of the sign polynomial.** If the image of the characteristic polynomial of `y`
under `φ` is separable, a complex polynomial of degree less than the size of `y` taking the value
`ε i` at the `i`-th root is the sign polynomial of `ε`. -/
theorem eq_signPolynomial_of_eval_eq {φ : R →+* ℂ} {y : Matrix n n R}
    (hy : (y.charpoly.map φ).Separable) {ε : n → SignType} {p : ℂ[X]}
    (hp : p.degree < Fintype.card n)
    (hev : ∀ i, p.eval ((y.charpoly.map φ).rootEnumeration ℂ n i) = ε i) :
    p = signPolynomial φ y ε :=
  Lagrange.eq_interpolate_of_eval_eq _
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy).injOn
    (card_univ (α := n) ▸ hp) fun i _ ↦ hev i

/-- When the image of the characteristic polynomial under `φ` is separable, the sign polynomial of
the signs `1` is the constant polynomial `1`. -/
@[simp]
theorem signPolynomial_one [Nonempty n] {φ : R →+* ℂ} {y : Matrix n n R}
    (hy : (y.charpoly.map φ).Separable) : signPolynomial φ y 1 = 1 := by
  simpa [signPolynomial] using Lagrange.interpolate_one
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy).injOn univ_nonempty

/-- The sign polynomial of the signs `1` at `j` and `-1` elsewhere, evaluated at `φ(y)`, is the
marked reflection of `y` at `j`. -/
theorem GeneralLinearGroup.aeval_signPolynomial_eq_markedReflection (y : GL n R) (φ : R →+* ℂ)
    (j : n) :
    aeval ((y : Matrix n n R).map φ)
      (signPolynomial φ (y : Matrix n n R) fun i ↦ if i = j then 1 else -1) =
      GeneralLinearGroup.markedReflection y φ j := by
  rw [GeneralLinearGroup.markedReflection_def, eigenlineReflection_def, signPolynomial]
  congr 2
  ext i
  split_ifs <;> simp

end Matrix
