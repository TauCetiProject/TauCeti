/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Algebra homomorphisms on polynomial rings

An `R[X]`-algebra map is determined over `R` by the image of `X`. Conversely, an `R`-algebra map
between `R[X]`-algebras (forming towers `R → R[X] → A`) that fixes the image of `X` is already an
`R[X]`-algebra map (`AlgHom.toPolynomialAlgHom`).

An algebra map sending `x` to a scalar `c` sends every polynomial `P(x)` to the scalar `P(c)`
(`AlgHom.map_aeval_eq_algebraMap_eval`).

A polynomial belongs to the range of `Polynomial.mapAlgHom f` if and only if each of its
coefficients lies in the range of `f` (`Polynomial.mem_mapAlgHom_range`).
-/

public section

open Polynomial

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R[X] A]
  [Algebra R[X] B] [Algebra R A] [Algebra R B] [IsScalarTower R R[X] A] [IsScalarTower R R[X] B]

/-- An `R`-algebra map between `R[X]`-algebras that fixes the image of `X` is an
`R[X]`-algebra map. -/
def toPolynomialAlgHom (φ : A →ₐ[R] B)
    (h : φ (algebraMap R[X] A X) = algebraMap R[X] B X) : A →ₐ[R[X]] B where
  toRingHom := φ.toRingHom
  commutes' p := by
    have : φ.comp (IsScalarTower.toAlgHom R R[X] A) = IsScalarTower.toAlgHom R R[X] B :=
      Polynomial.algHom_ext h
    exact congr($this p)

@[simp]
theorem toPolynomialAlgHom_apply (φ : A →ₐ[R] B)
    (h : φ (algebraMap R[X] A X) = algebraMap R[X] B X) (a : A) :
    φ.toPolynomialAlgHom h a = φ a := by
  rfl

@[simp]
theorem restrictScalars_toPolynomialAlgHom (φ : A →ₐ[R] B)
    (h : φ (algebraMap R[X] A X) = algebraMap R[X] B X) :
    (φ.toPolynomialAlgHom h).restrictScalars R = φ :=
  AlgHom.ext (toPolynomialAlgHom_apply φ h)

end AlgHom

namespace AlgHom

/-- An `S`-algebra map `f` sending `x` to the scalar `c : R` sends `P(x)` to the scalar `P(c)`, for
every polynomial `P` over `R`. -/
theorem map_aeval_eq_algebraMap_eval {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [Semiring A] [Semiring B] [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S A]
    [Algebra S B] [IsScalarTower R S A] [IsScalarTower R S B] (f : A →ₐ[S] B) {x : A} {c : R}
    (hx : f x = algebraMap R B c) (P : R[X]) : f (aeval x P) = algebraMap R B (P.eval c) := by
  rw [← f.restrictScalars_apply R, ← aeval_algHom_apply, f.restrictScalars_apply R, hx,
    aeval_algebraMap_apply_eq_algebraMap_eval]

end AlgHom

namespace Polynomial

/-- A polynomial over `B` lies in the range of `Polynomial.mapAlgHom f` if and only if each of its
coefficients lies in the range of `f`. -/
theorem mem_mapAlgHom_range {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] {f : A →ₐ[R] B} (p : B[X]) :
    p ∈ (Polynomial.mapAlgHom f).range ↔ ∀ n, p.coeff n ∈ f.range := by
  simpa only [AlgHom.mem_range, RingHom.mem_rangeS, Polynomial.coe_mapAlgHom,
    Polynomial.coe_mapRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    Polynomial.mem_map_rangeS f.toRingHom (p := p)

end Polynomial
