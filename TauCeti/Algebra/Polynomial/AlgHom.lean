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

A polynomial belongs to the range of `Polynomial.mapAlgHom f` if and only if each of its
coefficients lies in the range of `f` (`Polynomial.mem_mapAlgHom_range`).
-/

public section

open Polynomial

namespace AlgHom

/-- If a polynomial is not a scalar times an `n`-th power after extending its coefficients
to `Ω`, it has no such decomposition in any algebra mapping to `Ω` over its base. -/
theorem map_ne_C_mul_pow_of_map_ne {F E Ω : Type*}
    [CommSemiring F] [Semiring E] [Semiring Ω]
    [Algebra F E] [Algebra F Ω] (ι : E →ₐ[F] Ω) {f : F[X]} {n : ℕ}
    (hf : ∀ (b : Ω) (h : Ω[X]), f.map (algebraMap F Ω) ≠ C b * h ^ n)
    (b : E) (h : E[X]) : f.map (algebraMap F E) ≠ C b * h ^ n := by
  intro he
  apply hf (ι.toRingHom b) (h.map ι.toRingHom)
  have hmap := congrArg (Polynomial.map ι.toRingHom) he
  have hι : ι.toRingHom.comp (algebraMap F E) = algebraMap F Ω := RingHom.ext ι.commutes
  simpa only [map_map, hι, Polynomial.map_mul, map_C, Polynomial.map_pow] using hmap

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R[X] A]
  [Algebra R[X] B] [Algebra R A] [Algebra R B] [IsScalarTower R R[X] A] [IsScalarTower R R[X] B]

/-- An `R`-algebra map between `R[X]`-algebras that fixes the image of `X` is an
`R[X]`-algebra map. -/
def toPolynomialAlgHom (φ : A →ₐ[R] B)
    (h : φ (algebraMap R[X] A X) = algebraMap R[X] B X) : A →ₐ[R[X]] B where
  __ := φ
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
