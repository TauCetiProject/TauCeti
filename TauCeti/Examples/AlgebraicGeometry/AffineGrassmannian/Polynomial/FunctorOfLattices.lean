/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Polynomial.FunctorOfLattices

/-!
# Checks for the polynomial Beilinson–Drinfeld Grassmannian of `GL_n`

For `P = 1` the functor of lattices is a point. For `P = X - π`, the lattice `(X - π) ^ m A[X]` of
rank one specializes, along a coefficient map killing `π`, to the lattice `X ^ m B[X]`; for `m = 0`
it is the standard lattice.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Matrix Polynomial

namespace TauCeti.AffineGrassmannian.PolynomialLatticeExamples

variable {R : Type u} [CommRing R]

instance (π : R) : Fact (X - C π).Monic := ⟨monic_X_sub_C π⟩

/-- For `P = 1` the functor of lattices takes one-point values. -/
example [Fact (1 : R[X]).Monic] (n : ℕ) (A : CommAlgCat.{u} R) :
    Nonempty (Unique ((polynomialLatticeFunctor (1 : R[X]) n).obj A)) :=
  have := subsingleton_polynomialLattice_of_eq_one n (rfl : (1 : R[X]) = 1) A
  ⟨uniqueOfSubsingleton (.standard A[X] _ (Fin n))⟩

/-- A coefficient map killing `π` sends the rank-one lattice `(X - π) ^ m A[X]` to `X ^ m B[X]`. -/
example (π : R) (m : ℕ) {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (hπ : algebraMap R B π = 0)
    (u : (AwayRing (X - C π) A)ˣ) (hu : u.val = algebraMap A[X] _ (X - C (algebraMap R A π)))
    (v : (AwayRing (X - C π) B)ˣ) (hv : v.val = algebraMap B[X] _ X) :
    polynomialLatticeMap φ (GeneralLinearGroup.scalar (Fin 1) (u ^ m) •
        .standard A[X] (AwayRing (X - C π) A) (Fin 1)) =
      GeneralLinearGroup.scalar (Fin 1) (v ^ m) •
        .standard B[X] (AwayRing (X - C π) B) (Fin 1) := by
  let f := awayPolynomialMap (X - C π) φ
  have huv : Units.map (f : _ →* _) u = v := Units.ext <| by simp [f, hu, hv, hπ]
  have hscalar (w : (AwayRing (X - C π) A)ˣ) :
      GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin 1) w) =
        GeneralLinearGroup.scalar (Fin 1) (Units.map (f : _ →* _) w) := by
    ext i j
    simp [Subsingleton.elim i j]
  rw [polynomialLatticeMap_GL_smul, polynomialLatticeMap_standard, hscalar, map_pow, huv]

end TauCeti.AffineGrassmannian.PolynomialLatticeExamples
