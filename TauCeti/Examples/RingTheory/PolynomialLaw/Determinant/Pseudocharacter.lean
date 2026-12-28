/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.PolynomialLaw.Determinant.OfPseudocharacter
import TauCeti.RingTheory.PolynomialLaw.Determinant.Pseudocharacter
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Examples: the trace of a determinant is a pseudocharacter

* The matrix trace on `Mₙ(A)` is an `n`-dimensional pseudocharacter over any commutative ring
  `A`: it is the trace of the determinant of the identity representation.
* Over `𝔽₂`, the trace on `M₂(𝔽₂)` therefore satisfies the `S₃` identity, although `2! = 0`
  there.
* In degree two the multilinear Amitsur formula reads off `Tr(r₀) Tr(r₁) − Tr(r₀ r₁)` as the
  coefficient of `X₀ X₁` in `D(1 + X₀ r₀ + X₁ r₁)`.
* Over a `ℚ`-algebra every pseudocharacter is the trace of a unique determinant, in all dimensions.
* If `2` is invertible, the determinant of a two-dimensional pseudocharacter `T` is
  `(T(x)² - T(x²)) / 2`.
-/

open TauCeti Determinant

-- The matrix trace is an `n`-dimensional pseudocharacter, with no hypothesis on `A`.
example {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n] :
    IsPseudocharacter (Matrix.traceLinearMap n A A) (Fintype.card n) := by
  convert (algHomDet (AlgHom.id A (Matrix n n A))).isPseudocharacter_trace using 1
  ext x
  simp

-- In characteristic two the `S₃` identity still holds for the trace on `M₂(𝔽₂)`.
example (x : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    cycleSum (algHomDet (AlgHom.id (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)))).trace x = 0 :=
  (isPseudocharacter_trace _).cycleSum_eq_zero x

-- The two-variable case of the multilinear Amitsur formula.
example {A R : Type*} [CommRing A] [Semiring R] [Algebra A R] {d : ℕ} (D : Determinant A R d)
    (r : Fin 2 → R) :
    (Algebra.TensorProduct.rid A A (MvPolynomial (Fin 2) A)
      (D.toLaw.toFun (MvPolynomial (Fin 2) A)
        (1 + ∑ i, MvPolynomial.X i ⊗ₜ[A] r i))).coeff (∑ i, Finsupp.single i 1) =
      D.trace (r 0) * D.trace (r 1) - D.trace (r 0 * r 1) := by
  rw [coeff_rid_toFun_one_add_sum_X_tmul, cycleSum_fin_two]

-- Over a `ℚ`-algebra there is no condition on the dimension.
example {A R : Type*} [CommRing A] [Algebra ℚ A] [Semiring R] [Algebra A R] {d : ℕ}
    {T : R →ₗ[A] A} (hT : IsPseudocharacter T d) : ∃! D : Determinant A R d, D.trace = T :=
  exists_unique_trace_eq_of_isUnit
    (by simpa using (Nat.cast_ne_zero.mpr d.factorial_ne_zero).isUnit.map (algebraMap ℚ A)) hT

-- The determinant of a two-dimensional pseudocharacter.
example {A R : Type*} [CommRing A] [Semiring R] [Algebra A R] {T : R →ₗ[A] A}
    (hT : IsPseudocharacter T 2) (h2 : IsUnit (2 : A)) (x : R) :
    2 * hT.toDeterminant (by simpa using h2) x = T x ^ 2 - T (x ^ 2) := by
  have h := (hT.toDeterminant (by simpa using h2)).factorial_mul_charCoeff 2 x
  rw [charCoeff_dim, IsPseudocharacter.trace_toDeterminant, cycleSum_fin_two] at h
  simpa [pow_two] using h
