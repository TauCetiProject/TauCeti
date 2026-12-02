/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.RepresentationTheory.OfMulAction.Trace

/-!
# Frobenius trace on a finite étale scheme

`TauCeti.FiniteEtaleScheme.trace_frobenius_eq_card_fixedPoints` applies
`Representation.trace_ofMulAction` to the Galois action on the geometric fibre.
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

namespace TauCeti.FiniteEtaleScheme

universe u

variable {K Ω : Type u} [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω] [Algebra.IsAlgebraic K Ω]

/-- For a finite étale scheme over a finite field, the trace of a power of geometric Frobenius on
the permutation module of its geometric points equals its fixed-point count in the coefficient
semiring. Geometric Frobenius is the inverse of `FiniteField.frobeniusAlgEquivOfAlgebraic`. -/
theorem trace_frobenius_eq_card_fixedPoints (X : FiniteEtaleScheme (Spec (.of K)))
    (R : Type*) [CommSemiring R] (r : ℕ) :
    LinearMap.trace R _
      (Representation.ofMulAction R Gal(Ω/K) ((fiber (Spec.algebraMap K Ω)).obj X)
        (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω ^ r)⁻¹) =
      (Nat.card {x : (fiber (Spec.algebraMap K Ω)).obj X //
        (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω ^ r)⁻¹ • x = x} : R) :=
  Representation.trace_ofMulAction R _

end TauCeti.FiniteEtaleScheme
