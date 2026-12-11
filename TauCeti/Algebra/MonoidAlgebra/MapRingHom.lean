/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Coefficient maps of additive monoid algebras and scalars

The coefficient map `AddMonoidAlgebra.mapRingHom M ψ : R[M] →+* S[M]` induced by a ring
homomorphism `ψ : R →+* S` of commutative semirings is semilinear along `ψ`: it sends
`r • p` to `ψ r • mapRingHom M ψ p`.
-/

public section

namespace AddMonoidAlgebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [AddMonoid M]

/-- The coefficient map of an additive monoid algebra is semilinear along the coefficient ring
homomorphism. -/
theorem mapRingHom_smul (ψ : R →+* S) (r : R) (p : AddMonoidAlgebra R M) :
    mapRingHom M ψ (r • p) = ψ r • mapRingHom M ψ p := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← RingHom.comp_apply (mapRingHom M ψ),
    mapRingHom_comp_algebraMap, RingHom.comp_apply]

end AddMonoidAlgebra
