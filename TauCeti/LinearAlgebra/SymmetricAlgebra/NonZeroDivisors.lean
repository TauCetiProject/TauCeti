/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Regularity of differences of basis generators

The difference of two distinct basis vectors gives a nonzerodivisor in the symmetric algebra
over any commutative ring. The polynomial presentation sends it to the difference of two
variables, whose regularity follows by viewing it as a monic polynomial in one variable.
This supplies regular denominators for divided-difference operators without a domain assumption.
-/

public section

namespace Module.Basis

/-- The difference of two distinct basis vectors is regular in the symmetric algebra over any
commutative coefficient ring. -/
theorem isRegular_ι_sub {R M σ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis σ R M) {i j : σ} (h : i ≠ j) :
    IsRegular (SymmetricAlgebra.ι R M (b i - b j)) := by
  suffices hreg : IsLeftRegular (SymmetricAlgebra.ι R M (b i - b j)) from
    ⟨hreg, hreg.right_of_commute (Commute.all _)⟩
  let e := SymmetricAlgebra.equivMvPolynomial b
  intro p q hpq
  apply e.injective
  apply (TauCeti.isRegular_X_sub_X (R := R) h).left
  simpa only [map_mul, map_sub, SymmetricAlgebra.equivMvPolynomial_ι_apply, e] using
    congrArg e hpq

end Module.Basis
