/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient

/-!
# Endomorphisms up to isogeny over the rationals in dimension one

A one-dimensional abelian variety over the rationals is simple, so its endomorphism algebra up
to isogeny is a division algebra. Its action on the tangent space at the identity forces its
dimension over the rationals to divide one. Thus this algebra consists precisely of the scalars.
This also applies to elliptic curves with geometric complex multiplication.

## References

* K. A. Ribet, *Abelian varieties over ℚ and modular forms*, §2.
-/

public section

namespace TauCeti.AlgebraicGeometry.AbelianVariety

/-- The endomorphism algebra up to isogeny of a one-dimensional abelian variety over `ℚ`
has dimension one over `ℚ`. -/
theorem finrank_end0_of_dim_eq_one (A : AbelianVariety ℚ) (hA : A.dim = 1) :
    Module.finrank ℚ (End0 A) = 1 := by
  have : Nontrivial (End0 A) := nontrivial_end0 (A := A) (fun h ↦ one_ne_zero (hA.symm.trans h))
  let : DivisionRing (End0 A) := (isSimple_of_dim_eq_one hA).divisionRingEnd0
  apply Nat.dvd_one.mp
  have h := finrank_dvd_finrank_tangentSpace A (AlgHom.id ℚ (End0 A))
  have hdim : Module.finrank ℚ A.TangentSpace = 1 := by
    exact_mod_cast (finrank_tangentSpace_eq_dim A).trans hA
  rwa [hdim] at h

end TauCeti.AlgebraicGeometry.AbelianVariety
