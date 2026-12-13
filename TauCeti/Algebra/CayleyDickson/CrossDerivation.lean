/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Derivations preserve the cross product

A bundled derivation from `derivationLieAlgebra` preserves the cross product.
This is an immediate corollary of `TauCeti.CayleyDickson.leibniz_cross`.

## Reference

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, §3.1,
  eq. (3.1) (the Leibniz rule for derivations of nonassociative algebras).
-/

open scoped Quaternion

public section

namespace TauCeti.CayleyDickson

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A **bundled derivation** preserves the cross product. -/
@[simp]
theorem leibniz_cross_derivation (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))
    (x y : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) (cross x y) =
      cross ((D : Module.End R (CayleyDickson ℍ[R])) x) y +
        cross x ((D : Module.End R (CayleyDickson ℍ[R])) y) :=
  leibniz_cross
    (D : Module.End R (CayleyDickson ℍ[R]))
    (derivationLieAlgebra.leibniz D) x y

end TauCeti.CayleyDickson
