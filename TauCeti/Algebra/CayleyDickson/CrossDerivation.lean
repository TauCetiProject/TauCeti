/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Algebra.CayleyDickson.Quaternion
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Derivations of the octonions preserve the cross product

A derivation `D` of an algebra satisfies `D(x * y) = D(x) * y + x * D(y)` by definition.
The cross product on `CayleyDickson ℍ[R]` is defined as `x × y = ⅟2 • (x * y - y * x)`.
Since `D` is `R`-linear and satisfies the Leibniz rule, it also satisfies:

  `D(x × y) = D(x) × y + x × D(y)`

This is a formal consequence of `R`-linearity and the Leibniz rule, with no
octonion-specific identities. It bridges the derivation Lie algebra `Der(𝕆)` to the
cross-product preservation condition used by the Chevalley-group G₂ construction in
`TauCeti.Algebra.Lie.G2.ShortRoot`. The G₂ connection is downstream and not proved here.

## Main results

* `TauCeti.CayleyDickson.leibniz_cross`: any `R`-linear endomorphism satisfying
  the Leibniz rule preserves the cross product.
* `TauCeti.CayleyDickson.derivation_leibniz_cross`: the same for a bundled derivation.

## References

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Ch. III
  (derivations of nonassociative algebras; the Leibniz rule is eq. (3.1)).
-/

open scoped Quaternion

public section

namespace TauCeti.CayleyDickson

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- **Any `R`-linear endomorphism satisfying the Leibniz rule preserves the cross product.**

If `D(x * y) = D(x) * y + x * D(y)` then `D(x × y) = D(x) × y + x × D(y)`,
where `u × v = ⅟2 • (u * v − v * u)`. -/
theorem leibniz_cross (D : Module.End R (CayleyDickson ℍ[R]))
    (hD : ∀ x y : CayleyDickson ℍ[R], D (x * y) = D x * y + x * D y)
    (x y : CayleyDickson ℍ[R]) :
    D (cross x y) = cross (D x) y + cross x (D y) := by
  simp only [cross_apply, map_smul, map_sub, hD x y, hD y x]
  rw [smul_sub, smul_sub, smul_add, smul_add]
  module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **A derivation preserves the cross product.**

Corollary of `leibniz_cross` for a bundled derivation from `derivationLieAlgebra`. -/
theorem derivation_leibniz_cross (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))
    (x y : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) (cross x y) =
      cross ((D : Module.End R (CayleyDickson ℍ[R])) x) y +
        cross x ((D : Module.End R (CayleyDickson ℍ[R])) y) :=
  leibniz_cross (D : Module.End R (CayleyDickson ℍ[R])) (derivationLieAlgebra.leibniz D) x y

end TauCeti.CayleyDickson
