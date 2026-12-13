/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Algebra.CayleyDickson.Quaternion

/-!
# Derivations of the octonions preserve the cross product

A derivation `D` of an algebra satisfies `D(x * y) = D(x) * y + x * D(y)` by definition.
The cross product on `CayleyDickson ℍ[R]` is defined as `x × y = ⅟2 • (x * y - y * x)`.
Since `D` is `R`-linear and satisfies the Leibniz rule, it also satisfies:

  `D(x × y) = D(x) × y + x × D(y)`

This is the key algebraic fact bridging the derivation Lie algebra of the octonions
(our `CayleyDickson ℍ[R]` construction) to the cross-product preservation condition
used by the Chevalley-group G₂ construction in `TauCeti.Algebra.Lie.G2.ShortRoot`.

## Main results

* `TauCeti.CayleyDickson.map_cross_eq_cross`: any `R`-linear endomorphism satisfying
  the Leibniz rule preserves the cross product.

## References

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, §3.4.
-/

open scoped Quaternion

public section

namespace TauCeti.CayleyDickson

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- **Any `R`-linear endomorphism satisfying the Leibniz rule preserves the cross product.**

If `D(x * y) = D(x) * y + x * D(y)` then `D(x × y) = D(x) × y + x × D(y)`,
where `u × v = ⅟2 • (u * v − v * u)`. -/
theorem map_cross_eq_cross (D : Module.End R (CayleyDickson ℍ[R]))
    (hD : ∀ x y : CayleyDickson ℍ[R], D (x * y) = D x * y + x * D y)
    (x y : CayleyDickson ℍ[R]) :
    D (cross x y) = cross (D x) y + cross x (D y) := by
  simp only [cross_apply, map_smul, map_sub, hD x y, hD y x]
  rw [smul_sub, smul_sub, smul_add, smul_add]
  module

end TauCeti.CayleyDickson
