/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CubicAlgebra.Basic
public import TauCeti.RingTheory.Etale.Discriminant
import TauCeti.Algebra.Polynomial.Cubic.Basic

/-!
# Étale cubic algebras

Let `f(u, v) = a u³ + b u² v + c u v² + d v³` be a binary cubic form over a commutative ring `R`
and `R(f) = f.CubicAlgebra` its cubic algebra. This file shows that `R(f)` is étale over `R`
exactly when the discriminant of `f` is a unit. Over a field `K` this says that `R(f)` is an étale
`K`-algebra, that is a finite product of finite separable field extensions of `K`, iff
`disc(f) ≠ 0`. The criterion holds over every field, including imperfect fields of positive
characteristic, where a cubic algebra can be a field without being étale.

More generally, for a commutative `R`-algebra `A` the base change `A ⊗[R] R(f)` is étale over `A`
iff `disc(f)` has unit image in `A`, so for a field `K` that is an `R`-algebra, `K ⊗[R] R(f)` is
étale over `K` iff `disc(f)` has nonzero image in `K`. For the inclusion `ℤ → ℚ` this says that
the forms of nonzero discriminant are exactly those for which `R(f) ⊗ ℚ` is an étale `ℚ`-algebra,
a product of number fields; for the reduction `ℤ → 𝔽_p` it says that `R(f) ⊗ 𝔽_p` is étale iff
`p` does not divide `disc(f)`. The same criteria hold for the cubic algebra of the form `f`
mapped along a ring map `φ : R →+* S` into a commutative ring or a field.

The proof combines the discriminant criterion for finite free algebras
(`TauCeti.Algebra.etale_iff_isUnit_discr`) with the identification of the trace-form discriminant
of the basis `1, ω, θ` with `Cubic.discr` (`Cubic.CubicAlgebra.discr_basis`).

## Main results

* `Cubic.CubicAlgebra.etale_iff_isUnit_discr`: over a commutative ring, `R(f)` is étale iff
  `disc(f)` is a unit.
* `Cubic.CubicAlgebra.etale_iff_discr_ne_zero`: over a field, `R(f)` is étale iff
  `disc(f) ≠ 0`.
* `Cubic.CubicAlgebra.etale_baseChange_iff_isUnit`: for a commutative `R`-algebra `A`, the base
  change `A ⊗[R] R(f)` is étale over `A` iff the image of `disc(f)` in `A` is a unit.
* `Cubic.CubicAlgebra.etale_baseChange_iff`: for a field `K` over `R`, the base change
  `K ⊗[R] R(f)` is étale over `K` iff the image of `disc(f)` in `K` is nonzero.
* `Cubic.CubicAlgebra.etale_baseChange_iff_discr_ne_zero`: if `R → K` is injective, for instance
  `ℤ → ℚ`, then `K ⊗[R] R(f)` is étale iff `disc(f) ≠ 0`.
* `Cubic.CubicAlgebra.etale_map_iff_isUnit`: the cubic algebra over a commutative ring `S` of the
  form `f` mapped along `φ : R →+* S` is étale iff `φ (disc f)` is a unit.
* `Cubic.CubicAlgebra.etale_map_iff`: the cubic algebra over a field `K` of the form `f` mapped
  along `φ : R →+* K` is étale iff `φ (disc f) ≠ 0`.
* `Cubic.CubicAlgebra.etale_map_iff_discr_ne_zero`: for an injective `φ` it is étale iff
  `disc(f) ≠ 0`.

## References

* [Stacks Project, Lemma 49.3.1](https://stacks.math.columbia.edu/tag/0BJF).
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, §2.
-/

public section

open scoped TensorProduct

namespace Cubic

namespace CubicAlgebra

/-- **The étale criterion.** The cubic algebra `R(f)` of a binary cubic form over a commutative
ring is étale iff the discriminant of `f` is a unit. -/
theorem etale_iff_isUnit_discr {R : Type*} [CommRing R] {P : Cubic R} :
    Algebra.Etale R P.CubicAlgebra ↔ IsUnit P.discr := by
  rw [TauCeti.Algebra.etale_iff_isUnit_discr (basis P), discr_basis]

/-- **The étale criterion over a field.** Over a field `K`, the cubic algebra `R(f)` is an étale
`K`-algebra iff `disc(f) ≠ 0`. This holds over every field, including imperfect ones. -/
theorem etale_iff_discr_ne_zero {K : Type*} [Field K] {P : Cubic K} :
    Algebra.Etale K P.CubicAlgebra ↔ P.discr ≠ 0 :=
  etale_iff_isUnit_discr.trans isUnit_iff_ne_zero

/-- For a commutative `R`-algebra `A`, the base change `A ⊗[R] R(f)` of the cubic algebra of `f`
is étale over `A` iff the image of `disc(f)` in `A` is a unit. -/
theorem etale_baseChange_iff_isUnit {R : Type*} [CommRing R] (A : Type*) [CommRing A]
    [Algebra R A] {P : Cubic R} :
    Algebra.Etale A (A ⊗[R] P.CubicAlgebra) ↔ IsUnit (algebraMap R A P.discr) := by
  rw [← discr_basis, TauCeti.Algebra.isUnit_algebraMap_discr_iff_etale_baseChange (basis P) A]

/-- For a field `K` over `R`, the base change `K ⊗[R] R(f)` of the cubic algebra of `f` is étale
over `K` iff the image of `disc(f)` in `K` is nonzero. For `K = ZMod p` over `ℤ` this says that
`R(f) ⊗ 𝔽_p` is étale iff `p` does not divide `disc(f)`. -/
theorem etale_baseChange_iff {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    {P : Cubic R} : Algebra.Etale K (K ⊗[R] P.CubicAlgebra) ↔ algebraMap R K P.discr ≠ 0 :=
  (etale_baseChange_iff_isUnit K).trans isUnit_iff_ne_zero

/-- If `R → K` is an injective map to a field, the base change `K ⊗[R] R(f)` is étale over `K` iff
`disc(f) ≠ 0`. For `ℤ → ℚ`: an integral binary cubic form has nonzero discriminant iff `R(f) ⊗ ℚ`
is an étale `ℚ`-algebra, that is a finite product of number fields. -/
theorem etale_baseChange_iff_discr_ne_zero {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (hK : Function.Injective (algebraMap R K)) {P : Cubic R} :
    Algebra.Etale K (K ⊗[R] P.CubicAlgebra) ↔ P.discr ≠ 0 :=
  (etale_baseChange_iff K).trans (map_ne_zero_iff _ hK)

/-- The cubic algebra over a commutative ring `S` of the form `f` mapped along a ring map
`φ : R →+* S` is étale over `S` iff `φ (disc f)` is a unit. -/
theorem etale_map_iff_isUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {P : Cubic R} : Algebra.Etale S (P.map φ).CubicAlgebra ↔ IsUnit (φ P.discr) := by
  rw [etale_iff_isUnit_discr, discr_map]

/-- The cubic algebra over a field `K` of the form `f` mapped along a ring map `φ : R →+* K` is
étale over `K` iff `φ (disc f) ≠ 0`. -/
theorem etale_map_iff {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) {P : Cubic R} :
    Algebra.Etale K (P.map φ).CubicAlgebra ↔ φ P.discr ≠ 0 :=
  (etale_map_iff_isUnit φ).trans isUnit_iff_ne_zero

/-- The cubic algebra over a field `K` of the form `f` mapped along an injective ring map
`φ : R →+* K` is étale over `K` iff `disc(f) ≠ 0`. -/
theorem etale_map_iff_discr_ne_zero {R K : Type*} [CommRing R] [Field K] {φ : R →+* K}
    (hφ : Function.Injective φ) {P : Cubic R} :
    Algebra.Etale K (P.map φ).CubicAlgebra ↔ P.discr ≠ 0 :=
  (etale_map_iff φ).trans (map_ne_zero_iff φ hφ)

end CubicAlgebra

end Cubic
