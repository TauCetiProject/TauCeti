/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Algebra.Module.Equiv.IntLinear

/-!
# First cohomology from an identification of the first homology

Let `R` be a free module over a commutative ring `k` and `X` a topological space. The Kronecker map
`H¹(X; R, M) → Hom(H₁(X; R), M)` is an isomorphism for every `k`-module `M`
(`TopCat.singularKroneckerEquivOne`). Given an isomorphism `e : H₁(X; R) ≃ L` with some `k`-module
`L`, this file reads it as an isomorphism `H¹(X; R, M) ≃ Hom(L, M)`. For `k = R = ℤ`, it computes
the first cohomology of a torus `E / L` as `Hom(L, M)`.

For `k = ℤ` the isomorphism is also given with the group `L →+ M` of additive homomorphisms in
place of `L →ₗ[ℤ] M`; for `e` the identity of `H₁(X; R)` it is `H¹(X; R, M) ≃+ (H₁(X; R) →+ M)`.

## Main definitions

* `TopCat.singularCohomologyOneLinearEquivOfHomologyLinearEquiv`: the isomorphism
  `H¹(X; R, M) ≃ₗ[k] (L →ₗ[k] M)` attached to `e : H₁(X; R) ≃ₗ[k] L`.
* `TopCat.singularCohomologyOneAddEquivOfHomologyLinearEquiv`: for `k = ℤ`, the isomorphism
  `H¹(X; R, M) ≃+ (L →+ M)` attached to `e`.

## Main results

* `TopCat.singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply`: the linear map of a class
  is its Kronecker pairing.
* `TopCat.singularCohomologyOneAddEquivOfHomologyLinearEquiv_apply`: the same for the additive
  homomorphism of a class.
* `TopCat.singularKronecker_singularCohomologyOneLinearEquivOfHomologyLinearEquiv_symm`: the
  Kronecker pairing of the class of a linear map.
* `TopCat.singularKronecker_singularCohomologyOneAddEquivOfHomologyLinearEquiv_symm`: the
  Kronecker pairing of the class of an additive homomorphism.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology

universe w

namespace TopCat

section Linear

variable {k : Type*} [CommRing k] (X : TopCat.{w}) {R : ModuleCat.{w} k} [Module.Free k R]
  (M : ModuleCat.{w} k) {L : Type*} [AddCommGroup L] [Module k L]
  (e : ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj R).obj X ≃ₗ[k] L)

/-- **The first cohomology of a space with known first homology**: for a free coefficient module
`R`, an isomorphism `e : H₁(X; R) ≃ₗ[k] L` gives `H¹(X; R, M) ≃ₗ[k] (L →ₗ[k] M)` for every module
`M`, sending a class to its Kronecker pairing with `H₁(X; R) = L`. -/
def singularCohomologyOneLinearEquivOfHomologyLinearEquiv :
    X.singularCohomology R k M 1 ≃ₗ[k] (L →ₗ[k] M) :=
  X.singularKroneckerEquivOne M ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
    e.arrowCongr (LinearEquiv.refl k M)

/-- The linear map of a class `α` takes `l` to the Kronecker pairing of `α` with the homology class
corresponding to `l`. -/
@[simp]
theorem singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply
    (α : X.singularCohomology R k M 1) (l : L) :
    X.singularCohomologyOneLinearEquivOfHomologyLinearEquiv M e α l =
      X.singularKronecker k 1 α (e.symm l) := by
  simp [singularCohomologyOneLinearEquivOfHomologyLinearEquiv]

/-- The Kronecker pairing of the class of a linear map `χ : L → M` with a homology class `c` is `χ`
evaluated at the element of `L` corresponding to `c`. -/
@[simp]
theorem singularKronecker_singularCohomologyOneLinearEquivOfHomologyLinearEquiv_symm
    (χ : L →ₗ[k] M) (c : ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj R).obj X) :
    X.singularKronecker k 1
      ((X.singularCohomologyOneLinearEquivOfHomologyLinearEquiv M e).symm χ) c = χ (e c) := by
  have h := X.singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply M e
    ((X.singularCohomologyOneLinearEquivOfHomologyLinearEquiv M e).symm χ) (e c)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h
  exact h.symm

end Linear

section Int

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`.
attribute [local instance 1100] ModuleCat.instLinear

variable (X : TopCat.{w}) {R : ModuleCat.{w} ℤ} [Module.Free ℤ R] (M : ModuleCat.{w} ℤ)
  {L : Type*} [AddCommGroup L] [Module ℤ L]
  (e : ((singularHomologyFunctor (ModuleCat.{w} ℤ) 1).obj R).obj X ≃ₗ[ℤ] L)

/-- **The first cohomology over `ℤ` as a group of additive homomorphisms**: for a free abelian group
`R`, an isomorphism `e : H₁(X; R) ≃ₗ[ℤ] L` gives `H¹(X; R, M) ≃+ (L →+ M)` for every
abelian group `M`, sending a class to its Kronecker pairing with `H₁(X; R) = L`. This is
`TopCat.singularCohomologyOneLinearEquivOfHomologyLinearEquiv` for additive homomorphisms. -/
def singularCohomologyOneAddEquivOfHomologyLinearEquiv :
    X.singularCohomology R ℤ M 1 ≃+ (L →+ M) :=
  -- `LinearEquiv.toAddEquiv` would synthesize `AddCommGroup.toIntModule` on `L →ₗ[ℤ] M`, not the
  -- `LinearMap.module` of its type; the structure instance takes the fields directly.
  AddEquiv.trans { X.singularCohomologyOneLinearEquivOfHomologyLinearEquiv M e with }
    TauCeti.intLinearMapAddEquivAddMonoidHom

/-- The homomorphism of a class `α` takes `l` to the Kronecker pairing of `α` with the homology
class corresponding to `l`. -/
@[simp]
theorem singularCohomologyOneAddEquivOfHomologyLinearEquiv_apply
    (α : X.singularCohomology R ℤ M 1) (l : L) :
    X.singularCohomologyOneAddEquivOfHomologyLinearEquiv M e α l =
      X.singularKronecker ℤ 1 α (e.symm l) :=
  (TauCeti.intLinearMapAddEquivAddMonoidHom_apply_apply _ l).trans
    (X.singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply M e α l)

/-- The Kronecker pairing of the class of a homomorphism `χ : L → M` with a homology class `c` is
`χ` evaluated at the element of `L` corresponding to `c`. -/
@[simp]
theorem singularKronecker_singularCohomologyOneAddEquivOfHomologyLinearEquiv_symm
    (χ : L →+ M) (c : ((singularHomologyFunctor (ModuleCat.{w} ℤ) 1).obj R).obj X) :
    X.singularKronecker ℤ 1
      ((X.singularCohomologyOneAddEquivOfHomologyLinearEquiv M e).symm χ) c = χ (e c) :=
  (X.singularKronecker_singularCohomologyOneLinearEquivOfHomologyLinearEquiv_symm M e
    (TauCeti.intLinearMapAddEquivAddMonoidHom.symm χ) c).trans
      (TauCeti.intLinearMapAddEquivAddMonoidHom_symm_apply_apply χ _)

end Int

end TopCat
