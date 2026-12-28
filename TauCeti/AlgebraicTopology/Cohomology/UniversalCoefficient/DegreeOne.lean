/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# First cohomology from an identification of the first homology

Let `R` be a free module over a commutative ring `k` and `X` a topological space. The Kronecker map
`H¹(X; R, M) → Hom(H₁(X; R), M)` is an isomorphism for every `k`-module `M`
(`TopCat.singularKroneckerEquivOne`). Given an isomorphism `e : H₁(X; R) ≃ L` with some `k`-module
`L`, this file reads it as an isomorphism `H¹(X; R, M) ≃ Hom(L, M)`. For `k = R = ℤ`, it computes
the first cohomology of a torus `E / L` as `Hom(L, M)`.

## Main definitions

* `TopCat.singularCohomologyOneLinearEquivOfHomologyLinearEquiv`: the isomorphism
  `H¹(X; R, M) ≃ₗ[k] (L →ₗ[k] M)` attached to `e : H₁(X; R) ≃ₗ[k] L`.

## Main results

* `TopCat.singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply`: the linear map of a class
  is its Kronecker pairing.
* `TopCat.singularKronecker_singularCohomologyOneLinearEquivOfHomologyLinearEquiv_symm`: the
  Kronecker pairing of the class of a linear map.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology

universe w

namespace TopCat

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

end TopCat
