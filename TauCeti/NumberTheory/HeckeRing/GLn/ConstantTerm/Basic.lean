/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.UnitriangularCosets
public import TauCeti.RepresentationTheory.HeckeAlgebra.ConstantTerm.Basic

/-!
# Constant terms of spherical functions on `GL_m`

Let `R → K` be a homomorphism of commutative rings, let `π` be a unit of `K`, and let `N(K)` be the
group of upper unitriangular matrices. Let `f` be a spherical function: a function on `GL_m(K)`,
bi-invariant under the image of `GL_m(R)` and supported on finitely many cosets. Its *constant term*
at `a : m → ℤ` is the finite sum

`∑ f (π ^ a * u)`, over `u` in `N(K) ⧸ N(R)`.

If `R` is a discrete valuation ring with fraction field `K` and uniformizer `π`, these are the
coefficients of the unnormalized Satake transform of `f`, an element of the group algebra of
`ℤ ^ m`. No power of the residue cardinality enters the definition, so the values of `f` may lie in
any commutative semiring `A`.

If `R` embeds in `K` and `π` is the image of a non-unit of `R`, then `f` is nonzero on
`π ^ a N(K)` for only finitely many `a`, since the cosets `π ^ a u GL_m(R)` with `u` in `N(K)`
determine `a` (`HeckeRing.GLn.eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL`). In particular only
finitely many constant terms of `f` are nonzero.

## Main definitions

* `HeckeRing.GLn.constantTerm`: the constant terms of a spherical function, as a linear map.

## Main results

* `HeckeRing.GLn.finite_support_constantTerm`: if `R` embeds in `K` and `π` is the image of a
  non-unit of `R`, only finitely many constant terms are nonzero.

The sum defining a constant term is finite by
`Subgroup.HeckeFunctionAlgebra.finite_support_apply_mul_out`, and its terms do not depend on the
chosen representatives by `Subgroup.HeckeFunctionAlgebra.apply_mul_out_subgroupOf`. It is a special
case of the constant term `Subgroup.HeckeFunctionAlgebra.constantTerm` along a subgroup.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §7.2, for the unnormalized transform.
-/

public section

open Matrix TauCeti

namespace HeckeRing.GLn

variable {R K m A : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype m]
  [LinearOrder m] [CommSemiring A]

/-- The constant terms of a spherical function `f` along the upper unitriangular group `N(K)`: the
value at `a` is the sum of `f (π ^ a * u)` over `u` in `N(K) ⧸ N(R)`, a sum with finitely many
nonzero terms. For a uniformizer `π` these are the coefficients of the unnormalized Satake
transform of `f`. -/
noncomputable def constantTerm (π : Kˣ) :
    (integralGL R K m).HeckeFunctionAlgebra A →ₗ[A] (m → ℤ) → A :=
  LinearMap.funLeft A A (fun a ↦ GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ∘ₗ
    Subgroup.HeckeFunctionAlgebra.constantTerm (upperUnitriangularGroup m K)

/-- The constant term at `a` is the constant term along `N(K)` at `π ^ a`. -/
theorem constantTerm_eq_constantTerm_diagonal (π : Kˣ)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) (a : m → ℤ) :
    constantTerm π f a = Subgroup.HeckeFunctionAlgebra.constantTerm (upperUnitriangularGroup m K) f
      (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) := by
  rw [constantTerm, LinearMap.comp_apply, LinearMap.funLeft_apply]

/-- The defining sum of the constant term at `a`. -/
theorem constantTerm_apply (π : Kˣ) (f : (integralGL R K m).HeckeFunctionAlgebra A) (a : m → ℤ) :
    constantTerm π f a = ∑ᶠ u : upperUnitriangularGroup m K ⧸
        (integralGL R K m).subgroupOf (upperUnitriangularGroup m K),
      f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL m K)) :=
  (constantTerm_eq_constantTerm_diagonal π f a).trans
    (Subgroup.HeckeFunctionAlgebra.constantTerm_apply _ f _)

/-- If `R` embeds in `K` and `π` is the image of a non-unit of `R`, then only finitely many constant
terms of a spherical function are nonzero. -/
theorem finite_support_constantTerm [FaithfulSMul R K] {ϖ : R} {π : Kˣ} (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    (Function.support (constantTerm π f)).Finite := by
  rw [funext (constantTerm_eq_constantTerm_diagonal π f)]
  exact Subgroup.HeckeFunctionAlgebra.finite_support_constantTerm_comp _ (fun _ _ _ _ hu hu' h ↦
    eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL hϖ hπ hu hu' h) f

end HeckeRing.GLn
