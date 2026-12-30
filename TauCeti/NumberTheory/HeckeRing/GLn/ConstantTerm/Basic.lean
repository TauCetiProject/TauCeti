/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.Coset.Basic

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
`π ^ a N(K)` for only finitely many `a`, since the coset `π ^ a * u * GL_m(R)` determines `a`
(`HeckeRing.GLn.eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL`). This only uses the right
invariance of `f`. In particular only finitely many constant terms of `f` are nonzero.

## Main definitions

* `HeckeRing.GLn.constantTerm`: the constant terms of a spherical function, as a linear map.

## Main results

If `R` embeds in `K` and `π` is the image of a non-unit of `R`:

* `HeckeRing.GLn.finite_setOf_exists_apply_diagGL_mul_ne_zero`: a right invariant function
  supported on finitely many cosets is nonzero somewhere on `π ^ a N(K)` for only finitely many
  `a`.
* `HeckeRing.GLn.finite_support_constantTerm`: only finitely many constant terms are nonzero.

The sum defining a constant term is finite by
`Subgroup.HeckeFunctionAlgebra.finite_support_apply_mul_out`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §7.2, for the unnormalized transform.
-/

public section

open Matrix TauCeti

namespace HeckeRing.GLn

variable {R K m A : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype m] [CommSemiring A]

section LinearOrder

variable [LinearOrder m]

/-- The constant terms of a spherical function `f` along the upper unitriangular group `N(K)`: the
value at `a` is the sum of `f (π ^ a * u)` over `u` in `N(K) ⧸ N(R)`, a sum with finitely many
nonzero terms. For a uniformizer `π` these are the coefficients of the unnormalized Satake
transform of `f`. -/
noncomputable def constantTerm (π : Kˣ) :
    (integralGL R K m).HeckeFunctionAlgebra A →ₗ[A] (m → ℤ) → A where
  toFun f a := ∑ᶠ u : upperUnitriangularGroup m K ⧸
      (integralGL R K m).subgroupOf (upperUnitriangularGroup m K),
    f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL m K))
  map_add' f f' := funext fun _ ↦ finsum_add_distrib
    (f.finite_support_apply_mul_out _ _) (f'.finite_support_apply_mul_out _ _)
  map_smul' c f := funext fun _ ↦ (smul_finsum' c (f.finite_support_apply_mul_out _ _)).symm

/-- The defining sum of the constant term at `a`. -/
theorem constantTerm_apply (π : Kˣ) (f : (integralGL R K m).HeckeFunctionAlgebra A) (a : m → ℤ) :
    constantTerm π f a = ∑ᶠ u : upperUnitriangularGroup m K ⧸
        (integralGL R K m).subgroupOf (upperUnitriangularGroup m K),
      f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL m K)) :=
  (rfl)

/-- Let `f` be a function on `GL_m(K)` which is right invariant under the image of `GL_m(R)` and
supported on finitely many cosets. For only finitely many exponents `a` is `f` nonzero somewhere on
`ϖ ^ a N(K)`. Here `R` embeds in `K`, and `ϖ` is a non-unit of `R` which becomes a unit in `K`. -/
theorem finite_setOf_exists_apply_diagGL_mul_ne_zero [FaithfulSMul R K] {ϖ : R} {π : Kˣ}
    (hϖ : ¬IsUnit ϖ) (hπ : algebraMap R K ϖ = π) {X : Type*} [Zero X] {f : GL m K → X}
    (hf : ∀ g, ∀ k ∈ integralGL R K m, f (g * k) = f g)
    (hf_fin : (Function.support fun q : GL m K ⧸ integralGL R K m ↦ f q.out).Finite) :
    {a : m → ℤ | ∃ u ∈ upperUnitriangularGroup m K,
      f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u) ≠ 0}.Finite := by
  choose! u hu using fun a (ha : a ∈ {a : m → ℤ | ∃ u ∈ upperUnitriangularGroup m K,
    f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u) ≠ 0}) ↦ ha
  refine Set.Finite.of_finite_image (f := fun a ↦
    ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u a : GL m K) : GL m K ⧸ integralGL R K m))
    (hf_fin.subset ?_) fun a ha b hb hab ↦
      eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL hϖ hπ (hu a ha).1 (hu b hb).1
        (QuotientGroup.eq.1 hab)
  rintro _ ⟨a, ha, rfl⟩
  exact (QuotientGroup.apply_out_mk hf _).trans_ne (hu a ha).2

/-- If `R` embeds in `K` and `π` is the image of a non-unit of `R`, then only finitely many constant
terms of a spherical function are nonzero. -/
theorem finite_support_constantTerm [FaithfulSMul R K] {ϖ : R} {π : Kˣ} (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    (Function.support (constantTerm π f)).Finite :=
  (finite_setOf_exists_apply_diagGL_mul_ne_zero hϖ hπ
    (fun g _ hk ↦ f.isHeckeFunction.mul_right g hk) f.isHeckeFunction.finite_support).subset
    fun a ha ↦ by
      rw [Function.mem_support, constantTerm_apply] at ha
      obtain ⟨u, hu⟩ := exists_ne_zero_of_finsum_ne_zero ha
      exact ⟨u.out, u.out.property, hu⟩

end LinearOrder

/-- A function on `GL_m(K)` which is right invariant under the image of `GL_m(R)` and supported on
finitely many cosets is nonzero at `ϖ ^ a` for only finitely many `a`. Here `R` embeds in `K`, and
`ϖ` is a non-unit of `R` which becomes a unit in `K`. -/
theorem finite_setOf_apply_diagGL_ne_zero [DecidableEq m] [FaithfulSMul R K] {ϖ : R} {π : Kˣ}
    (hϖ : ¬IsUnit ϖ) (hπ : algebraMap R K ϖ = π) {X : Type*} [Zero X] {f : GL m K → X}
    (hf : ∀ g, ∀ k ∈ integralGL R K m, f (g * k) = f g)
    (hf_fin : (Function.support fun q : GL m K ⧸ integralGL R K m ↦ f q.out).Finite) :
    {a : m → ℤ | f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ≠ 0}.Finite := by
  -- The statement does not depend on an order of `m`, so choose any.
  let : LinearOrder m := LinearOrder.lift' (Fintype.equivFin m) (Fintype.equivFin m).injective
  obtain rfl : ‹DecidableEq m› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  exact (finite_setOf_exists_apply_diagGL_mul_ne_zero hϖ hπ hf hf_fin).subset fun _ ha ↦
    ⟨1, one_mem _, by simpa using ha⟩

end HeckeRing.GLn
