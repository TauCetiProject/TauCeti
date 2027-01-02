/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.UnitriangularCosets
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.Algebra.BigOperators.Finprod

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
`π ^ a N(K)` for only finitely many `a`
(`HeckeRing.GLn.finite_setOf_exists_apply_diagGL_zpow_mul_ne_zero`). In particular only finitely
many constant terms of `f` are nonzero.

## Main definitions

* `HeckeRing.GLn.constantTerm`: the constant terms of a spherical function, as a linear map.

## Main results

* `HeckeRing.GLn.finite_support_constantTerm`: if `R` embeds in `K` and `π` is the image of a
  non-unit of `R`, only finitely many constant terms are nonzero.
* `HeckeRing.GLn.map_constantTerm_indicatorDoubleCoset`: the constant terms of the indicator
  function of a double coset are compatible with homomorphisms of the coefficients.
* `HeckeRing.GLn.constantTerm_indicatorDoubleCoset_add_const`: the constant terms of the indicator
  function of `GL_m(R) π ^ b GL_m(R)` do not change when the same integer is added to all the
  entries of both exponents.

The sum defining a constant term is finite by
`Subgroup.HeckeFunctionAlgebra.finite_support_apply_mul_out`, and its terms do not depend on the
chosen representatives by `Subgroup.HeckeFunctionAlgebra.apply_mul_out_subgroupOf`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §7.2, for the unnormalized transform.
-/

public section

open Matrix TauCeti Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace HeckeRing.GLn

variable {R K m A : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype m]
  [LinearOrder m] [CommSemiring A]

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

/-- If `R` embeds in `K` and `π` is the image of a non-unit of `R`, then only finitely many constant
terms of a spherical function are nonzero. -/
theorem finite_support_constantTerm [FaithfulSMul R K] {ϖ : R} {π : Kˣ} (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    (Function.support (constantTerm π f)).Finite :=
  (finite_setOf_exists_apply_diagGL_zpow_mul_ne_zero hϖ hπ
    (fun g _ hk ↦ f.isHeckeFunction.mul_right g hk) f.isHeckeFunction.finite_support).subset
    fun a ha ↦ by
      rw [Function.mem_support, constantTerm_apply] at ha
      obtain ⟨u, hu⟩ := exists_ne_zero_of_finsum_ne_zero ha
      exact ⟨u.out, u.out.property, hu⟩

/-- The constant terms of the indicator function of a double coset are compatible with homomorphisms
of the coefficients. -/
theorem map_constantTerm_indicatorDoubleCoset {B : Type*} [CommSemiring B] (f : A →+* B) (π : Kˣ)
    (g : GL m K) [(ConjAct.toConjAct g • integralGL R K m).IsFiniteRelIndex (integralGL R K m)]
    (a : m → ℤ) :
    f (constantTerm π (indicatorDoubleCoset (integralGL R K m) A g) a) =
      constantTerm π (indicatorDoubleCoset (integralGL R K m) B g) a := by
  classical
  rw [constantTerm_apply, constantTerm_apply, ← AddMonoidHom.coe_ofClass, AddMonoidHom.map_finsum _
    ((indicatorDoubleCoset (integralGL R K m) A g).finite_support_apply_mul_out _ _)]
  simp [Set.indicator_apply, apply_ite f]

/-- The conjugate of `GL_m(R)` by `π ^ b` does not change when the same integer is added to all the
entries of `b`. So the finiteness of its relative index, which the indicator function of
`GL_m(R) π ^ b GL_m(R)` assumes, does not change either. -/
theorem toConjAct_diagGL_zpow_add_const_smul_integralGL {π : Kˣ} (b : m → ℤ) (c : ℤ) :
    ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ (b i + c)) • integralGL R K m =
      ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) • integralGL R K m := by
  have hz := scalar_mem_center (ι := m) (π ^ c)
  rw [diagGL_zpow_add_const, ← Subgroup.mem_center_iff.1 hz, map_mul, mul_smul,
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.center_le_normalizer _ hz)]

/-- The constant term of the indicator function of `GL_m(R) π ^ b GL_m(R)` at `a` does not change
when the same integer is added to all the entries of `a` and `b`. The two finiteness assumptions
are equivalent by `HeckeRing.GLn.toConjAct_diagGL_zpow_add_const_smul_integralGL`. -/
theorem constantTerm_indicatorDoubleCoset_add_const {π : Kˣ} (a b : m → ℤ) (c : ℤ)
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) •
      integralGL R K m).IsFiniteRelIndex (integralGL R K m)]
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ (b i + c)) •
      integralGL R K m).IsFiniteRelIndex (integralGL R K m)] :
    constantTerm π (indicatorDoubleCoset (integralGL R K m) A
        (GeneralLinearGroup.diagonal fun i ↦ π ^ (b i + c))) (fun i ↦ a i + c) =
      constantTerm π (indicatorDoubleCoset (integralGL R K m) A
        (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) a := by
  classical
  rw [constantTerm_apply, constantTerm_apply]
  refine finsum_congr fun u ↦ ?_
  simp only [coe_indicatorDoubleCoset, Set.indicator_apply]
  refine if_congr ?_ rfl rfl
  rw [diagGL_zpow_add_const, diagGL_zpow_add_const, mul_assoc,
    DoubleCoset.mul_mem_doubleCoset_mul_iff_of_mem_center (scalar_mem_center _)]

end HeckeRing.GLn
