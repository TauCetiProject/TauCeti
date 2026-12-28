/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Weight.TestModule
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Fundamental.Basic

/-!
# The adjoint module and the test fundamental modules detect zero

For a valid Dynkin type `t`, consider the adjoint module of the pinned rational Lie algebra of type
`t` and its fundamental modules `L(ϖᵢ)` for the test nodes `i` of `t`
(`TauCeti.DynkinType.IsTestNode`). This is a finite list of finite-dimensional representations: in
types `E₆`, `E₈`, `F₄`, `G₂` and `Aₙ` for `n` even, the adjoint module alone; in type `Aₙ` for `n`
odd and types `Bₙ`, `Cₙ` and `E₇` one more; in type `Dₙ` two more.

A functional `ν` on the weights that takes values between `0` and `1` on the simple roots, never
takes the value `1` on a positive root, is carried to `-ν` by the Weyl group, and is half-integral
on every weight of the modules in this list is zero. This specializes
`RootPairing.Base.map_eq_zero_of_forall_weight_halfIntegral` to modules that exist for every type.
As the functional is defined on a rational vector space spanned by the integral weights, it vanishes
identically.

## Main results

* `TauCeti.DynkinType.eq_zero_of_forall_weight_fundamentalModule_halfIntegral`

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §6.12.
-/

public section

namespace TauCeti.DynkinType

open _root_.LieAlgebra LieModule Module

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  (t : DynkinType) (ht : t.Valid)

/-- **The adjoint module and the test fundamental modules detect zero.** Let `ν` be a functional on
the weights of the pinned rational Lie algebra of type `t`. Suppose that it takes values between `0`
and `1` on the simple roots, never takes the value `1` on a positive root, and is carried to `-ν` by
some element of the Weyl group. If it is half-integral on every weight of the adjoint module and of
the fundamental modules `L(ϖᵢ)` for the test nodes `i`, then it is zero. -/
theorem eq_zero_of_forall_weight_fundamentalModule_halfIntegral
    {ν : Dual ℚ (t.cartanSubalgebra ht) →+ 𝕜}
    (hnonneg : ∀ i, 0 ≤ ν ((IsKilling.rootSystem (t.cartanSubalgebra ht)).root
      ((t.lieBasis ht).baseSupportEquiv i)))
    (hle : ∀ i, ν ((IsKilling.rootSystem (t.cartanSubalgebra ht)).root
      ((t.lieBasis ht).baseSupportEquiv i)) ≤ 1)
    (hne : ∀ j, (t.lieBasis ht).base.IsPos j →
      ν ((IsKilling.rootSystem (t.cartanSubalgebra ht)).root j) ≠ 1)
    {w : (IsKilling.rootSystem (t.cartanSubalgebra ht)).weylGroup}
    (hw : ∀ μ ∈ integralWeightLattice (t.cartanSubalgebra ht), ν (w • μ) = -ν μ)
    (hadj : ∀ μ : Dual ℚ (t.cartanSubalgebra ht),
      genWeightSpace (t.lieAlgebra ht) (μ : t.cartanSubalgebra ht → ℚ) ≠ ⊥ →
        ∃ n : ℤ, 2 * ν μ = n)
    (htest : ∀ i, t.IsTestNode i → ∀ μ : Dual ℚ (t.cartanSubalgebra ht),
      genWeightSpace (t.fundamentalModule ht i) (μ : t.cartanSubalgebra ht → ℚ) ≠ ⊥ →
        ∃ n : ℤ, 2 * ν μ = n) :
    ν = 0 := by
  have hsupp {i : (t.cartanSubalgebra ht).root} (hi : i ∈ (t.lieBasis ht).base.support) :
      ∃ j, ((t.lieBasis ht).baseSupportEquiv j : (t.cartanSubalgebra ht).root) = i :=
    ⟨(t.lieBasis ht).baseSupportEquiv.symm ⟨i, hi⟩, by simp only [Equiv.apply_symm_apply]⟩
  have key {μ : Dual ℚ (t.cartanSubalgebra ht)}
      (hμ : μ ∈ integralWeightLattice (t.cartanSubalgebra ht)) : ν μ = 0 := by
    refine (t.lieBasis ht).base.map_eq_zero_of_forall_weight_halfIntegral
      (t.lieBasis ht).baseSupportEquiv (fun i j ↦ ?_) (V := fun i ↦ t.fundamentalModule ht i)
      (ω := fun i ↦ t.fundamentalWeight ht i) (fun i j ↦ t.fundamentalWeight_apply_coroot ht i j)
      (fun i ↦ (t.isHighestWeightVector_fundamentalModuleGenerator ht i).genWeightSpace_ne_bot)
      (fun i hi ↦ ?_) (fun i hi ↦ ?_) hne hw hadj (fun i ↦ htest i i.property) hμ
    · simp [LieAlgebra.Basis.cartanMatrix_base_eq]
    · obtain ⟨j, rfl⟩ := hsupp hi
      exact hnonneg j
    · obtain ⟨j, rfl⟩ := hsupp hi
      exact hle j
  -- `ν` is `ℚ`-linear, and the fundamental weights span the weight space over `ℚ`.
  suffices ν.toRatLinearMap = 0 from AddMonoidHom.ext fun μ ↦ congr($this μ)
  refine (t.fundamentalWeight ht).ext fun i ↦ key ?_
  exact mem_integralWeightLattice_iff.mpr
    (t.isDominantIntegral_fundamentalWeight ht i).isIntegralWeight

end TauCeti.DynkinType
