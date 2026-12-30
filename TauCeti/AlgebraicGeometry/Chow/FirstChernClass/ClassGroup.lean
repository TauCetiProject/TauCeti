/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.DivisorClass
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ChowGroup
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse

/-!
# The first Chern class detects line bundles on normal schemes

Let `X` be a normal irreducible (hence integral) Noetherian scheme of dimension `k + 1`, locally
of finite type over a field. The class `c₁(L) ∩ [X] ∈ CH_k(X)` of a line bundle `L` vanishes only
for the trivial line bundle, so a line bundle on `X` is determined by this class.

Write `L = 𝒪(D)` for a Cartier divisor `D`. Then `c₁(L) ∩ [X]` is the class of the cycle of `D`
(`Chow.c1_toLineBundleClass_single_genericPoint`). If it vanishes, the Weil divisor of `D` is
principal by the divisor class comparison `Cl(X) ≃ CH_k(X)` (`Chow.classGroupEquivChowGroup`), say
the divisor of `f`. On a normal scheme a Cartier divisor is determined by its Weil divisor
(`Scheme.CartierDivisor.toWeilDivisor_injective`), so `D` is the principal Cartier divisor of `f`,
and `L` is trivial.

Normality is needed: on the cuspidal cubic curve the line bundles of degree zero form a group
isomorphic to the additive group of the field (Hartshorne, *Algebraic Geometry*, Example
II.6.11.4), while `CH_0` of the curve is `ℤ` by degree, as for its normalization `ℙ¹`; so
`L ↦ c₁(L) ∩ [X]` is not injective there.

## Main declarations

* `Chow.c1_single_genericPoint_eq_zero_iff`: `c₁(L) ∩ [X] = 0` if and only if `L` is trivial;
* `Chow.c1_single_genericPoint_injective`: hence `L ↦ c₁(L) ∩ [X]` is injective.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.1.
* [The Stacks Project, Section 42.24](https://stacks.math.columbia.edu/tag/02SI).
-/

public section

open AlgebraicGeometry Order CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (κ : Type u) [Field κ] {X : Scheme.{u}} [IrreducibleSpace X] [IsNoetherian X]
  [IsNormalScheme X] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [DecidableEq X]

/-- **The first Chern class detects line bundles on normal schemes.** On a normal irreducible
Noetherian scheme `X` of dimension `k + 1`, locally of finite type over a field, `c₁(L) ∩ [X] = 0`
in `CH_k(X)` exactly when `L` is trivial. -/
theorem c1_single_genericPoint_eq_zero_iff {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1)) (a : LineBundleClass X) :
    c1 κ k a (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1,
        single_mem_cyclesOfDimension hX 1⟩) = 0 ↔ a = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, c1_one, zero_apply]⟩
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  obtain ⟨D, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a
  rw [c1_toLineBundleClass_single_genericPoint κ hX] at h
  -- Write the dimension of `X` as a natural number `n`, so that `k = n - 1`.
  obtain ⟨n, hn, hnk⟩ := mem_pointsOfDimension.mp hX
  have hdim : topologicalKrullDim X = n := by
    rw [← (genericPoint_spec X).height_eq_topologicalKrullDim, hn]
    rfl
  obtain rfl : k = n - 1 := by omega
  -- By the divisor class comparison, the Weil divisor of `D` is principal.
  have hW : (WeilDivisor.OrderSystem.ofScheme X).divisorClass D.toWeilDivisor = 0 := by
    refine (classGroupEquivChowGroup κ hdim).injective ?_
    rw [classGroupEquivChowGroup_divisorClass, map_zero, ← h]
    exact congrArg cycleClass (Subtype.ext (by
      rw [coe_weilDivisorEquivCyclesOfDimension_apply,
        Scheme.CartierDivisor.toAlgebraicCycle_toWeilDivisor]))
  obtain ⟨g, hg⟩ := (WeilDivisor.OrderSystem.ofScheme X).mem_principalSubgroup.mp
    ((WeilDivisor.OrderSystem.ofScheme X).divisorClass_eq_zero_iff.mp hW)
  -- On a normal scheme, a Cartier divisor is determined by its Weil divisor.
  exact Scheme.CartierDivisor.toLineBundleClass_eq_one_iff.mpr ⟨g.toMul,
    Scheme.CartierDivisor.toWeilDivisor_injective (by
      rw [Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor, hg])⟩

/-- On a normal irreducible Noetherian scheme `X` of dimension `k + 1`, locally of finite type over
a field, a line bundle `L` is determined by the class `c₁(L) ∩ [X]` in `CH_k(X)`. -/
theorem c1_single_genericPoint_injective {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1)) :
    Function.Injective fun a : LineBundleClass X ↦
      c1 κ k a (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1,
        single_mem_cyclesOfDimension hX 1⟩) := by
  intro a b h
  rw [← mul_inv_eq_one, ← c1_single_genericPoint_eq_zero_iff κ hX, c1_mul, c1_inv,
    add_apply, neg_apply, add_neg_eq_zero]
  exact h

end TauCeti.AlgebraicGeometry.Chow
