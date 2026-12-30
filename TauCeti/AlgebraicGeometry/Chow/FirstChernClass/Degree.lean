/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Degree
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ChowGroup
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Fundamental
import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
import TauCeti.AlgebraicGeometry.Curves.Degree.Normalization
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Regular

/-!
# The degree of the first Chern class on a curve

For a line bundle `L` on a curve `X` over a field `k` (an integral scheme, proper over `k`, of
dimension one, possibly singular), the degree of the zero-cycle class `c₁(L) ∩ [X]` is the degree
of `L`, defined by Euler characteristics as `χ(L) - χ(𝒪_X)`
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree`). This identifies the
intersection-theoretic degree with the degree of line bundles used for Riemann–Roch on curves.

On a normal curve `L` is the line bundle of a Cartier divisor `D`, so `c₁(L) ∩ [X] = [D]`, and the
degree of `[D]` is the Euler-characteristic degree of `𝒪(D)` by Riemann–Roch for Cartier divisors
(`Scheme.CartierDivisor.eulerDegree_toLineBundleClass`). The general case follows by passing to the
normalization `ν : X' ⟶ X`: it pushes `[X']` forward to `[X]`, preserves the degree of zero-cycles,
commutes with `c₁` by the projection formula, and preserves the Euler-characteristic degree
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_fromNormalization`).

## Main declarations

* `Chow.degree_c1_single_genericPoint`: `deg (c₁(L) ∩ [X]) = χ(L) - χ(𝒪_X)`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.5.
* [The Stacks Project, Section 33.44](https://stacks.math.columbia.edu/tag/0AYQ): degrees of
  invertible modules on proper curves.
-/

public section

open AlgebraicGeometry Order CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (κ : Type u) [Field κ] {X : Scheme.{u}} [X.Over (Spec (.of κ))] [X.IsCurveOver κ]
  [IsLocallyNoetherian X] [DecidableEq X]

/-- The degree of `c₁(L) ∩ [X]` on a normal curve. -/
private lemma degree_c1_single_genericPoint_of_isNormalScheme [IsNormalScheme X]
    (a : LineBundleClass X) :
    ChowGroup.degree κ X (c1 κ 0 a (cycleClass
      ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1, single_mem_cyclesOfDimension
        (genericPoint_mem_pointsOfDimension_of_isCurveOver κ X) 1⟩)) = a.eulerDegree κ := by
  obtain ⟨D, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a
  have := Scheme.IsCurveOver.isNoetherian κ X
  have (x : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (x : X)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ x.property
  rw [c1_toLineBundleClass_single_genericPoint κ
      (genericPoint_mem_pointsOfDimension_of_isCurveOver κ X),
    ChowGroup.degree_cycleClass, cyclesDegree_eq_degree,
    Scheme.CartierDivisor.eulerDegree_toLineBundleClass
      (Scheme.IsCurveOver.coheight_le_one (k := κ)),
    Scheme.CartierDivisor.relativeDegree_apply, ← SchemeWeilDivisor.degree_toAlgebraicCycle,
    Scheme.CartierDivisor.toAlgebraicCycle_toWeilDivisor]

/-- **The first Chern class on a curve computes the degree**: for a line bundle `L` on a curve `X`
over a field `k`, possibly singular, the degree of the zero-cycle class `c₁(L) ∩ [X]` is the
Euler-characteristic degree `χ(L) - χ(𝒪_X)` of `L`. -/
theorem degree_c1_single_genericPoint (a : LineBundleClass X) :
    ChowGroup.degree κ X (c1 κ 0 a (cycleClass
      ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1, single_mem_cyclesOfDimension
        (genericPoint_mem_pointsOfDimension_of_isCurveOver κ X) 1⟩)) = a.eulerDegree κ := by
  classical
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (X ↘ Spec (.of κ))
  refine Scheme.Hom.induced_over (Spec (.of κ)) ν fun {_ _ _} ↦ ?_
  have := LocallyOfFiniteType.isLocallyNoetherian ν
  have : IsNormalScheme (X.fromSpecStalk (genericPoint X)).normalization :=
    isNormalScheme_normalization_of_field (K := X.functionField) _
  -- Compute on the normalization, which is a normal curve.
  have h := degree_c1_single_genericPoint_of_isNormalScheme κ (LineBundleClass.pullback ν a)
  rw [LineBundleClass.eulerDegree_pullback_fromNormalization] at h
  rw [← h, ← ChowGroup.degree_properPushforward κ ν, properPushforward_c1,
    ChowGroup.properPushforward_cycleClass]
  congr 3
  exact Subtype.ext (by rw [coe_cyclesMap, IsModification.map_height_single_genericPoint ν κ])

end TauCeti.AlgebraicGeometry.Chow
