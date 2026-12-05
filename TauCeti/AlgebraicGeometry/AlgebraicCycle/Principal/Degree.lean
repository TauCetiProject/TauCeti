/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ProjectionFormula
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic

/-!
# Degree of principal cycles

`Scheme.Hom.map_height_div_functionFieldMap` lifts the finite-map order projection formula
`Scheme.Hom.finsum_residueDegree_mul_ord_functionFieldMap` to principal cycles, reducing
`AlgebraicCycle.degree_div` to the Weil divisor case on the normalization.

## References

* W. Fulton, *Intersection Theory*, 2nd ed. (1998), Proposition 1.4 and Theorem 1.4.
* The Stacks Project, Tags [02R3](https://stacks.math.columbia.edu/tag/02R3),
  [02S0](https://stacks.math.columbia.edu/tag/02S0), and
  [0AZ0](https://stacks.math.columbia.edu/tag/0AZ0).
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.AlgebraicCycle (div)
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (g : X ⟶ Y) [IsFinite g] [IsDominant g]

/-- For a finite dominant map of integral schemes over a field, pushing forward the principal
cycle of the image of a rational function under the function-field map multiplies its principal
cycle by the function-field degree (Fulton, Proposition 1.4(b)). -/
lemma map_height_div_functionFieldMap (k : Type u) [Field k] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (r : Y.functionFieldˣ) :
    _root_.AlgebraicGeometry.AlgebraicCycle.map g height height
      (@div X _ (LocallyOfFiniteType.isLocallyNoetherian (g ≫ Y ↘ Spec (.of k)))
        (Units.map g.functionFieldMap.hom.toMonoidHom r)) =
        g.toRationalMap.topologicalDegree •
          @div Y _ (LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))) r := by
  classical
  let _ : X.Over (Spec (.of k)) := ⟨g ≫ Y ↘ Spec (.of k)⟩
  have : g.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (g ≫ Y ↘ Spec (.of k)))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (g ≫ Y ↘ Spec (.of k))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  ext x
  rw [_root_.AlgebraicGeometry.AlgebraicCycle.map_height_apply k, ← finsum_subtype_eq_finsum_cond,
    Set.preimage_singleton]
  simp only [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
    Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Units.coe_map]
  -- Singleton-preimage membership is equality, and the ring-hom and categorical
  -- coercions of the function-field map give the same function.
  change (∑ᶠ y : {y : X // g y = x},
    X.ord (g.functionFieldMap (r : Y.functionField)) y * (g.residueDegree y : ℤ)) =
      (g.toRationalMap.topologicalDegree : ℤ) * Y.ord (r : Y.functionField) x
  by_cases hx : coheight x = 1
  · simpa only [mul_comm (g.residueDegree _ : ℤ)] using
      g.finsum_residueDegree_mul_ord_functionFieldMap hx r
  · have : IsSchemeTheoreticallyDominant g := .of_isDominant g
    have hy (y : {y : X // g y = x}) : coheight (y : X) ≠ 1 := by
      rwa [← g.coheight_apply_eq k (Y ↘ Spec (.of k)) y, y.property]
    simp only [Scheme.ord_eq_zero_of_coheight_neq_one hx, mul_zero,
      fun y ↦ Scheme.ord_eq_zero_of_coheight_neq_one (hy y), zero_mul, finsum_zero]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry.AlgebraicCycle in
/-- A principal cycle on a proper integral curve over a field has degree zero. The reduction to
the normalization uses Fulton's Proposition 1.4(b).
See also Stacks Project, Section 42.41 (Tag 0AZ0). -/
@[simp]
lemma AlgebraicCycle.degree_div (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsCurveOver k] [CompactSpace X] (r : X.functionFieldˣ) :
    degree (X ↘ Spec (.of k))
      (@AlgebraicCycle.div X _ (LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))) r) =
        0 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  let Y := (X.fromSpecStalk (genericPoint X)).normalization
  let _ : Y.Over (Spec (.of k)) := ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Y.IsCurveOver k := inferInstanceAs
    ((X.fromSpecStalk (genericPoint X)).normalization.IsCurveOver k)
  have : IsRegular Y := Scheme.IsCurveOver.isRegular_normalization k
  have : IsNoetherian Y := _root_.AlgebraicGeometry.Scheme.IsCurveOver.isNoetherian k Y
  have hdeg := IsModification.topologicalDegree_toRationalMap ν
  have hr := ν.map_height_div_functionFieldMap k r
  rw [hdeg, one_nsmul] at hr
  rw [← hr, degree_map_height k ν, ← AlgebraicCycle.toAlgebraicCycle_principalDivisor,
    SchemeWeilDivisor.degree_toAlgebraicCycle]
  exact SchemeWeilDivisor.relativeDegree_principalDivisor k
    (_root_.AlgebraicGeometry.Scheme.IsCurveOver.coheight_le_one (k := k)) _

end TauCeti.AlgebraicGeometry
