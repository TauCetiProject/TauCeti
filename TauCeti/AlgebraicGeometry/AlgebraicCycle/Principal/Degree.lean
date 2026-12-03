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
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ProjectionFormula
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic

/-!
# Degree of principal cycles

The finite-map projection formula is expressed on function-field units by
`Scheme.Hom.finsum_residueDegree_mul_ord_functionFieldMap` and on principal cycles by
`AlgebraicCycle.map_height_div_functionFieldMap`. The latter reduces
`AlgebraicCycle.degree_div` to the degree of a principal Weil divisor on the normalization.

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

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [IsLocallyNoetherian Y]
  (g : X ⟶ Y) [IsFinite g] [IsDominant g]

/-- The order of a nonzero rational function, multiplied by the degree of a finite dominant map,
equals the sum of the orders at the codimension-one points of the fiber weighted by residue degrees
(Fulton, Proposition 1.4(b)). -/
lemma finsum_residueDegree_mul_ord_functionFieldMap {x : Y} (hx : coheight x = 1)
    (r : Y.functionFieldˣ) :
    ∑ᶠ y : {y : X // g y = x},
      (g.residueDegree y : ℤ) * @Scheme.ord X _ (LocallyOfFiniteType.isLocallyNoetherian g)
        (g.functionFieldMap (r : Y.functionField)) y =
      (g.toRationalMap.topologicalDegree : ℤ) * Y.ord (r : Y.functionField) x := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective Γ(Y, U) (r : Y.functionField)
  have hab : (r : Y.functionField) =
      Y.germToFunctionField U a / Y.germToFunctionField U b := hab.symm
  have habne := div_ne_zero_iff.mp (hab ▸ r.ne_zero)
  have ha : a ≠ 0 := fun h ↦ habne.1 (by rw [h, map_zero])
  have hb : b ≠ 0 := fun h ↦ habne.2 (by rw [h, map_zero])
  let : Fintype {y : X // g y = x} := (g.finite_preimage_singleton x).fintype
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hy (y : {y : X // g y = x}) : coheight (y : X) = 1 :=
    g.coheight_eq_one_of_coheight_apply_eq_one y ((congrArg coheight y.property).trans hx)
  -- Apply the stalk-order projection formula to the numerator and denominator separately.
  have hgerm {c : Γ(Y, U)} (hc : c ≠ 0) :
      ∑ y : {y : X // g y = x},
        (g.residueDegree y : ℤ) * X.ord (g.functionFieldMap (Y.germToFunctionField U c)) y =
        (g.toRationalMap.topologicalDegree : ℤ) * Y.ord (Y.germToFunctionField U c) x := by
    have h := g.finsum_residueDegree_mul_toNat_ord_eq_finrank_mul_toNat_ord x hxU hc
    have hp (y : {y : X // g y = x}) :
        X.ord (g.functionFieldMap (Y.germToFunctionField U c)) y =
          ((Ring.ord (X.presheaf.stalk y) (X.presheaf.germ (g ⁻¹ᵁ U) y
            (g.mem_preimage.mpr (y.property.symm ▸ hxU)) (g.app U c))).toNat : ℤ) := by
      have hpoint : g.functionFieldMap (Y.germToFunctionField U c) =
          X.germToFunctionField (g ⁻¹ᵁ U) (g.app U c) := by
        rw [← ConcreteCategory.comp_apply, g.germToFunctionField_functionFieldMap,
          ConcreteCategory.comp_apply]
      rw [hpoint,
        ← X.algebraMap_germ_eq_germToFunctionField (g.mem_preimage.mpr (y.property.symm ▸ hxU)),
        TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk (hy y)]
    simp_rw [hp, ← Y.algebraMap_germ_eq_germToFunctionField hxU,
      TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk hx, finsum_eq_sum_of_fintype] at h ⊢
    rw [Scheme.Hom.topologicalDegree_toRationalMap]
    exact_mod_cast h
  have hm : g.functionFieldMap (r : Y.functionField) =
      g.functionFieldMap (Y.germToFunctionField U a) /
        g.functionFieldMap (Y.germToFunctionField U b) :=
    (congrArg g.functionFieldMap hab).trans (map_div₀ g.functionFieldMap.hom _ _)
  have hma := (map_ne_zero g.functionFieldMap.hom).2 habne.1
  have hmb := (map_ne_zero g.functionFieldMap.hom).2 habne.2
  simp_rw [finsum_eq_sum_of_fintype, hm, X.ord_div _ hma hmb, mul_sub, Finset.sum_sub_distrib]
  rw [hab, Y.ord_div _ habne.1 habne.2, mul_sub, ← hgerm ha, ← hgerm hb]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.AlgebraicCycle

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
  simp only [div_apply, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    nsmul_eq_mul, Units.coe_map]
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
      rw [← g.coheight_apply_eq k (Y ↘ Spec (.of k)) y, y.property]
      exact hx
    simp only [Scheme.ord_eq_zero_of_coheight_neq_one hx, mul_zero,
      fun y ↦ Scheme.ord_eq_zero_of_coheight_neq_one (hy y), zero_mul, finsum_zero]

end TauCeti.AlgebraicGeometry.AlgebraicCycle

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry.AlgebraicCycle in
/-- A principal cycle on a proper integral curve over a field has degree zero. The reduction to
the normalization uses Fulton's Proposition 1.4(b).
See also Stacks Project, Section 42.41 (Tag 0AZ0). -/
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
  have hr := AlgebraicCycle.map_height_div_functionFieldMap ν k r
  rw [hdeg, one_nsmul] at hr
  rw [← hr, degree_map_height k ν, ← AlgebraicCycle.toAlgebraicCycle_principalDivisor,
    SchemeWeilDivisor.degree_toAlgebraicCycle]
  exact SchemeWeilDivisor.relativeDegree_principalDivisor k
    (_root_.AlgebraicGeometry.Scheme.IsCurveOver.coheight_le_one (k := k)) _

end TauCeti.AlgebraicGeometry
