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

`AlgebraicCycle.degree_div` proves that a principal cycle on a proper integral curve
has degree zero, using the finite-map projection formula and the degree of a principal
Weil divisor on the normalization.
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace TauCeti.AlgebraicGeometry.AlgebraicCycle

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (g : X ⟶ Y) [IsFinite g] [IsDominant g]

/-- The residue-degree-weighted orders of a pulled-back germ at codimension-one points
sum to the order of the germ times the degree of the finite dominant map. -/
lemma sum_residueDegree_mul_ord_germ {x : Y} (hx : coheight x = 1)
    (hy : ∀ y : {y : X // g y = x}, coheight (y : X) = 1)
    {U : Y.Opens} [Nonempty U] (hxU : x ∈ U) {a : Γ(Y, U)} (ha : a ≠ 0) :
    ∑ᶠ y : {y : X // g y = x},
      (g.residueDegree y : ℤ) * X.ord (g.functionFieldMap (Y.germToFunctionField U a)) y =
      (g.toRationalMap.topologicalDegree : ℤ) *
        Y.ord (Y.germToFunctionField U a) x := by
  classical
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  let : Fintype {y : X // g y = x} :=
    (g.finite_preimage_singleton x).fintype
  have h := g.finsum_residueDegree_mul_toNat_ord_eq_finrank_mul_toNat_ord x hxU ha
  have hp (y : {y : X // g y = x}) :
      X.ord (g.functionFieldMap (Y.germToFunctionField U a)) y =
        ((Ring.ord (X.presheaf.stalk y) (X.presheaf.germ (g ⁻¹ᵁ U) y
          (g.mem_preimage.mpr (y.property.symm ▸ hxU)) (g.app U a))).toNat : ℤ) := by
    have hpoint : g.functionFieldMap (Y.germToFunctionField U a) =
        X.germToFunctionField (g ⁻¹ᵁ U) (g.app U a) := by
      rw [← ConcreteCategory.comp_apply, g.germToFunctionField_functionFieldMap,
        ConcreteCategory.comp_apply]
    rw [hpoint,
      ← X.algebraMap_germ_eq_germToFunctionField (g.mem_preimage.mpr (y.property.symm ▸ hxU)),
      TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk (hy y)]
  simp_rw [hp, ← Y.algebraMap_germ_eq_germToFunctionField hxU,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk hx, finsum_eq_sum_of_fintype] at *
  rw [Scheme.Hom.topologicalDegree_toRationalMap]
  exact_mod_cast h

/-- For a finite dominant map between integral, locally Noetherian schemes locally of finite
 type over a field, pushing forward the divisor of a pulled-back rational function multiplies its
 principal cycle by the function-field degree. -/
lemma map_height_div_pullback (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] [g.IsOver (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (r : Y.functionFieldˣ) :
    _root_.AlgebraicGeometry.AlgebraicCycle.map g height height
      (div (Units.map g.functionFieldMap.hom.toMonoidHom r)) =
       g.toRationalMap.topologicalDegree • div r := by
  classical
  ext x
  rw [_root_.AlgebraicGeometry.AlgebraicCycle.map_height_apply k, ← finsum_subtype_eq_finsum_cond]
  have : IsSchemeTheoreticallyDominant g := .of_isDominant g
  have hco (y : {y : X // g y = x}) : coheight (y : X) = coheight x :=
    (g.coheight_apply_eq k (Y ↘ Spec (.of k)) y).symm.trans (congrArg coheight y.property)
  simp only [div_apply, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    nsmul_eq_mul, Units.coe_map]
  suffices h : (∑ᶠ y : {y : X // g y = x},
      X.ord (g.functionFieldMap (r : Y.functionField)) (y : X) * (g.residueDegree y : ℤ)) =
        (g.toRationalMap.topologicalDegree : ℤ) *
          Y.ord (r : Y.functionField) x from h
  by_cases hx : coheight x = 1
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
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
    have hya := sum_residueDegree_mul_ord_germ g hx (fun y ↦ (hco y).trans hx) hxU ha
    have hyb := sum_residueDegree_mul_ord_germ g hx (fun y ↦ (hco y).trans hx) hxU hb
    have hm : g.functionFieldMap (r : Y.functionField) =
        g.functionFieldMap (Y.germToFunctionField U a) /
          g.functionFieldMap (Y.germToFunctionField U b) :=
      (congrArg g.functionFieldMap hab).trans (map_div₀ g.functionFieldMap.hom _ _)
    simp_rw [finsum_eq_sum_of_fintype] at hya hyb ⊢
    have hma := (map_ne_zero g.functionFieldMap.hom).2 habne.1
    have hmb := (map_ne_zero g.functionFieldMap.hom).2 habne.2
    simp_rw [hm, X.ord_div _ hma hmb, sub_mul, Finset.sum_sub_distrib]
    rw [hab, Y.ord_div _ habne.1 habne.2, mul_sub, ← hya, ← hyb]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp only [Scheme.ord_eq_zero_of_coheight_neq_one hx, mul_zero,
      fun y : {y : X // g y = x} ↦ Scheme.ord_eq_zero_of_coheight_neq_one
        (fun h ↦ hx ((hco y).symm.trans h)), zero_mul, finsum_zero]

end TauCeti.AlgebraicGeometry.AlgebraicCycle

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry.AlgebraicCycle in
/-- The residue-weighted degree of a Weil divisor agrees with the degree of its associated cycle. -/
lemma SchemeWeilDivisor.degree_toAlgebraicCycle {X Y : Scheme.{u}} [CompactSpace X]
    (D : SchemeWeilDivisor X) (f : X ⟶ Y) :
    degree f D.toAlgebraicCycle = SchemeWeilDivisor.relativeDegree f D := by
  classical
  rw [degree_apply, SchemeWeilDivisor.relativeDegree_apply, Finsupp.sum]
  rw [finsum_eq_sum_of_support_subset _ (s := D.support.image Subtype.val)]
  · rw [Finset.sum_image Subtype.val_injective.injOn]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [SchemeWeilDivisor.toAlgebraicCycle_apply D x, nsmul_eq_mul, mul_comm]
  · intro x hx
    have hD : x ∈ D.toAlgebraicCycle.support := fun h ↦ hx (by
      simp only [h, smul_zero])
    rw [SchemeWeilDivisor.support_toAlgebraicCycle] at hD
    exact Finset.mem_image.mpr hD

open _root_.AlgebraicGeometry.AlgebraicCycle in
/-- A principal cycle on a proper integral curve over a field has degree zero. -/
lemma AlgebraicCycle.degree_div (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsCurveOver k] [IsLocallyNoetherian X] [CompactSpace X] (r : X.functionFieldˣ) :
    degree (X ↘ Spec (.of k)) (AlgebraicCycle.div r) = 0 := by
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
  have hr := AlgebraicCycle.map_height_div_pullback ν k r
  rw [hdeg, one_nsmul] at hr
  rw [← hr, degree_map_height k ν, ← AlgebraicCycle.toAlgebraicCycle_principalDivisor,
    SchemeWeilDivisor.degree_toAlgebraicCycle]
  exact SchemeWeilDivisor.relativeDegree_principalDivisor k
    (_root_.AlgebraicGeometry.Scheme.IsCurveOver.coheight_le_one (k := k)) _

end TauCeti.AlgebraicGeometry
