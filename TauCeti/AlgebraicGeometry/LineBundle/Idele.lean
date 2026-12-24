/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.RationalRescale
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard
public import TauCeti.FieldTheory.FunctionField.Idele.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Ideles of local generators of a line bundle on a curve

Fix a rational trivialization of a line bundle on a proper integral curve whose local rings
at closed points are discrete valuation rings. A frame idele has the orders of the local basis
sections in this trivialization. The associated sheaf is therefore `𝒪(-div x)` for a frame
idele `x`. For example, a simple pole at a rational point contributes one to the degree.

* `InvertibleSheaf.exists_isFrameIdele` gives a frame idele for every rational trivialization.
* `InvertibleSheaf.IsFrameIdele.eulerDegree_eq_neg_degree_divisor` computes the Euler degree.
* `InvertibleSheaf.IsFrameIdele.nonempty_iso_iff` tests isomorphism by idele divisor classes.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules SchemeWeilDivisor

universe u

namespace InvertibleSheaf

section Integral

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

variable (L : InvertibleSheaf X) {U : X.Opens}
  (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ L.obj.over U)
  (hU : Dense (U : Set X))

/-- The order of the idele at each point is the order of the local generator expressed in
the rational trivialization. Units of the completed local ring do not affect this condition. -/
def IsFrameIdele (x : IdeleGroup k X.functionField) : Prop :=
  ∀ (V : X.Opens) [Nonempty V]
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
    (y : CodimensionOnePoint X), (y : X) ∈ V →
    (IdeleGroup.divisor x).coeff (X.toPlace (k := k) (y : X)) =
      (X.toPlace (k := k) (y : X)).ord (trivializationGeneratorRationalUnit L.obj e hU t : _)

/-- A frame idele records the order of every local generator. -/
theorem isFrameIdele_iff (x : IdeleGroup k X.functionField) :
    IsFrameIdele L e hU x ↔
  ∀ (V : X.Opens) [Nonempty V]
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
    (y : CodimensionOnePoint X), (y : X) ∈ V →
    (IdeleGroup.divisor x).coeff (X.toPlace (k := k) (y : X)) =
      (X.toPlace (k := k) (y : X)).ord (trivializationGeneratorRationalUnit L.obj e hU t : _) := by
  rw [IsFrameIdele]

variable {L e hU} in
/-- Read the divisor coefficient using a specified local trivialization. -/
theorem IsFrameIdele.coeff_divisor {x : IdeleGroup k X.functionField}
    (hx : IsFrameIdele L e hU x) {V : X.Opens} [Nonempty V]
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
    {y : CodimensionOnePoint X} (hy : (y : X) ∈ V) :
    (IdeleGroup.divisor x).coeff (X.toPlace (k := k) (y : X)) =
      (X.toPlace (k := k) (y : X)).ord (trivializationGeneratorRationalUnit L.obj e hU t : _) :=
  hx V t y hy

/-- Every rational trivialization admits a frame idele. -/
theorem exists_isFrameIdele [IsNoetherian X] [X.IsSeparated] :
    ∃ x : IdeleGroup k X.functionField, IsFrameIdele L e hU x := by
  obtain ⟨D, hD⟩ := exists_coeff_eq_neg_ord L.obj e hU
  let f := Function.Embedding.mk _ (CodimensionOnePoint.toPlace_injective (X := X) (k := k))
  obtain ⟨x, hx⟩ := IdeleGroup.divisor_surjective (-Finsupp.embDomain f D)
  refine ⟨x, ?_⟩
  intro V _ t y hy
  rw [hx, WeilDivisor.coeff_neg, CodimensionOnePoint.toPlace_ord]
  have hf : f y = X.toPlace (k := k) (y : X) := rfl
  rw [WeilDivisor.coeff_eq_apply, ← hf, Finsupp.embDomain_apply_self]
  exact neg_eq_iff_eq_neg.mpr (hD V t y hy)

/-- It suffices to check one local generator at each codimension-one point. -/
theorem isFrameIdele_iff_exists_generator (z : IdeleGroup k X.functionField) :
    IsFrameIdele L e hU z ↔ ∀ y : CodimensionOnePoint X, ∃ (V : X.Opens) (hy : (y : X) ∈ V)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V),
      letI : Nonempty V := ⟨⟨y, hy⟩⟩
      (IdeleGroup.divisor z).coeff (X.toPlace (k := k) (y : X)) =
        (X.toPlace (k := k) (y : X)).ord
          (trivializationGeneratorRationalUnit L.obj e hU t : _) := by
  constructor
  · intro hz y
    obtain ⟨V, t, hy⟩ := exists_mem_trivialization L.obj (y : X)
    have : Nonempty V := ⟨⟨y, hy⟩⟩
    exact ⟨V, hy, t, hz.coeff_divisor t hy⟩
  · intro h V _ t y hy
    obtain ⟨W, hw, s, hs⟩ := h y
    have : Nonempty W := ⟨⟨y, hw⟩⟩
    have hy' : (y : X) ∈ (W ⊓ V : X.Opens) := ⟨hw, hy⟩
    have : Nonempty (W ⊓ V : X.Opens) := ⟨⟨y, hy'⟩⟩
    obtain ⟨r, hr⟩ := L.obj.exists_rationalFunction_trivializationGenerator_eq_mul e hU s t
      (homOfLE (inf_le_left : W ⊓ V ≤ W)) (homOfLE inf_le_right)
    simp only [rationalFunction_map] at hr
    have hr0 := (r.isUnit.map (X.germToFunctionField (W ⊓ V)).hom).ne_zero
    have hu := X.ord_germToFunctionField_of_isUnit (k := k) hy' r.isUnit
    rw [hs, coe_trivializationGeneratorRationalUnit, coe_trivializationGeneratorRationalUnit,
      hr,
      Place.ord_mul _ hr0 (isUnit_rationalFunction_trivializationGenerator L.obj e hU t).ne_zero,
      hu, zero_add]

namespace IsFrameIdele

variable {L e hU} {x : IdeleGroup k X.functionField}

/-- If points cover the places, each place is represented by a codimension-one point
with a local generator whose order computes the coefficient of a given frame idele. -/
theorem exists_generator_at_place_of_surjective (hx : IsFrameIdele L e hU x)
    (hs : Function.Surjective (fun y : CodimensionOnePoint X ↦ X.toPlace (k := k) (y : X)))
    (P : Place k X.functionField) :
    ∃ (y : CodimensionOnePoint X) (V : X.Opens) (hy : (y : X) ∈ V)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V),
      letI : Nonempty V := ⟨⟨y, hy⟩⟩
      P = X.toPlace (k := k) (y : X) ∧ (IdeleGroup.divisor x).coeff P =
        P.ord (trivializationGeneratorRationalUnit L.obj e hU t : _) := by
  obtain ⟨y, rfl⟩ := hs P
  obtain ⟨V, t, hy⟩ := exists_mem_trivialization L.obj (y : X)
  have : Nonempty V := ⟨⟨y, hy⟩⟩
  exact ⟨y, V, hy, t, rfl, hx.coeff_divisor t hy⟩

/-- Once a rational trivialization is fixed, exactly the local units may vary. -/
theorem iff_div_mem_unitIdeles_of_surjective (hx : IsFrameIdele L e hU x)
    (hs : Function.Surjective (fun y : CodimensionOnePoint X ↦ X.toPlace (k := k) (y : X)))
    (z : IdeleGroup k X.functionField) :
    IsFrameIdele L e hU z ↔ z / x ∈ IdeleGroup.unitIdeles k X.functionField := by
  rw [← IdeleGroup.divisor_eq_zero_iff, IdeleGroup.divisor_div, sub_eq_zero]
  refine ⟨fun hz => WeilDivisor.ext fun P => ?_, fun h V _ t y hy => ?_⟩
  · obtain ⟨y, V, hy, t, rfl, ht⟩ := hx.exists_generator_at_place_of_surjective hs P
    have : Nonempty V := ⟨⟨y, hy⟩⟩
    exact (hz.coeff_divisor t hy).trans ht.symm
  · rw [h, hx V t y hy]

end IsFrameIdele

end Integral

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

variable {L : InvertibleSheaf X} {U : X.Opens}
  {e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ L.obj.over U}
  {hU : Dense (U : Set X)} {x : IdeleGroup k X.functionField}

namespace IsFrameIdele

/-- Local orders recover the line bundle as the sheaf of the negative idele divisor. -/
def isoSheaf (hx : IsFrameIdele L e hU x) :
    letI : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
    letI : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
    L.obj ≅ sheaf ((equivFunctionFieldDivisor (Scheme.IsCurveOver.valuativeCriterion_existence k X)
      (Scheme.IsCurveOver.coheight_le_one (k := k))).symm (-IdeleGroup.divisor x)) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  letI : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  refine isoSheafOfCoeffEq (e := e) (hU := hU)
    (Scheme.IsCurveOver.coheight_le_one (k := k)) ?_
  intro V _ t y hy
  rw [coeff_equivFunctionFieldDivisor_symm, WeilDivisor.coeff_neg, hx V t y hy,
    CodimensionOnePoint.toPlace_ord]

/-- The isomorphism recovers the chosen rational trivialization after inclusion. -/
@[reassoc (attr := simp)]
lemma isoSheaf_hom_sheafι (hx : IsFrameIdele L e hU x) :
    letI : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
    letI : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
    hx.isoSheaf.hom ≫ sheafι _ = rationalTrivializationHom L.obj e hU := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  unfold isoSheaf
  apply isoSheafOfCoeffEq_hom_sheafι

private theorem surjective_toPlace :
    Function.Surjective (fun y : CodimensionOnePoint X ↦ X.toPlace (k := k) (y : X)) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  intro P
  obtain ⟨y, hy⟩ := (CodimensionOnePoint.equivPlace
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k))).surjective P
  rw [CodimensionOnePoint.equivPlace_apply] at hy
  exact ⟨y, hy⟩

/-- Every place is represented by a codimension-one point with a local generator
whose order computes the coefficient of a given frame idele. -/
theorem exists_generator_at_place (hx : IsFrameIdele L e hU x) (P : Place k X.functionField) :
    ∃ (y : CodimensionOnePoint X) (V : X.Opens) (hy : (y : X) ∈ V)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V),
      letI : Nonempty V := ⟨⟨y, hy⟩⟩
      P = X.toPlace (k := k) (y : X) ∧ (IdeleGroup.divisor x).coeff P =
        P.ord (trivializationGeneratorRationalUnit L.obj e hU t : _) := by
  exact hx.exists_generator_at_place_of_surjective surjective_toPlace P

/-- Once a rational trivialization is fixed, exactly the local units may vary. -/
theorem iff_div_mem_unitIdeles (hx : IsFrameIdele L e hU x) (z : IdeleGroup k X.functionField) :
    IsFrameIdele L e hU z ↔ z / x ∈ IdeleGroup.unitIdeles k X.functionField := by
  exact hx.iff_div_mem_unitIdeles_of_surjective surjective_toPlace z

/-- Allowing different rational trivializations, equality of idele divisor classes detects
isomorphism of the two line bundles. -/
theorem nonempty_iso_iff (hx : IsFrameIdele L e hU x) {M : InvertibleSheaf X}
    {V : X.Opens} {f : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.obj.over V}
    {hV : Dense (V : Set X)} {z : IdeleGroup k X.functionField} (hz : IsFrameIdele M f hV z) :
    Nonempty (L.obj ≅ M.obj) ↔ IdeleGroup.divisorClassHom
      (Scheme.IsCurveOver.isFunctionField (k := k)) x =
        IdeleGroup.divisorClassHom (Scheme.IsCurveOver.isFunctionField (k := k)) z := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have h := Scheme.IsCurveOver.coheight_le_one (X := X) (k := k)
  have ex := Scheme.IsCurveOver.valuativeCriterion_existence k X
  let d := equivFunctionFieldDivisor ex h
  have he : Nonempty (L.obj ≅ M.obj) ↔ Nonempty
      (sheaf (d.symm (-IdeleGroup.divisor x)) ≅ sheaf (d.symm (-IdeleGroup.divisor z))) :=
    ⟨fun ⟨a⟩ => ⟨hx.isoSheaf.symm ≪≫ a ≪≫ hz.isoSheaf⟩,
      fun ⟨a⟩ => ⟨hx.isoSheaf ≪≫ a ≪≫ hz.isoSheaf.symm⟩⟩
  rw [he, nonempty_iso_sheaf_iff_linearlyEquivalent
    (isLocallyPrincipal_of_forall_coheight_le_one h _)
    (isLocallyPrincipal_of_forall_coheight_le_one h _),
    ← linearlyEquivalent_equivFunctionFieldDivisor_iff ex h
      (Scheme.IsCurveOver.isFunctionField (k := k))]
  simp only [d, AddEquiv.apply_symm_apply, ← WeilDivisor.OrderSystem.divisorClass_eq_iff,
    map_neg, neg_inj, IdeleGroup.divisorClassHom_apply, Multiplicative.ofAdd.injective.eq_iff]

/-- The ideles representing a given line bundle as the rational frame varies
are exactly the fibre of its frame idele under the divisor class map. -/
theorem exists_iff_divisorClassHom_eq (h : IsFrameIdele L e hU x)
    (z : IdeleGroup k X.functionField) :
    (∃ (W : X.Opens)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ L.obj.over W)
      (hW : Dense (W : Set X)), IsFrameIdele L t hW z) ↔
      IdeleGroup.divisorClassHom (Scheme.IsCurveOver.isFunctionField (k := k)) z =
        IdeleGroup.divisorClassHom (Scheme.IsCurveOver.isFunctionField (k := k)) x := by
  constructor
  · intro hz
    obtain ⟨_, _, _, h'⟩ := hz
    exact (h'.nonempty_iso_iff h).mp ⟨Iso.refl _⟩
  · intro hz
    rw [IdeleGroup.divisorClassHom_apply, IdeleGroup.divisorClassHom_apply,
      Multiplicative.ofAdd.injective.eq_iff, ← sub_eq_zero, ← map_sub,
      Divisor.divisorClass_eq_zero_iff] at hz
    obtain ⟨c, hc⟩ := hz
    obtain ⟨W, t, hW, ht⟩ := L.obj.exists_rationalFunction_eq_mul_rationalFunction e hU c
    refine ⟨W, t, hW, ?_⟩
    apply (InvertibleSheaf.isFrameIdele_iff L t hW z).mpr
    intro V _ u y hy
    rw [← eq_sub_iff_add_eq.mp hc, WeilDivisor.coeff_add, Divisor.coeff_principal,
      h.coeff_divisor u hy, Scheme.Modules.coe_trivializationGeneratorRationalUnit,
      Scheme.Modules.coe_trivializationGeneratorRationalUnit, ht, Place.ord_mul _ c.ne_zero]
    exact (Scheme.Modules.isUnit_rationalFunction_trivializationGenerator L.obj e hU u).ne_zero

/-- The degree is the negative sum of local generator orders weighted by residue degrees. -/
theorem eulerDegree_eq_neg_degree_divisor (hx : IsFrameIdele L e hU x) :
    L.eulerDegree k = -Divisor.degree (IdeleGroup.divisor x) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have := finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  rw [eulerDegree_eq_relativeDegree k (Scheme.IsCurveOver.coheight_le_one (k := k)) hx.isoSheaf,
    relativeDegree_equivFunctionFieldDivisor_symm, map_neg]

end IsFrameIdele
end InvertibleSheaf
end TauCeti.AlgebraicGeometry
