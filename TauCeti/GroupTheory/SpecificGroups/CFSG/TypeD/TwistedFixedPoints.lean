/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.FixedPoints
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeD.Basic

/-!
# Quadratic-field fixed points of twisted type D

The square of the Steinberg endomorphism of `²Dₙ(q)` is the entrywise `q²`-power
Frobenius. The graph automorphism and the `q`-power Frobenius commute with coefficient inclusion.
Consequently the Steinberg fixed points in the algebraic closure, and their derived central
quotient, can be computed using the spin carrier over the field of order `q²`.

## Main definitions and results

* `TauCeti.TypeTwistedDLieIndex.quadraticField` is the canonical subfield of the closure
  with `q²` elements, by `TauCeti.TypeTwistedDLieIndex.card_quadraticField`.
* `TauCeti.TypeTwistedDLieIndex.quadraticSteinberg` is the graph automorphism composed with
  Frobenius over the quadratic field.
* `TauCeti.TypeTwistedDLieIndex.quadraticFixedPointsEquiv` identifies its fixed subgroup with
  the classification index's fixed subgroup in the closure. Its matrix entries are described
  by `TauCeti.TypeTwistedDLieIndex.quadraticFixedPointsEquiv_entry`.
* `TauCeti.TypeTwistedDLieIndex.quadraticGroupEquiv` transports the derived central quotient.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §§12.2 and 14.
* AxiomMath, *CFSG*, `CFSG.RankThree.PartTwo.Census.Carrier.SpinTDGroup`, for the subsequent
  descent of the vector representation to an orthogonal form over `𝔽_q`.

The proof follows the coefficient extension argument in
`TauCeti.GroupTheory.SpecificGroups.CFSG.SpecialUnitaryFrobenius`, using the untwisted spin
carrier's Frobenius descent for the range of the coefficient inclusion.
-/

public section

noncomputable section

namespace TauCeti.TypeTwistedDLieIndex

open TypeDSpinCarrier (points pointsPresentation graphAutPoints)

variable (d : TypeTwistedDLieIndex)

local notation "n" => d.val.rank
local notation "hn" => d.toTypeDDiagramLieIndex.four_le_rank
local notation "p" => d.val.characteristic
local notation "k" => d.val.fieldExponent
local notation "K" => d.val.Closure

/-- The subfield of the closure consisting of roots of `X^(q²) - X`. -/
def quadraticField : Subfield K := frobeniusFixedSubfield K p (k * 2)

/-- The coefficient field consists of the points fixed by the `q²`-power Frobenius. -/
theorem quadraticField_def : d.quadraticField = frobeniusFixedSubfield K p (k * 2) :=
  (rfl)

/-- An element lies in the quadratic coefficient field exactly when its `q²`-th power is itself. -/
@[simp]
theorem mem_quadraticField_iff {a : K} : a ∈ d.quadraticField ↔ a ^ p ^ (k * 2) = a := by
  rw [quadraticField_def, mem_frobeniusFixedSubfield]

/-- The quadratic coefficient field has `q²` elements. -/
theorem card_quadraticField : Nat.card ↥d.quadraticField = d.val.fieldOrder ^ 2 := by
  rw [quadraticField_def, card_frobeniusFixedSubfield K p (k * 2)
    (mul_ne_zero d.val.fieldExponent_pos.ne' two_ne_zero), pow_mul,
    ← d.val.fieldOrder_eq_characteristic_pow]

/-- The coefficient field of the finite spin model is finite. -/
instance finite_quadraticField : Finite ↥d.quadraticField := by
  rw [quadraticField_def]
  exact finite_frobeniusFixedSubfield K p (k * 2)
    (mul_ne_zero d.val.fieldExponent_pos.ne' two_ne_zero)

/-- The graph automorphism composed with the `q`-power Frobenius over the quadratic field. -/
def quadraticSteinberg : points n hn ↥d.quadraticField →* points n hn ↥d.quadraticField :=
  (graphAutPoints n hn ↥d.quadraticField).toMonoidHom.comp
    (TypeDSpinCarrier.frobenius n hn p k ↥d.quadraticField)

/-- The formula for the Steinberg endomorphism over the quadratic field. -/
theorem quadraticSteinberg_def :
    d.quadraticSteinberg = (graphAutPoints n hn ↥d.quadraticField).toMonoidHom.comp
      (TypeDSpinCarrier.frobenius n hn p k ↥d.quadraticField) :=
  (rfl)

/-- Extension of coefficients from the quadratic field to the algebraic closure. -/
def quadraticInclusion :
    points n hn ↥d.quadraticField →* d.toTypeDDiagramLieIndex.AmbientGroup :=
  (pointsPresentation n hn ↥d.quadraticField).map (pointsPresentation n hn K)
    d.quadraticField.subtype

/-- The coefficient inclusion is the point map induced by the quadratic subfield embedding. -/
theorem quadraticInclusion_def :
    d.quadraticInclusion =
      (pointsPresentation n hn ↥d.quadraticField).map (pointsPresentation n hn K)
        d.quadraticField.subtype :=
  (rfl)

/-- Extending coefficients applies the quadratic subfield inclusion to each matrix entry. -/
@[simp]
theorem quadraticInclusion_entry (g : points n hn ↥d.quadraticField)
    (i j : Fin (TypeDSpinCarrier.dimension n)) :
    (((d.quadraticInclusion g :
        Matrix.GeneralLinearGroup (Fin (TypeDSpinCarrier.dimension n)) K) :
      Matrix (Fin (TypeDSpinCarrier.dimension n)) (Fin (TypeDSpinCarrier.dimension n)) K) i j) =
      d.quadraticField.subtype
        ((g : Matrix.GeneralLinearGroup (Fin (TypeDSpinCarrier.dimension n)) ↥d.quadraticField).val
          i j) := by
  rw [quadraticInclusion_def]
  exact GeneralLinear.IntegralPointsPresentation.coe_map_apply _ _ _ _ _ _

/-- Extending coefficients commutes with the two versions of the Steinberg map. -/
theorem quadraticInclusion_comp_quadraticSteinberg :
    d.quadraticInclusion.comp d.quadraticSteinberg = d.steinberg.comp d.quadraticInclusion := by
  rw [quadraticInclusion_def, quadraticSteinberg_def, steinberg_def, graphAut_def,
    TypeDDiagramLieIndex.frobenius_def, ← MonoidHom.comp_assoc,
    TypeDSpinCarrier.map_comp_graphAutPoints]
  simp only [MonoidHom.comp_assoc,
    TypeDSpinCarrier.map_comp_frobenius n hn p k ↥d.quadraticField d.quadraticField.subtype]

/-- Equality after extending coefficients to the closure implies equality over the quadratic
field. -/
theorem quadraticInclusion_injective : Function.Injective d.quadraticInclusion := by
  rw [quadraticInclusion_def]
  exact GeneralLinear.IntegralPointsPresentation.map_injective _ _
    d.quadraticField.subtype_injective

/-- The image of coefficient inclusion consists exactly of the points fixed by the square of
the Steinberg endomorphism. -/
theorem range_quadraticInclusion :
    d.quadraticInclusion.range = fixedSubgroup (d.steinberg.comp d.steinberg) := by
  rw [quadraticInclusion_def, steinberg_comp_self, quadraticField_def]
  have hrange := TypeDSpinCarrier.range_map_frobeniusFixedSubring n hn p (k * 2) K
  rw [← toSubring_frobeniusFixedSubfield K p (k * 2),
    Subfield.toSubring_subtype_eq_subtype] at hrange
  exact hrange

private theorem map_quadraticFixedPoints :
    (fixedSubgroup d.quadraticSteinberg).map d.quadraticInclusion = fixedSubgroup d.steinberg := by
  rw [d.quadraticInclusion.map_fixedSubgroup_of_injective
    d.quadraticInclusion_comp_quadraticSteinberg d.quadraticInclusion_injective,
    range_quadraticInclusion, inf_eq_right]
  exact (inf_idem _).ge.trans (fixedSubgroup_inf_fixedSubgroup_le_fixedSubgroup_comp _ _)

/-- Coefficient inclusion identifies the fixed group over the quadratic field with the fixed
group in the algebraic closure. -/
def quadraticFixedPointsEquiv : fixedSubgroup d.quadraticSteinberg ≃* d.FixedPoints :=
  ((fixedSubgroup d.quadraticSteinberg).equivMapOfInjective
    d.quadraticInclusion d.quadraticInclusion_injective).trans
      (MulEquiv.subgroupCongr d.map_quadraticFixedPoints)

@[simp]
theorem coe_quadraticFixedPointsEquiv_apply (g : fixedSubgroup d.quadraticSteinberg) :
    (d.quadraticFixedPointsEquiv g : d.toTypeDDiagramLieIndex.AmbientGroup) =
      d.quadraticInclusion (g : points n hn ↥d.quadraticField) := by
  rw [quadraticFixedPointsEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    Subgroup.coe_equivMapOfInjective_apply]

/-- Coefficient inclusion recovers the original point from its finite-field representative. -/
@[simp]
theorem quadraticInclusion_quadraticFixedPointsEquiv_symm_apply (g : d.FixedPoints) :
    d.quadraticInclusion ((d.quadraticFixedPointsEquiv.symm g :
      fixedSubgroup d.quadraticSteinberg) : points n hn ↥d.quadraticField) =
      (g : d.toTypeDDiagramLieIndex.AmbientGroup) := by
  rw [← coe_quadraticFixedPointsEquiv_apply, MulEquiv.apply_symm_apply]

/-- At each matrix entry the fixed-point equivalence is the subfield inclusion. -/
theorem quadraticFixedPointsEquiv_entry (g : fixedSubgroup d.quadraticSteinberg)
    (i j : Fin (TypeDSpinCarrier.dimension n)) :
    (((d.quadraticFixedPointsEquiv g : d.toTypeDDiagramLieIndex.AmbientGroup) :
        Matrix.GeneralLinearGroup (Fin (TypeDSpinCarrier.dimension n)) K) :
      Matrix (Fin (TypeDSpinCarrier.dimension n)) (Fin (TypeDSpinCarrier.dimension n)) K) i j =
      d.quadraticField.subtype
        (((g : points n hn ↥d.quadraticField) :
          Matrix.GeneralLinearGroup (Fin (TypeDSpinCarrier.dimension n)) ↥d.quadraticField).val
          i j) := by
  rw [coe_quadraticFixedPointsEquiv_apply, quadraticInclusion_entry]

/-- The derived central quotient can be computed on the Steinberg fixed group over the quadratic
field. -/
def quadraticGroupEquiv :
    DerivedCentralQuotient (fixedSubgroup d.quadraticSteinberg) ≃* d.Group :=
  DerivedCentralQuotient.congr d.quadraticFixedPointsEquiv

@[simp]
theorem quadraticGroupEquiv_mk (g : commutator ↥(fixedSubgroup d.quadraticSteinberg)) :
    d.quadraticGroupEquiv (g : DerivedCentralQuotient (fixedSubgroup d.quadraticSteinberg)) =
      (MulEquiv.commutatorCongr d.quadraticFixedPointsEquiv g : d.Group) :=
  DerivedCentralQuotient.congr_mk _ _

end TauCeti.TypeTwistedDLieIndex
