/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.Minimal
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.RegularModel
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Numerical.Basic

/-!
# Exceptional components and numerical `(-1)`-indices

A reduced component of the special fibre of a regular model is an exceptional curve of the first
kind exactly when its numerical index has genus zero and self-intersection minus its weight.
The weight is the degree of the component's constant field over the residue field, so the criterion
does not require the component to have a point rational over the residue field of the base.

This connects the possible exceptional-curve contractions of a regular model with the
`(-1)`-indices of its numerical type, as in
[Stacks, Section 55.9](https://stacks.math.columbia.edu/tag/0C5Y).

## References

* [The Stacks Project, Section 55.9](https://stacks.math.columbia.edu/tag/0C5Y), for the
  numerical type of a regular model, and
  [Tag 0C76](https://stacks.math.columbia.edu/tag/0C76) for `(-1)`-indices.
* [The Stacks Project, Lemma 55.11.5 (Tag 0CA6)](https://stacks.math.columbia.edu/tag/0CA6),
  comparing minimal models with minimal numerical types componentwise.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.3.1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X]
  [TauCeti.AlgebraicGeometry.IsRegular X] [IsProper toBase] [Flat toBase]
  (hX : ∀ x : X, coheight x ≤ 2) (hη : toBase (genericPoint X) ≠ closedPoint R)
  (hC : toBase.HasFiniteDimensionalSpecialFiberComponentTrivialCohomologyOne)
  {π : R} (hπ : maximalIdeal R = Ideal.span {π})
  (hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint R}))

/-- A special-fibre component of a regular model, with its reduced structure, is an
exceptional curve of the first kind exactly when its numerical index has genus zero and
self-intersection minus its weight. This is the componentwise criterion in the proof of
[Stacks, Lemma 55.11.5 (Tag 0CA6)](https://stacks.math.columbia.edu/tag/0CA6). -/
theorem isMinusOneIndex_specialFiberNumericalType_iff
    (i : (toBase.specialFiberNumericalType hX hη hC hπ hconn).Component) :
    (toBase.specialFiberNumericalType hX hη hC hπ hconn).IsMinusOneIndex i ↔
      (vanishingIdeal ⟨closure {(i.val : X)},
        isClosed_closure⟩).IsExceptionalCurveOfFirstKind := by
  let T := toBase.specialFiberNumericalType hX hη hC hπ hconn
  let x : CodimensionOnePoint X := i.val
  have hc := toBase.base_eq_closedPoint_of_specialFiberNumericalType hX hη hC hπ hconn i
  let E := vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩
  let hF := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc
  let := subschemeOverResidueField hF
  have : IsProper (E.subscheme ↘ Spec (.of (ResidueField R))) :=
    isProper_subschemeOverResidueField hF
  have hdim :=
    (relativeDimensionLE_iff_of_subsingleton (E.subscheme ↘ Spec (.of (ResidueField R)))).mp
      (toBase.relativeDimensionLE_subscheme_vanishingIdeal_closure_singleton hX
        (coheight_ne_zero.mp (x.property.trans_ne one_ne_zero)) hc)
  let hE : E.IsEffectiveCartier :=
    Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton x.property
  have hdiag : T.intersection i i = LineBundleClass.intersectionNumber (ResidueField R)
      E.subschemeι (LineBundleClass.mk hE.toInvertibleSheaf)⁻¹ :=
    (congrFun₂ (toBase.specialFiberNumericalType_intersection hX hη hC hπ hconn) i i).trans
      (toBase.specialFiberIntersectionMatrix_apply hη i i)
  have hw := (toBase.specialFiberNumericalType_weight hX hη hC hπ hconn i).trans
    (toBase.specialFiberWeight_def hc)
  have hg := toBase.specialFiberNumericalType_weight_mul_genus hX hη hC hπ hconn i
  rw [hE.isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_selfIntersection
      (k := ResidueField R) hdim, NumericalType.isMinusOneIndex_iff, hdiag, hw, ← hg]
  exact and_congr_left' (by simp)

end AlgebraicGeometry.Scheme.Hom

end
