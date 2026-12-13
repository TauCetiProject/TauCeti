/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.FieldTheory.FunctionField.Place.Adic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Places attached to points with discrete valuation ring stalks

Let `X` be an integral scheme over a field `k`. When the local ring at a point `x` is a discrete
valuation ring, its normalized valuation on the function field of `X` is a place of
`X.functionField / k`. This file constructs that place and identifies its valuation ring, residue
field, and degree with the scheme-theoretic local ring, residue field, and residue degree at `x`.

This is the geometric half of the dictionary between the points of a curve and the places of its
function field: it lets local data at a point of a scheme — integrality, residues, degrees — be
computed with the valuation-theoretic API for places, and conversely.

## Main definitions and results

* `Scheme.toPlace`: the normalized place attached to a point with discrete valuation ring stalk.
* `Scheme.stalkToPlaceIntegersAlgEquiv`: the stalk at `x` is the valuation ring of that place.
* `Scheme.exists_stalkRingEquiv_of_toPlace_eq`: points with the same place have isomorphic stalks,
  compatibly with the maps to the function field.
* `Scheme.toPlaceResidueFieldAlgEquiv`: the residue field of the scheme point is the residue
  field of its place.
* `Scheme.toPlace_degree_eq_residueDegree`: the degree of the place is the scheme-theoretic
  residue degree of `x`.
* `Scheme.isIntegrallyClosedIn_functionField_of_residueDegree_eq_one`: a point of residue degree
  one with discrete valuation ring stalk forces `k` to be integrally closed in `k(X)`.
* `Scheme.isIntegrallyClosedIn_functionField_of_section`: in particular, so does a `k`-rational
  point with discrete valuation ring stalk.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter I, Section 6.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Chapter 7.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))]

/-- The normalized place of the function field attached to a point with discrete valuation ring
as its stalk. -/
def _root_.AlgebraicGeometry.Scheme.toPlace (X : Scheme.{u}) (x : X)
    [IsIntegral X] [X.Over (Spec (.of k))]
    [IsDiscreteValuationRing (X.presheaf.stalk x)] : Place k X.functionField :=
  Place.ofPrime k X.functionField
    (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x))

/-- The valuation of the place attached to `x` is the normalized valuation of the maximal ideal
of the discrete valuation ring `𝒪_{X,x}`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.toPlace_valuation (X : Scheme.{u}) [IsIntegral X]
    [X.Over (Spec (.of k))] (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    (X.toPlace (k := k) x).valuation =
      (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation X.functionField :=
  Place.valuation_ofPrime k X.functionField _

/-- The canonical inclusion of the stalk into the function field lands in the valuation ring of
the place attached to the point. -/
theorem _root_.AlgebraicGeometry.Scheme.algebraMap_stalk_mem_toPlace_integers (X : Scheme.{u})
    [IsIntegral X] [X.Over (Spec (.of k))] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    ∀ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a ∈
      (X.toPlace (k := k) x).integers := by
  simpa only [Scheme.toPlace] using
    (Place.algebraMap_mem_integers_ofPrime k X.functionField
      (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)))

/-- The valuation ring defining the place is the valuation subring of the normalized maximal-ideal
valuation of the stalk. -/
theorem _root_.AlgebraicGeometry.Scheme.toPlace_integers (X : Scheme.{u}) [IsIntegral X]
    [X.Over (Spec (.of k))] (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    (X.toPlace (k := k) x).integers =
      ((IsDiscreteValuationRing.maximalIdeal
        (X.presheaf.stalk x)).valuation X.functionField).valuationSubring := by
  ext f
  rw [Place.mem_integers_iff, Scheme.toPlace_valuation, Valuation.mem_valuationSubring_iff]

/-- A rational function is integral at the place attached to `x` exactly when it comes from the
stalk `𝒪_{X,x}`. Thus the valuation ring of `X.toPlace x` is the image of the local ring in the
function field. -/
theorem _root_.AlgebraicGeometry.Scheme.mem_toPlace_integers_iff_exists_stalk (X : Scheme.{u})
    [IsIntegral X] [X.Over (Spec (.of k))] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (f : X.functionField) :
    f ∈ (X.toPlace (k := k) x).integers ↔
      ∃ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a = f := by
  rw [Scheme.toPlace_integers (k := k), ← ValuationSubring.mem_toSubring,
    ← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
      (A := X.presheaf.stalk x) (K := X.functionField),
    Subring.mem_map]
  simp

/-- The stalk at a point with discrete valuation ring stalk is canonically the valuation ring of
its associated place. -/
def _root_.AlgebraicGeometry.Scheme.stalkToPlaceIntegersAlgEquiv (X : Scheme.{u}) [IsIntegral X]
    [X.Over (Spec (.of k))] (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    X.presheaf.stalk x ≃ₐ[k] (X.toPlace (k := k) x).integers :=
  AlgEquiv.ofCommutes
    (e := (IsDiscreteValuationRing.equivValuationSubring
      (A := X.presheaf.stalk x) (K := X.functionField)).trans
        (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
          (Scheme.toPlace_integers (k := k) X x).symm))) fun c ↦
        Subtype.ext (IsScalarTower.algebraMap_apply k (X.presheaf.stalk x) X.functionField c).symm

/-- The stalk-to-valuation-ring equivalence is the canonical inclusion into the function field. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.coe_stalkToPlaceIntegersAlgEquiv (X : Scheme.{u})
    [IsIntegral X] [X.Over (Spec (.of k))] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (a : X.presheaf.stalk x) :
    ((X.stalkToPlaceIntegersAlgEquiv (k := k) x a :
      (X.toPlace (k := k) x).integers) : X.functionField) =
      algebraMap (X.presheaf.stalk x) X.functionField a := by
  -- Mathlib has no coercion lemma for `IsDiscreteValuationRing.equivValuationSubring`, so it is
  -- unfolded into its constituent equivalences, each of which has one.
  simp only [Scheme.stalkToPlaceIntegersAlgEquiv, AlgEquiv.ofCommutes_apply,
    RingEquiv.trans_apply, IsDiscreteValuationRing.equivValuationSubring]
  rw [RingEquiv.coe_subringCongr_apply, RingEquiv.coe_subringCongr_apply,
    Subring.coe_equivMapOfInjective_apply, Subring.topEquiv_symm_apply_coe]

/-- Two points with discrete valuation ring stalks and the same function-field place have
isomorphic stalks, by an isomorphism compatible with the maps to the function field. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_stalkRingEquiv_of_toPlace_eq (X : Scheme.{u})
    [IsIntegral X] [X.Over (Spec (.of k))] {x y : X}
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (X.presheaf.stalk y)]
    (h : X.toPlace (k := k) x = X.toPlace (k := k) y) :
    ∃ e : X.presheaf.stalk y ≃+* X.presheaf.stalk x, ∀ a : X.presheaf.stalk y,
      algebraMap (X.presheaf.stalk x) X.functionField (e a) =
        algebraMap (X.presheaf.stalk y) X.functionField a := by
  -- Identify the two stalks through their common valuation subring.
  let ex := X.stalkToPlaceIntegersAlgEquiv (k := k) x
  let ey := X.stalkToPlaceIntegersAlgEquiv (k := k) y
  refine ⟨ey.toRingEquiv.trans ((RingEquiv.subringCongr
    (congrArg (fun p : Place k X.functionField ↦ p.integers.toSubring) h.symm)).trans
      ex.symm.toRingEquiv), fun a ↦ ?_⟩
  rw [← X.coe_stalkToPlaceIntegersAlgEquiv (k := k) x,
    ← X.coe_stalkToPlaceIntegersAlgEquiv (k := k) y]
  simp only [ex, ey, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.apply_symm_apply]
  exact RingEquiv.coe_subringCongr_apply _ _

/-- The residue field of a point with discrete valuation ring stalk is canonically the residue
field of its place. Both are the stalk modulo its maximal ideal; the right-hand description is
the general residue field computation for `Place.ofPrime`. -/
def _root_.AlgebraicGeometry.Scheme.toPlaceResidueFieldAlgEquiv (X : Scheme.{u}) [IsIntegral X]
    [X.Over (Spec (.of k))] (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    X.residueField x ≃ₐ[k] (X.toPlace (k := k) x).ResidueField :=
  Place.quotientAlgEquivResidueFieldOfPrime k X.functionField
    (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x))

/-- The residue-field equivalence sends the residue class of a stalk element to its residue at
the associated place. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.toPlaceResidueFieldAlgEquiv_mk (X : Scheme.{u})
    [IsIntegral X] [X.Over (Spec (.of k))] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (a : X.presheaf.stalk x) :
    X.toPlaceResidueFieldAlgEquiv (k := k) x
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) a) =
      IsLocalRing.residue (X.toPlace (k := k) x).integers
        (X.stalkToPlaceIntegersAlgEquiv (k := k) x a) := by
  have h := Place.quotientAlgEquivResidueFieldOfPrime_mk k X.functionField
    (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)) a
  rw [Place.algebraMap_residueField] at h
  refine h.trans (congrArg (IsLocalRing.residue _) ?_)
  apply Subtype.ext
  exact (Scheme.coe_stalkToPlaceIntegersAlgEquiv (k := k) X x a).symm

/-- The residue-field equivalence sends the residue at `x` of a germ to its residue at the
associated place. This is `Scheme.toPlaceResidueFieldAlgEquiv_mk` for the scheme residue map
`X.residue x`, which is by definition the quotient map by the maximal ideal of the stalk. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.toPlaceResidueFieldAlgEquiv_residue (X : Scheme.{u})
    [IsIntegral X] [X.Over (Spec (.of k))] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (a : X.presheaf.stalk x) :
    X.toPlaceResidueFieldAlgEquiv (k := k) x (X.residue x a) =
      IsLocalRing.residue (X.toPlace (k := k) x).integers
        (X.stalkToPlaceIntegersAlgEquiv (k := k) x a) :=
  X.toPlaceResidueFieldAlgEquiv_mk x a

/-- The degree of the place attached to `x` is the degree of the scheme-theoretic residue field
`κ(x)` over the base field. -/
theorem _root_.AlgebraicGeometry.Scheme.toPlace_degree (X : Scheme.{u}) [IsIntegral X]
    [X.Over (Spec (.of k))] (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    (X.toPlace (k := k) x).degree = Module.finrank k (X.residueField x) :=
  Place.degree_ofPrime k X.functionField
    (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x))

/-- The degree of the place attached to `x` is the scheme-theoretic residue degree of `x` over
the base field. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.toPlace_degree_eq_residueDegree (X : Scheme.{u})
    [IsIntegral X] [X.Over (Spec (.of k))] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    (X.toPlace (k := k) x).degree = (X ↘ Spec (.of k)).residueDegree x := by
  rw [Scheme.toPlace_degree, X.residueDegree_over_eq_finrank]

/-- **A point of residue degree one forces exact constants.** If the stalk of `X` at `x` is a
discrete valuation ring and `x` has residue degree one over `k`, then `k` is integrally closed in
the function field `k(X)`. This is the scheme form of
`TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one` for the place attached to `x`. -/
theorem _root_.AlgebraicGeometry.Scheme.isIntegrallyClosedIn_functionField_of_residueDegree_eq_one
    (X : Scheme.{u}) [IsIntegral X] [X.Over (Spec (.of k))] {x : X}
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (hx : (X ↘ Spec (.of k)).residueDegree x = 1) :
    IsIntegrallyClosedIn k X.functionField :=
  (X.toPlace (k := k) x).isIntegrallyClosedIn_of_degree_eq_one
    (by rw [Scheme.toPlace_degree_eq_residueDegree, hx])

/-- **A rational point forces exact constants.** If `s` is a `k`-rational point of `X` and the
stalk of `X` at its image `x = s y` is a discrete valuation ring, then `k` is integrally closed in
the function field `k(X)`. The image is passed as a point `x` with `x = s y` so that the stalk
instance can come from a codimension-one point whose underlying point is `s y`. -/
theorem _root_.AlgebraicGeometry.Scheme.isIntegrallyClosedIn_functionField_of_section
    (X : Scheme.{u}) [IsIntegral X] [X.Over (Spec (.of k))] {s : Spec (.of k) ⟶ X}
    (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) {y : Spec (.of k)} {x : X} (hx : x = s y)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    IsIntegrallyClosedIn k X.functionField :=
  X.isIntegrallyClosedIn_functionField_of_residueDegree_eq_one (x := x)
    (by rw [hx]; exact residueDegree_eq_one_of_section hs y)

end

end AlgebraicGeometry

end TauCeti
