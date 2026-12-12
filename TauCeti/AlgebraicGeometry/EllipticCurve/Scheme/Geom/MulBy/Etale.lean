/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy
public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Etale
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# Étale multiplication on an elliptic curve over an arbitrary base

Multiplication by an integer invertible in every residue field of the base is étale on the
whole elliptic curve by the relative power-map theorem for smooth commutative group schemes.

This supplies the étaleness of multiplication needed to lift prime-to-characteristic
division points through infinitesimal thickenings.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_mulBy_left_of_forall_intCast_ne_zero`:
  multiplication by an integer invertible in every residue field is étale.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.3.1.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-- Multiplication by an integer invertible in every residue field of the base is étale
(Katz–Mazur 2.3.1). No reducedness or Noetherian hypothesis on the base is needed. -/
theorem etale_mulBy_left_of_forall_intCast_ne_zero {S : Scheme.{u}}
    (E : EllipticCurveGeom S) {n : ℤ} (hn : ∀ s : S, (n : S.residueField s) ≠ 0) :
    Etale (E.mulBy n).left := by
  have : Smooth (Over.mk E.structureMap).hom := SmoothOfRelativeDimension.smooth 1 E.structureMap
  rw [E.mulBy_eq_zpow]
  exact GroupScheme.etale_zpow_left_of_isUnit _
    ((Scheme.isUnit_intCast_top_iff_forall_residueField_ne_zero S n).mpr hn)

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
