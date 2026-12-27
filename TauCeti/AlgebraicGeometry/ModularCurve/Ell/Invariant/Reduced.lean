/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GeometricJ
public import TauCeti.AlgebraicGeometry.Scheme.HomExt
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell

/-!
# Natural invariants of elliptic curves over reduced schemes

When the base is reduced, the value of any natural invariant of elliptic curves in a
scheme is determined by the geometric j-invariant.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllObj

variable {B T : Scheme.{u}}

/-- On a reduced base, elliptic curves with the same j-invariant have equal values under every
scheme-valued natural invariant of the elliptic moduli problem. -/
theorem invariant_eq_of_j_eq {S : Scheme.{u}} [IsReduced S]
    (t : ∀ X : EllObj B, X.base ⟶ T) (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (s : S ⟶ B) {E F : EllipticCurveGeom S} (hj : E.j = F.j) :
    t ⟨S, s, E⟩ = t ⟨S, s, F⟩ := by
  apply Scheme.Hom.ext_of_fromSpecAlgebraicClosure_eq
  intro x
  let g := S.fromSpecAlgebraicClosure x
  let Z (C : EllipticCurveGeom S) : EllObj B :=
    ⟨_, g ≫ s, C.baseChange g⟩
  have hJ : (E.baseChange g).j = (F.baseChange g).j := by simp [hj]
  obtain ⟨e, he, h0⟩ := (EllipticCurveGeom.j_eq_iff_exists_iso _ _).mp hJ
  have hXY : t (Z F) = t (Z E) := by
    simpa only [isoOfPointedIso_hom_base, Category.id_comp] using
      ht (isoOfPointedIso (g ≫ s) e he h0).hom
  exact (comp_invariant_baseChange t ht E g (s := s) rfl).trans
    (hXY.symm.trans (comp_invariant_baseChange t ht F g (s := s) rfl).symm)

end TauCeti.AlgebraicGeometry.EllObj
