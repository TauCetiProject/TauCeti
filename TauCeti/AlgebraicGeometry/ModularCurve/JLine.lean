/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant

/-!
# The relative j-line

The classifying morphism to the affine line over a ring records both the structure map and
the geometric j-invariant. It commutes with base change.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

variable {R : Type u} [CommRing R] {S : Scheme.{u}} (E : EllipticCurveGeom S)
  (s : S ⟶ Spec (.of R))

/-- The point of the relative affine line with coordinate the j-invariant of the family. -/
noncomputable def toJLine : S ⟶ Spec (.of R[X]) :=
  S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (eval₂RingHom ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop).hom E.j))

/-- Pullback along the classifying map evaluates a polynomial at the j-invariant. -/
@[simp] theorem toJLine_appTop (p : R[X]) :
    (E.toJLine s).appTop ((Scheme.ΓSpecIso (.of R[X])).inv p) =
      p.eval₂ ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop).hom E.j := by
  let φ := CommRingCat.ofHom (eval₂RingHom ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop).hom E.j)
  have h : (Scheme.ΓSpecIso (.of R[X])).inv ≫ (E.toJLine s).appTop = φ := by
    rw [toJLine, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
      Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom h p

/-- The classifying morphism lies over the coefficient ring. -/
@[reassoc (attr := simp)] theorem toJLine_comp :
    E.toJLine s ≫ Spec.map (CommRingCat.ofHom (C : R →+* R[X])) = s := by
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of R)).inv).mp
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  apply ConcreteCategory.hom_ext
  intro x
  exact (E.toJLine_appTop s (C x)).trans (eval₂_C ..)

variable {E} {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {f : S' ⟶ S}
  {g : E'.carrier ⟶ E.carrier}

/-- Compatibility of the relative j-invariant with pointed pullback squares. -/
@[reassoc] theorem comp_toJLine (hg : IsPullback g E'.structureMap E.structureMap f)
    (h0 : E'.zero ≫ g = f ≫ E.zero) :
    f ≫ E.toJLine s = E'.toJLine (f ≫ s) := by
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of R[X])).inv).mp
  apply ConcreteCategory.hom_ext
  intro p
  rw [Scheme.Hom.comp_appTop]
  refine (congrArg (fun z ↦ f.appTop z) (E.toJLine_appTop s p)).trans
    (Eq.trans ?_ (E'.toJLine_appTop (f ≫ s) p).symm)
  rw [Polynomial.hom_eval₂, appTop_j_of_isPullback hg h0]
  congr 1

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
