/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Open restriction of the differential determinant

The determinant line of smooth relative differentials commutes with pullback along open
immersions over the base. The differential-sheaf comparison is induced by the canonical
cotangent map, packaged as an isomorphism of finite locally free sheaves. This compares ordinary
top forms on an open subscheme with the pullback of top forms on the ambient scheme, allowing
locally constant differential rank.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of R))]
  (f : X ⟶ Y) [IsOpenImmersion f] [f.IsOver (Spec (.of R))]

/-- Pullback along an open immersion identifies the finite locally free sheaves of smooth
relative differentials through the canonical cotangent map. -/
def relativeDifferentialsPullbackIso :
    (pullback f).obj (relativeDifferentials R Y) ≅ relativeDifferentials R X :=
  ObjectProperty.isoMk _ <|
    eqToIso (pullback_obj_obj f _) ≪≫
      (Scheme.Modules.pullback f).mapIso (eqToIso (relativeDifferentials_obj R Y)) ≪≫
      asIso (cotangentMap R f) ≪≫ eqToIso (relativeDifferentials_obj R X).symm

/-- On underlying sheaves, the differential pullback isomorphism is the canonical cotangent
map transported through the finite locally free packaging. -/
@[simp]
lemma relativeDifferentialsPullbackIso_hom_hom :
    (relativeDifferentialsPullbackIso R f).hom.hom =
      eqToHom (pullback_obj_obj f _) ≫
        (Scheme.Modules.pullback f).map (eqToHom (relativeDifferentials_obj R Y)) ≫
        cotangentMap R f ≫ eqToHom (relativeDifferentials_obj R X).symm :=
  (rfl)

/-- Pullback along an open immersion commutes with the determinant of smooth relative
differentials, including when their rank varies between connected components. -/
def relativeDifferentialsDetPullbackIso :
    (InvertibleSheaf.pullback f).obj (relativeDifferentials R Y).det ≅
      (relativeDifferentials R X).det :=
  pullbackDetIso f _ ≪≫
    (eqToIso (determinantCore_obj ⟨(pullback f).obj (relativeDifferentials R Y)⟩)).symm ≪≫
    (determinantCore X).mapIso (Core.isoMk (relativeDifferentialsPullbackIso R f)) ≪≫
    eqToIso (determinantCore_obj ⟨relativeDifferentials R X⟩)

/-- The differential determinant comparison is induced by determinant pullback and the
open-restriction isomorphism of differential sheaves. -/
lemma relativeDifferentialsDetPullbackIso_def :
    relativeDifferentialsDetPullbackIso R f =
      pullbackDetIso f _ ≪≫
        (eqToIso (determinantCore_obj ⟨(pullback f).obj (relativeDifferentials R Y)⟩)).symm ≪≫
        (determinantCore X).mapIso (Core.isoMk (relativeDifferentialsPullbackIso R f)) ≪≫
        eqToIso (determinantCore_obj ⟨relativeDifferentials R X⟩) :=
  (rfl)

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
