/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Pullback

/-!
# Pullback on the degree-zero components of the Picard scheme

For smooth proper families with geometrically connected curve fibres, the represented
degree-zero pullback preserves the canonical group laws on the Picard components.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X Y : Over S}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
  [IsProper Y.hom] [SmoothOfRelativeDimension 1 Y.hom] [GeometricallyConnected Y.hom]

/-- Pullback of degree-zero classes induces a map on the canonical Picard components. -/
noncomputable def picardComponentZeroPullback
    [HasPicardComponent X.hom 0] [HasPicardComponent Y.hom 0] (h : X ⟶ Y) :
    picardComponent Y.hom 0 ⟶ picardComponent X.hom 0 :=
  relativePicardDegreeZeroRepresentedPullback h
    (picardComponentZeroAddRepresentableBy X.hom) (picardComponentZeroAddRepresentableBy Y.hom)

/-- Pullback on the canonical degree-zero Picard components is a group homomorphism. -/
instance isMonHom_picardComponentZeroPullback
    [HasPicardComponent X.hom 0] [HasPicardComponent Y.hom 0] (h : X ⟶ Y) :
    IsMonHom (picardComponentZeroPullback h) := by
  have hm := isMonHom_relativePicardDegreeZeroRepresentedPullback h
    (picardComponentZeroAddRepresentableBy X.hom) (picardComponentZeroAddRepresentableBy Y.hom)
  rw [← picardComponentZeroCommGrpObj_eq X.hom, ← picardComponentZeroCommGrpObj_eq Y.hom] at hm
  exact hm

/-- Pullback by the identity is the identity of the degree-zero component. -/
@[simp]
theorem picardComponentZeroPullback_id [HasPicardComponent X.hom 0] :
    picardComponentZeroPullback (𝟙 X) = 𝟙 (picardComponent X.hom 0) :=
  relativePicardDegreeZeroRepresentedPullback_id (picardComponentZeroAddRepresentableBy X.hom)

/-- Pullback on degree-zero Picard components reverses composition. -/
theorem picardComponentZeroPullback_comp {Z : Over S}
    [IsProper Z.hom] [SmoothOfRelativeDimension 1 Z.hom] [GeometricallyConnected Z.hom]
    [HasPicardComponent X.hom 0] [HasPicardComponent Y.hom 0] [HasPicardComponent Z.hom 0]
    (h : X ⟶ Y) (k : Y ⟶ Z) :
    picardComponentZeroPullback (h ≫ k) =
      picardComponentZeroPullback k ≫ picardComponentZeroPullback h :=
  relativePicardDegreeZeroRepresentedPullback_comp h k
    (picardComponentZeroAddRepresentableBy X.hom) (picardComponentZeroAddRepresentableBy Y.hom)
    (picardComponentZeroAddRepresentableBy Z.hom)

/-- On test points, pullback computes the section of the degree-zero Picard sheaf. -/
@[simp↓]
theorem picardComponentZeroAddRepresentableBy_homEquiv_comp_picardComponentZeroPullback
    [HasPicardComponent X.hom 0] [HasPicardComponent Y.hom 0]
    (h : X ⟶ Y) {T : Over S} (a : T ⟶ picardComponent Y.hom 0) :
    (picardComponentZeroAddRepresentableBy X.hom).homEquiv (a ≫ picardComponentZeroPullback h) =
      (relativePicardDegreeZeroFppfSheafPullback h).hom.app (op T)
        ((picardComponentZeroAddRepresentableBy Y.hom).homEquiv a) :=
  homEquiv_comp_relativePicardDegreeZeroRepresentedPullback h
    (picardComponentZeroAddRepresentableBy X.hom) (picardComponentZeroAddRepresentableBy Y.hom) a

/-- On test points, the map of components computes pullback of the underlying Picard class. -/
@[simp↓]
theorem picardComponentRepresentableBy_homEquiv_comp_picardComponentZeroPullback_val
    [HasPicardComponent X.hom 0] [HasPicardComponent Y.hom 0]
    (h : X ⟶ Y) {T : Over S} (a : T ⟶ picardComponent Y.hom 0) :
    ((picardComponentRepresentableBy X.hom 0).homEquiv
      (a ≫ picardComponentZeroPullback h)).val =
      (relativePicardFppfSheafPullback h).hom.app (op T)
        ((picardComponentRepresentableBy Y.hom 0).homEquiv a).val := by
  rw [← relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroAddRepresentableBy_homEquiv,
    ← relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroAddRepresentableBy_homEquiv,
    picardComponentZeroAddRepresentableBy_homEquiv_comp_picardComponentZeroPullback]
  exact relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafPullback h _ _

end TauCeti.AlgebraicGeometry
