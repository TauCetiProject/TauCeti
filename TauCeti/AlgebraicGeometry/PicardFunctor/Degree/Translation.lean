/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic

/-!
# Translation of represented Picard degree components

A global Picard section of degree `e` induces an isomorphism between the representatives of
degree `d` and degree `d + e`. For the class of a line bundle, this is tensoring with its
pullback to each test family.

See Kleiman, *The Picard scheme*, Sections 9.2 and 9.4.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  (d : ℤ) {e : ℤ} (d' : ℤ) (h : d + e = d')
  (c : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj (op (Over.mk (𝟙 S))))

/-- The isomorphism of represented components induced by translation by a global degree-`e`
Picard section `c`. When `c` is represented by a line bundle, translation tensors with its
pullback to each test family. -/
def picardComponentTranslateIso [HasPicardComponent f d] [HasPicardComponent f d'] :
    picardComponent f d ≅ picardComponent f d' := by
  let R := picardComponentRepresentableBy f d
  let R' := picardComponentRepresentableBy f d'
  let i := relativePicardDegreeTranslateIso f d d' h c
  exact
    { hom := R.homOfNatTrans R' i.hom
      inv := R'.homOfNatTrans R i.inv
      hom_inv_id := by
        rw [← R.homOfNatTrans_comp R' R, i.hom_inv_id, R.homOfNatTrans_id]
      inv_hom_id := by
        rw [← R'.homOfNatTrans_comp R R', i.inv_hom_id, R'.homOfNatTrans_id] }

/-- Postcomposition with the represented translation classifies the translated Picard section. -/
-- Simplify before the type of the degree component is rewritten by `Subfunctor.toFunctor_obj`.
@[simp↓]
theorem picardComponentRepresentableBy_homEquiv_comp_picardComponentTranslateIso_hom
    [HasPicardComponent f d] [HasPicardComponent f d']
    {T : Over S} (x : T ⟶ picardComponent f d) :
    (picardComponentRepresentableBy f d').homEquiv
        (x ≫ (picardComponentTranslateIso f d d' h c).hom) =
      (relativePicardDegreeTranslateIso f d d' h c).hom.app (op T)
        ((picardComponentRepresentableBy f d).homEquiv x) := by
  let R := picardComponentRepresentableBy f d
  let R' := picardComponentRepresentableBy f d'
  let i := relativePicardDegreeTranslateIso f d d' h c
  exact R.homEquiv_comp_homOfNatTrans R' i.hom x

/-- Postcomposition with the inverse represented translation classifies the inversely
translated Picard section. -/
@[simp↓]
theorem picardComponentRepresentableBy_homEquiv_comp_picardComponentTranslateIso_inv
    [HasPicardComponent f d] [HasPicardComponent f d']
    {T : Over S} (x : T ⟶ picardComponent f d') :
    (picardComponentRepresentableBy f d).homEquiv
        (x ≫ (picardComponentTranslateIso f d d' h c).inv) =
      (relativePicardDegreeTranslateIso f d d' h c).inv.app (op T)
        ((picardComponentRepresentableBy f d').homEquiv x) := by
  let R := picardComponentRepresentableBy f d
  let R' := picardComponentRepresentableBy f d'
  let i := relativePicardDegreeTranslateIso f d d' h c
  exact R'.homEquiv_comp_homOfNatTrans R i.inv x

end

end TauCeti.AlgebraicGeometry
