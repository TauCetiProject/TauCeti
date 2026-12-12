/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor
import TauCeti.CategoryTheory.Yoneda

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
  (d : ℤ) {e : ℤ}
  (c : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj (op (Over.mk (𝟙 S))))

/-- The isomorphism of represented components induced by translation by a global degree-`e`
Picard section `c`. When `c` is represented by a line bundle, translation tensors with its
pullback to each test family. -/
def picardComponentTranslateIso [HasPicardComponent f d] [HasPicardComponent f (d + e)] :
    picardComponent f d ≅ picardComponent f (d + e) :=
  Functor.RepresentableBy.uniqueUpToIso
    ((picardComponentRepresentableBy f d).ofIso (relativePicardDegreeTranslateIso f d c))
    (picardComponentRepresentableBy f (d + e))

/-- Postcomposition with the represented translation classifies the translated Picard section. -/
-- Simplify before the type of the degree component is rewritten by `Subfunctor.toFunctor_obj`.
@[simp↓]
theorem picardComponentRepresentableBy_homEquiv_comp_translateIso_hom
    [HasPicardComponent f d] [HasPicardComponent f (d + e)]
    {T : Over S} (x : T ⟶ picardComponent f d) :
    (picardComponentRepresentableBy f (d + e)).homEquiv
        (x ≫ (picardComponentTranslateIso f d c).hom) =
      (relativePicardDegreeTranslateIso f d c).hom.app (op T)
        ((picardComponentRepresentableBy f d).homEquiv x) := by
  let E := (picardComponentRepresentableBy f d).ofIso (relativePicardDegreeTranslateIso f d c)
  let R' := picardComponentRepresentableBy f (d + e)
  exact (E.homEquiv_comp_uniqueUpToIso_hom R' x).trans
    (Functor.RepresentableBy.ofIso_homEquiv_apply _ _ _)

/-- Postcomposition with the inverse represented translation classifies the inversely
translated Picard section. -/
@[simp↓]
theorem picardComponentRepresentableBy_homEquiv_comp_translateIso_inv
    [HasPicardComponent f d] [HasPicardComponent f (d + e)]
    {T : Over S} (x : T ⟶ picardComponent f (d + e)) :
    (picardComponentRepresentableBy f d).homEquiv
        (x ≫ (picardComponentTranslateIso f d c).inv) =
      (relativePicardDegreeTranslateIso f d c).inv.app (op T)
        ((picardComponentRepresentableBy f (d + e)).homEquiv x) := by
  let E := (picardComponentRepresentableBy f d).ofIso (relativePicardDegreeTranslateIso f d c)
  have h := E.homEquiv_comp_uniqueUpToIso_inv (picardComponentRepresentableBy f (d + e)) x
  dsimp only [E] at h
  rw [Functor.RepresentableBy.ofIso_homEquiv_apply] at h
  simpa only [picardComponentTranslateIso, Iso.hom_inv_id_app_apply] using
    congrArg ((relativePicardDegreeTranslateIso f d c).inv.app (op T)) h

end

end TauCeti.AlgebraicGeometry
