/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange

/-!
# Derived étale exchange for a composite direct image

For two composable scheme morphisms, the exchange map for their composite can be computed
by exchanging each direct image in turn. This complements
`smallEtaleTotalDirectImageBaseChangeMap_paste`, which composes the base changes instead.
Both squares need only commute. In particular the formula can be used before establishing
any base-change isomorphism.

We use Mathlib's `conjugateIsoEquiv` to compare the direct images and `mateEquiv_hcomp`
to transport pasting across the derived adjunctions.
-/

public noncomputable section

open CategoryTheory DerivedCategory

universe u w₁ w₂ w₃ w₄ w₅ w₆

namespace AlgebraicGeometry.Scheme.Hom

variable {Λ : Type u} [Ring Λ] {X Y Z : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The total direct image of a composite, compared with the successive total direct
images by conjugation of the inverse-image composition isomorphism. -/
def smallEtaleTotalDirectImageComp :
    (f ≫ g).smallEtaleTotalDirectImage Λ ≅
      f.smallEtaleTotalDirectImage Λ ⋙ g.smallEtaleTotalDirectImage Λ :=
  conjugateIsoEquiv ((f ≫ g).smallEtaleDerivedAdjunction Λ)
    ((g.smallEtaleDerivedAdjunction Λ).comp (f.smallEtaleDerivedAdjunction Λ))
    (f.smallEtaleDerivedPullbackComp g).symm

/-- The forward comparison is conjugate to recombining the two inverse images. -/
theorem smallEtaleTotalDirectImageComp_hom :
    (f.smallEtaleTotalDirectImageComp (Λ := Λ) g).hom =
      conjugateEquiv ((f ≫ g).smallEtaleDerivedAdjunction Λ)
        ((g.smallEtaleDerivedAdjunction Λ).comp (f.smallEtaleDerivedAdjunction Λ))
        (f.smallEtaleDerivedPullbackComp g).inv := (rfl)

/-- The inverse comparison is conjugate to splitting the composite inverse image. -/
theorem smallEtaleTotalDirectImageComp_inv :
    (f.smallEtaleTotalDirectImageComp (Λ := Λ) g).inv =
      conjugateEquiv ((g.smallEtaleDerivedAdjunction Λ).comp (f.smallEtaleDerivedAdjunction Λ))
        ((f ≫ g).smallEtaleDerivedAdjunction Λ)
        (f.smallEtaleDerivedPullbackComp g).hom := (rfl)

variable {X' Y' Z' : Scheme.{u}}
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₅} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₆} (Sheaf (smallEtaleTopology Z') (ModuleCat.{u} Λ))]
  (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (p : X' ⟶ X) (q : Y' ⟶ Y) (r : Z' ⟶ Z)
  (h : f' ≫ q = p ≫ f) (k : g' ≫ r = q ≫ g)

/-- Pasting along the common inverse image along `q` gives the comparison for the
outer rectangle with sides `f ≫ g` and `f' ≫ g'`. -/
theorem smallEtaleDerivedPullbackSquareIso_hom_comp :
    ((f ≫ g).smallEtaleDerivedPullbackSquareIso (Λ := Λ) r (f' ≫ g') p
      (CommSq.horiz_comp ⟨h⟩ ⟨k⟩).w).hom =
      ((TwoSquare.vComp
        (g.smallEtaleDerivedPullbackSquareIso (Λ := Λ) r g' q k).hom
        (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) q f' p h).hom).whiskerRight
          (f'.smallEtaleDerivedPullbackComp (Λ := Λ) g').hom).whiskerLeft
          (f.smallEtaleDerivedPullbackComp (Λ := Λ) g).inv := by
  -- Transpose the rectangle so that its long edges are successive base changes.
  have e := smallEtaleDerivedPullbackSquareIso_hom_paste (Λ := Λ)
    r q p g g' f f' k.symm h.symm
  simp only [← smallEtaleDerivedPullbackSquareIso_symm (f ≫ g) r (f' ≫ g') p
      (CommSq.horiz_comp ⟨h⟩ ⟨k⟩).w,
    ← smallEtaleDerivedPullbackSquareIso_symm g r g' q k,
    ← smallEtaleDerivedPullbackSquareIso_symm f q f' p h, Iso.symm_hom] at e
  rw [← cancel_epi ((f ≫ g).smallEtaleDerivedPullbackSquareIso (Λ := Λ) r (f' ≫ g') p
    (CommSq.horiz_comp ⟨h⟩ ⟨k⟩).w).inv, Iso.inv_hom_id, e]
  ext K : 2
  simp [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc]

/-- Exchange for a composite direct image is the horizontal paste of the exchanges for
its factors, transported by the direct-image composition isomorphisms. -/
theorem smallEtaleTotalDirectImageBaseChangeMap_comp :
    (f ≫ g).smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) r (f' ≫ g') p
      (CommSq.horiz_comp ⟨h⟩ ⟨k⟩).w =
      ((TwoSquare.hComp
        (f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) q f' p h)
        (g.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) r g' q k)).whiskerBottom
          (f'.smallEtaleTotalDirectImageComp (Λ := Λ) g').inv).whiskerTop
          (f.smallEtaleTotalDirectImageComp (Λ := Λ) g).hom := by
  simp only [smallEtaleTotalDirectImageBaseChangeMap_def,
    smallEtaleDerivedPullbackSquareIso_hom_comp (Λ := Λ) f g f' g' p q r h k,
    smallEtaleTotalDirectImageComp_hom, smallEtaleTotalDirectImageComp_inv]
  rw [conjugateEquiv_mateEquiv_vcomp _
      ((g.smallEtaleDerivedAdjunction Λ).comp (f.smallEtaleDerivedAdjunction Λ)),
    mateEquiv_conjugateEquiv_vcomp _
      ((g'.smallEtaleDerivedAdjunction Λ).comp (f'.smallEtaleDerivedAdjunction Λ)),
    mateEquiv_hcomp]

end AlgebraicGeometry.Scheme.Hom
