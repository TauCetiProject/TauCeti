/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# Inverse image along an étale morphism and change of coefficients

Let `R : A ⥤ B` be a functor between coefficient categories which sends étale sheaves to étale
sheaves. For an étale morphism `j : X ⟶ Y`, the inverse image `j^*` is restriction to étale
`X`-schemes (`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackIsoMapPushforward`), so it commutes
with applying `R` sectionwise. No sheafification is involved, and `R` need not be an adjoint.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.sheafComposeCompSmallEtalePullbackIso`: inverse image along an étale
  morphism commutes with `R`. Its components are computed by
  `AlgebraicGeometry.Scheme.Hom.sheafComposeCompSmallEtalePullbackIso_hom_app` and
  `AlgebraicGeometry.Scheme.Hom.sheafComposeCompSmallEtalePullbackIso_inv_app`.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] {A B : Type*} [Category* A] [Category* B]
  (R : A ⥤ B) [(smallEtaleTopology X).HasSheafCompose R] [(smallEtaleTopology Y).HasSheafCompose R]

/-- Inverse image along an étale morphism `j` commutes with the functor on sheaves given by a
functor `R` between the coefficient categories, since it is restriction along `j.smallEtaleMap`. -/
noncomputable def sheafComposeCompSmallEtalePullbackIso :
    sheafCompose (smallEtaleTopology Y) R ⋙ j.smallEtalePullback B ≅
      j.smallEtalePullback A ⋙ sheafCompose (smallEtaleTopology X) R :=
  Functor.isoWhiskerLeft _ (j.smallEtalePullbackIsoMapPushforward B) ≪≫
    -- Restriction precomposes a presheaf with `j.smallEtaleMap` and `sheafCompose` postcomposes it
    -- with `R`, so the two composites agree by definition on sheaves and on morphisms.
    NatIso.ofComponents (G := j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y) ⋙ sheafCompose (smallEtaleTopology X) R) (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Functor.isoWhiskerRight (j.smallEtalePullbackIsoMapPushforward A).symm _

/-- The comparison `j^* (R F) ≅ R (j^* F)` identifies `j^* (R F)` with the restriction of `R F`,
which is `R` of the restriction of `F`, and then applies `R` to the identification of the
restriction of `F` with `j^* F`. -/
theorem sheafComposeCompSmallEtalePullbackIso_hom_app (F : Sheaf (smallEtaleTopology Y) A) :
    (j.sheafComposeCompSmallEtalePullbackIso R).hom.app F =
      (j.smallEtalePullbackIsoMapPushforward B).hom.app
          ((sheafCompose (smallEtaleTopology Y) R).obj F) ≫
        (sheafCompose (smallEtaleTopology X) R).map
          ((j.smallEtalePullbackIsoMapPushforward A).inv.app F) := by
  simp only [sheafComposeCompSmallEtalePullbackIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom]
  -- The middle component is by definition the identity of the restriction of `R F`.
  exact congrArg ((j.smallEtalePullbackIsoMapPushforward B).hom.app _ ≫ ·) (Category.id_comp _)

/-- The comparison `R (j^* F) ≅ j^* (R F)` applies `R` to the identification of `j^* F` with the
restriction of `F`, and then identifies the restriction of `R F` with `j^* (R F)`. -/
theorem sheafComposeCompSmallEtalePullbackIso_inv_app (F : Sheaf (smallEtaleTopology Y) A) :
    (j.sheafComposeCompSmallEtalePullbackIso R).inv.app F =
      (sheafCompose (smallEtaleTopology X) R).map
          ((j.smallEtalePullbackIsoMapPushforward A).hom.app F) ≫
        (j.smallEtalePullbackIsoMapPushforward B).inv.app
          ((sheafCompose (smallEtaleTopology Y) R).obj F) := by
  simp only [sheafComposeCompSmallEtalePullbackIso, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Iso.symm_inv, Category.assoc]
  -- The middle component is by definition the identity of the restriction of `R F`.
  exact congrArg ((sheafCompose (smallEtaleTopology X) R).map _ ≫ ·) (Category.id_comp _)

end AlgebraicGeometry.Scheme.Hom
