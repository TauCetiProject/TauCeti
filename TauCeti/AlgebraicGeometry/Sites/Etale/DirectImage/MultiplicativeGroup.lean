/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.MultiplicativeGroup
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import TauCeti.AlgebraicGeometry.Sites.Big.Pushforward

/-!
# Restriction of units on the small étale site

The big-site adjunction transposes the multiplicative group pullback isomorphism to a map
to the direct image, which then restricts to the small étale site. On units, the étale
base change square identifies the two pullbacks along a morphism of test schemes.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {R X : Scheme.{u}} (i : R ⟶ X)

/-- Restriction of étale units along a morphism, as a map to the direct image of units. -/
def gmEtaleRestrict : GmEtale X ⟶ (i.smallEtalePushforward AddCommGrpCat).obj (GmEtale R) :=
  -- Both direct images use the same underlying pullbacks of étale test schemes.
  (restrictSmallEtale X).map
    ((i.bigAdjunction fpqcTopology AddCommGrpCat).homEquiv _ _ (GmOverMapPullbackIso i).hom)

/-- Restriction applies the units map of the first pullback projection. -/
@[simp]
theorem gmEtaleRestrict_app_apply (V : X.Etale) (v : Additive Γ(V.left, ⊤)ˣ) :
    i.gmEtaleRestrict.hom.app (op V) v =
      Additive.ofMul (Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom v.toMul) := by
  rw [gmEtaleRestrict, Adjunction.homEquiv_unit]
  -- The counit at `V` has underlying map `pullback.fst V.hom i`.
  let U := (Etale.forget X).obj V
  let c := (Over.mapPullbackAdj i).counit.app U
  exact (GmOverMapPullbackIso_hom_hom_app_apply i _ ((Gm X).obj.map c.op v)).trans
    (Gm_map_apply X c v)

/-- Pullback of units along the first projection commutes with restriction between étale tests. -/
theorem unitsMap_pullback_fst_naturality {V W : X.Etale} (f : W ⟶ V)
    (a : Γ(V.left, ⊤)ˣ) :
    Units.map (pullback.fst W.hom i).appTop.hom.toMonoidHom
      (Units.map f.left.appTop.hom.toMonoidHom a) =
    Units.map (i.smallEtaleBaseChange.map f).left.appTop.hom.toMonoidHom
      (Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom a) := by
  apply Units.ext
  -- The base-changed test schemes have the pullbacks as their underlying schemes.
  let p : pullback W.hom i ⟶ pullback V.hom i := (i.smallEtaleBaseChange.map f).left
  change (pullback.fst W.hom i).appTop (f.left.appTop a.val) =
    p.appTop ((pullback.fst V.hom i).appTop a.val)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
  exact congrArg (fun g : pullback W.hom i ⟶ V.left ↦ g.appTop a.val)
    (i.smallEtaleBaseChange_map_left_fst f).symm

end AlgebraicGeometry.Scheme.Hom
