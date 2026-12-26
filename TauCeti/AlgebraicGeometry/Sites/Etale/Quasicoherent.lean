/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# The étale sheaf of a quasi-coherent module

Let `F` be a quasi-coherent `𝒪_S`-module. Restricting the big fpqc sheaf
`F^a : (T, h) ↦ Γ(T, h^* F)` to the small étale site of `S` gives the abelian sheaf
`AlgebraicGeometry.Scheme.Modules.etaleSheaf F : W ↦ Γ(W, W.hom^* F)` of the étale topology. For an
étale `S`-scheme `U`, its restriction to the small étale site of `U.left` is the étale sheaf of the
pullback of `F` to `U` (`AlgebraicGeometry.Scheme.Modules.etaleSheafRestrictIso`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.etaleSheaf F`: the abelian sheaf `F^a` on the small étale site.
* `AlgebraicGeometry.Scheme.Modules.etaleSheafRestrictIso U F`: its restriction to the small étale
  site of `U.left` is the étale sheaf of the pullback of `F` along `U.hom`.

## References

* The Stacks Project, Proposition 35.9.3 (tag 03DW), *Quasi-coherent sheaves and topologies*, for
  the sheaf `F^a` attached to a quasi-coherent module.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

universe u

namespace Modules

variable {S : Scheme.{u}}

/-- The abelian sheaf `F^a : W ↦ Γ(W, W.hom^* F)` on the small étale site of `S` attached to a
quasi-coherent `𝒪_S`-module `F`: the restriction of the big fpqc sheaf `bigSheaf F` to the étale
`S`-schemes. -/
abbrev etaleSheaf (F : S.Modules) [F.IsQuasicoherent] :
    Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (restrictSmallEtale S).obj ((SheafOfModules.toSheaf _).obj (bigSheaf F))

/-- The underlying presheaf of `etaleSheaf F` is `bigPresheaf F` restricted to the étale
`S`-schemes. -/
lemma etaleSheaf_obj (F : S.Modules) [F.IsQuasicoherent] :
    (etaleSheaf F).obj = (Etale.forget S).op ⋙ F.bigPresheaf.presheaf :=
  rfl

/-- **Restriction of `F^a` to an étale `S`-scheme.** For an étale `S`-scheme `U`, the restriction
of `F^a` to the small étale site of `U.left` is the étale sheaf of the pullback of `F` along
`U.hom`: over an étale `U.left`-scheme `W`, the sections are `Γ(W, (W.hom ≫ U.hom)^* F)` and
`Γ(W, W.hom^* U.hom^* F)`, identified by the composition isomorphism of pullbacks
(`AlgebraicGeometry.Scheme.Modules.bigPresheafPullbackIso`). -/
def etaleSheafRestrictIso (U : S.Etale) (F : S.Modules) [F.IsQuasicoherent] :
    (Etale.sheafRestrict U AddCommGrpCat.{u}).obj (etaleSheaf F) ≅
      etaleSheaf ((pullback U.hom).obj F) :=
  -- The first step is a definitional identification. `Etale.sheafRestrict` is `overPullback`
  -- followed by `Etale.sheafEquivOver` (`Etale.sheafRestrict_def`) and `etaleSheaf F` is
  -- `bigPresheaf F` restricted along `Etale.forget S` (`etaleSheaf_obj`), so by the `rfl` lemmas
  -- `Etale.sheafRestrict_obj_obj_obj` and `Etale.sheafRestrict_obj_obj_map` the restricted
  -- presheaf is `bigPresheaf F` restricted along `Etale.forget U.left` and `Over.map U.hom`.
  -- That is the source of the second step, the whiskered `bigPresheafPullbackIso`, once its
  -- `pushforward` presheaf is unfolded to `(Over.map U.hom).op ⋙ _` through
  -- `sheafPushforwardContinuous`. The component lemmas below rest on the same identification.
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    ((Iso.refl _ : ((Etale.sheafRestrict U AddCommGrpCat.{u}).obj (etaleSheaf F)).obj ≅
        (Etale.forget U.left).op ⋙ (Over.map U.hom).op ⋙ F.bigPresheaf.presheaf) ≪≫
      Functor.isoWhiskerLeft (Etale.forget U.left).op
        ((PresheafOfModules.toPresheaf _).mapIso (bigPresheafPullbackIso U.hom F)))

/-- Over an étale `U.left`-scheme `W`, the restriction isomorphism is the composition isomorphism
`(W.hom ≫ U.hom)^* F ≅ W.hom^* U.hom^* F` on global sections. -/
@[simp]
lemma etaleSheafRestrictIso_hom_hom_app_apply (U : S.Etale) (F : S.Modules) [F.IsQuasicoherent]
    (W : U.left.Etale) (s : ((Etale.sheafRestrict U AddCommGrpCat.{u}).obj (etaleSheaf F)).obj.obj
      (op W)) :
    (etaleSheafRestrictIso U F).hom.hom.app (op W) s =
      ((pullbackComp W.hom U.hom).inv.app F).app ⊤ s :=
  -- By the identification in `etaleSheafRestrictIso`, sections over `W` are those of
  -- `bigPresheaf F` over `(Over.map U.hom).obj (Over.mk W.hom)`, so this is the component of
  -- `bigPresheafPullbackIso` there.
  bigPresheafPullbackIso_hom_app_apply U.hom F (Over.mk W.hom) s

/-- Over an étale `U.left`-scheme `W`, the inverse restriction isomorphism is the composition
isomorphism `W.hom^* U.hom^* F ≅ (W.hom ≫ U.hom)^* F` on global sections. -/
@[simp]
lemma etaleSheafRestrictIso_inv_hom_app_apply (U : S.Etale) (F : S.Modules) [F.IsQuasicoherent]
    (W : U.left.Etale) (s : (etaleSheaf ((pullback U.hom).obj F)).obj.obj (op W)) :
    (etaleSheafRestrictIso U F).inv.hom.app (op W) s =
      ((pullbackComp W.hom U.hom).hom.app F).app ⊤ s :=
  -- By the identification in `etaleSheafRestrictIso`, sections over `W` are those of
  -- `bigPresheaf F` over `(Over.map U.hom).obj (Over.mk W.hom)`, so this is the component of
  -- `bigPresheafPullbackIso` there.
  bigPresheafPullbackIso_inv_app_apply U.hom F (Over.mk W.hom) s

end Modules

end AlgebraicGeometry.Scheme
