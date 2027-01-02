/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver.Map
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-!
# The extension from a slice: local essential surjectivity and representable sources

Let `η : F ⟶ F'` be a strong transformation between pseudofunctors on `LocallyDiscrete (Over S)ᵒᵖ`.
If `η` is locally essentially surjective for the topology `J.over S`, then the strong transformation
`CategoryTheory.Pseudofunctor.sigmaOver.mapStrongTrans η` between the extensions to `C` is locally
essentially surjective for `J`.

If `F` is the discrete pseudofunctor of an object `X` of `Over S`, a pair of the structure morphism
and the identity of `X` restricts `mapStrongTrans η` to the discrete pseudofunctor of `X.left`. By
the 2-Yoneda lemma this restriction is determined by its value at the identity of `X.left`, computed
in `CategoryTheory.Pseudofunctor.sigmaOver.ι_obj_app_obj_homMk_id`.
-/

public section

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.sigmaOver

open Opposite Bicategory
open scoped StrongTrans

variable {C : Type u} [Category.{v} C] {S : C} {J : GrothendieckTopology C}
  {F F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}} (η : F ⟶ F')

/-- The extension to `C` of a locally essentially surjective strong transformation is locally
essentially surjective. -/
instance isLocallyEssSurj_mapStrongTrans [StrongTrans.IsLocallyEssSurj η (J.over S)] :
    StrongTrans.IsLocallyEssSurj (mapStrongTrans η) J where
  exists_covering_lift {U} y := by
    obtain ⟨a, y⟩ := y
    obtain ⟨R, hR, h⟩ :=
      StrongTrans.IsLocallyEssSurj.exists_covering_lift (η := η) (J := J.over S) y
    refine ⟨Sieve.overEquiv _ R, (J.mem_over_iff R).1 hR, fun V f hf ↦ ?_⟩
    obtain ⟨x, ⟨e⟩⟩ := h _ ((Sieve.overEquiv_iff _ _).1 hf)
    -- The functor of `mapStrongTrans η` sends `(f ≫ a, x)` to `(ι F' (f ≫ a)).obj (η x)`, and the
    -- pullback of `(a, y)` along `f` is `(ι F' (f ≫ a)).obj` of the pullback of `y`, by definition
    -- (`mapStrongTrans_app_toFunctor`, `sigmaOver_map_toFunctor`, `mapFiber_obj_base`,
    -- `mapFiber_obj_fiber`, `map_obj_base`, `map_obj_fiber`, `ι_obj_base`, `ι_obj_fiber`).
    exact ⟨⟨_, x⟩, ⟨(ι F' (f ≫ a)).mapIso e⟩⟩

/-- Let `p` be a strong transformation to `G` from the discrete pseudofunctor of `X : Over S`. The
extension of `p`, restricted to `X.left` along the pair of the structure morphism and the identity
of `X`, has as value at the identity of `X.left` the value of `p` at this identity, viewed as a
morphism over `S`. -/
lemma ι_obj_app_obj_homMk_id {X : Over S}
    {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, max v u'}}
    (p : ofPresheaf.{u'} (yoneda.obj X) ⟶ G) :
    (ι G (𝟙 X.left ≫ X.hom)).obj ((p.app (.mk (op (Over.mk (𝟙 X.left ≫ X.hom))))).toFunctor.obj
        ((ofPresheaf.objEquiv.{u'} (P := yoneda.obj X) (op _)).symm (Over.homMk (𝟙 X.left)))) =
      (StrongTrans.sectionEvaluation.{u'} (sigmaOver G) (P := yoneda.obj X.left)
          (a := .mk (op X.left)) (𝟙 X.left)).obj
        (yonedaPullbackObj.{u'} (sigmaOver (ofPresheaf.{u'} (yoneda.obj X))) X.left
            ⟨X.hom, (ofPresheaf.objEquiv.{u'} (P := yoneda.obj X) (op X)).symm (𝟙 X)⟩ ≫
          mapStrongTrans p) := by
  let Y : Over S := Over.mk (𝟙 X.left ≫ X.hom)
  let i : Y ⟶ X := Over.homMk (𝟙 X.left)
  let ξ := (ofPresheaf.objEquiv.{u'} (P := yoneda.obj X) (op X)).symm (𝟙 X)
  have h : (ofPresheaf.objEquiv.{u'} (P := yoneda.obj X) (op Y)).symm i =
      ((ofPresheaf.{u'} (yoneda.obj X)).map i.op.toLoc).toFunctor.obj ξ := by
    have h := eq_map_obj_ofPresheaf_objEquiv_symm_id.{u'} X
      ((ofPresheaf.objEquiv.{u'} (P := yoneda.obj X) (op Y)).symm i)
    rwa [Equiv.apply_symm_apply] at h
  let H := sigmaOver (ofPresheaf.{u'} (yoneda.obj X))
  let z : H.obj (.mk (op X.left)) := ⟨X.hom, ξ⟩
  have hz : ((yonedaPullbackObj.{u'} H X.left z).app (.mk (op X.left))).toFunctor.obj
      ((ofPresheaf.objEquiv.{u'} (P := yoneda.obj X.left) (op X.left)).symm (𝟙 X.left)) =
        (H.map (𝟙 X.left).op.toLoc).toFunctor.obj z :=
    (yonedaPullbackApp_toFunctor_obj.{u'} H X.left z _ _).trans
      (congrArg (fun f : X.left ⟶ X.left ↦ (H.map f.op.toLoc).toFunctor.obj z)
        (Equiv.apply_symm_apply _ _))
  -- The value of the right-hand side is the image under `p` of the pullback of `z` along the
  -- identity (`hz`), which is by definition the pair of `𝟙 X.left ≫ X.hom` and the image of the
  -- pullback of `ξ` along `i` (`sigmaOver.map_obj_fiber`, `sigmaOver.mapFiber_obj_fiber`).
  exact (congrArg (fun x ↦ (ι _ Y.hom).obj ((p.app (.mk (op Y))).toFunctor.obj x)) h).trans
    (congrArg (mapFiber p X.left).obj hz).symm

end CategoryTheory.Pseudofunctor.sigmaOver
