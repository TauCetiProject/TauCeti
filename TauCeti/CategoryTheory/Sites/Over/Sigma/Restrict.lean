/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Sites.Over.Yoneda
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Restriction of presheaves on an over category and total presheaves

A presheaf of types `P` on `Over S` has a total presheaf `Over.sigmaPresheaf P` on `C`, whose
sections over `T` are the pairs of a morphism `h : T ⟶ S` and an element of `P (T, h)`. It lies over
the representable presheaf of `S`, by the projection `Over.sigmaPresheafFst P`. For `q : S' ⟶ S`,
the total presheaf of the restriction of `P` to `Over S'` is the fibre product of the total presheaf
of `P` with `S'` over `S` (`Over.isPullback_sigmaPresheafRestrict`).

## Main declarations

* `CategoryTheory.Over.sigmaPresheafFst`: the projection to the presheaf represented by `S`.
* `CategoryTheory.Over.sigmaOver`, `CategoryTheory.Over.sigmaOverMap`: the total presheaf as an
  object over the presheaf represented by `S`, and its action on morphisms.
* `CategoryTheory.Over.sigmaOverFunctor`: the functor given by these. It is the inverse of the
  equivalence `TauCeti.overYonedaEquivPresheafOver S`
  (`CategoryTheory.Over.sigmaOverFunctorIsoInverse`).
* `CategoryTheory.Over.sigmaPresheafRestrict`: the morphism from the total presheaf of the
  restriction of `P` along `q : S' ⟶ S` to that of `P`.
* `CategoryTheory.Over.isPullback_sigmaPresheafRestrict`: the cartesian square.
* `CategoryTheory.Over.sigmaOverRestrictIso`: the same as an isomorphism with the base change along
  `q` in `Over (yoneda.obj S')`. It is natural in `P`
  (`CategoryTheory.Over.sigmaOverRestrictNatIso`).
-/

public section

open Opposite CategoryTheory.Limits

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S S' : C}

/-- The projection from the total presheaf of `P` to the presheaf represented by `S`, sending
`⟨h, s⟩` to `h`. -/
-- Exposed so that statements about sections over the image of `⟨h, s⟩` see that it is `h`.
@[expose]
def sigmaPresheafFst (P : (Over S)ᵒᵖ ⥤ Type v) : sigmaPresheaf P ⟶ yoneda.obj S where
  app _ := ↾Sigma.fst

@[simp]
lemma sigmaPresheafFst_app_apply (P : (Over S)ᵒᵖ ⥤ Type v) (T : Cᵒᵖ)
    (x : (sigmaPresheaf P).obj T) : dsimp% (sigmaPresheafFst P).app T x = x.1 :=
  (rfl)

/-- The form of `sigmaPresheafFst_app_apply` for an explicit pair, to which `simp` does not apply
that lemma because it does not unfold `(sigmaPresheaf P).obj T` to a type of pairs. -/
@[simp]
lemma sigmaPresheafFst_app_mk (P : (Over S)ᵒᵖ ⥤ Type v) (T : Cᵒᵖ) (h : T.unop ⟶ S)
    (s : P.obj (op (mk h))) : dsimp% (sigmaPresheafFst P).app T ⟨h, s⟩ = h :=
  (rfl)

/-- The projection is natural in the presheaf. -/
@[reassoc (attr := simp)]
lemma sigmaPresheafMap_comp_sigmaPresheafFst {P Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q) :
    sigmaPresheafMap φ ≫ sigmaPresheafFst Q = sigmaPresheafFst P := by
  ext T x
  simp

/-- The total presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)` of a presheaf `P` on `Over S`, as an object
over the presheaf represented by `S`. -/
abbrev sigmaOver (P : (Over S)ᵒᵖ ⥤ Type v) : Over (yoneda.obj S) :=
  Over.mk (sigmaPresheafFst P)

/-- A morphism over `h_S` to a total presheaf takes a section to a pair whose first component is the
image of the section in `h_S`. -/
lemma sigmaOver_left_app_fst {Q : (Over S)ᵒᵖ ⥤ Type v} {A : Over (yoneda.obj S)}
    (a : A ⟶ sigmaOver Q)
    (T : Cᵒᵖ) (t : A.left.obj T) : (a.left.app T t).1 = A.hom.app T t :=
  congr($(Over.w a).app T t)

/-- Two points of `sigmaOver P` with values in `Y : Over S`, that is, two morphisms over `h_S` from
the presheaf represented by `Y`, are equal when they agree on the universal section `𝟙 Y.left`. -/
lemma sigmaOver_hom_ext {P : (Over S)ᵒᵖ ⥤ Type v} {Y : Over S}
    {g g' : (Over.post yoneda).obj Y ⟶ sigmaOver P}
    (h : g.left.app (op Y.left) (𝟙 Y.left) = g'.left.app (op Y.left) (𝟙 Y.left)) : g = g' := by
  apply Over.OverMorphism.ext
  -- The object underlying `(Over.post yoneda).obj Y` is `yoneda.obj Y.left` by definition.
  apply yonedaEquiv.injective
  rw [yonedaEquiv_apply, yonedaEquiv_apply]
  exact h

/-- The morphism over `h_S` of total presheaves induced by a morphism of presheaves of sets. -/
abbrev sigmaOverMap {P Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q) : sigmaOver P ⟶ sigmaOver Q :=
  Over.homMk (sigmaPresheafMap φ) (sigmaPresheafMap_comp_sigmaPresheafFst φ)

/-- The functor sending a presheaf of sets on `Over S` to its total presheaf, as an object over the
presheaf represented by `S`. -/
@[expose, simps]
def sigmaOverFunctor (S : C) : ((Over S)ᵒᵖ ⥤ Type v) ⥤ Over (yoneda.obj S) where
  obj := sigmaOver
  map := sigmaOverMap
  map_id _ := Over.OverMorphism.ext sigmaPresheafMap_id
  map_comp _ _ := Over.OverMorphism.ext (sigmaPresheafMap_comp _ _)

/-- The identification of `F.left` with a total presheaf is compatible with the projections to the
presheaf represented by `S`. -/
private lemma sigmaPresheafOverYonedaEquivPresheafOverIso_hom_comp_hom (F : Over (yoneda.obj S)) :
    (sigmaPresheafOverYonedaEquivPresheafOverIso F).hom ≫ F.hom = sigmaPresheafFst _ := by
  rw [← Iso.eq_inv_comp]
  refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, sigmaPresheafFst_app_apply,
    sigmaPresheafOverYonedaEquivPresheafOverIso_inv_app_apply_fst]

/-- The identification of `F.left` with a total presheaf is natural in `F`. -/
private lemma sigmaPresheafOverYonedaEquivPresheafOverIso_hom_naturality
    {F G : Over (yoneda.obj S)} (f : F ⟶ G) :
    sigmaPresheafMap ((TauCeti.overYonedaEquivPresheafOver S).functor.map f) ≫
        (sigmaPresheafOverYonedaEquivPresheafOverIso G).hom =
      (sigmaPresheafOverYonedaEquivPresheafOverIso F).hom ≫ f.left := by
  refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, sigmaPresheafMap_app_apply,
    sigmaPresheafOverYonedaEquivPresheafOverIso_hom_app_apply]
  -- The image of `f` under the equivalence is by definition `OverArrows.map₁ f.left`
  -- (`TauCeti.overYonedaEquivPresheafOver_functor_map_app`), which applies `f.left` to the
  -- underlying section.
  exact (sigmaPresheafOverYonedaEquivPresheafOverIso_hom_app_apply G T _).trans
    (OverPresheafAux.OverArrows.map₁_val _ _ _ (Over.w f))

/-- The total presheaf functor is the inverse of the equivalence between presheaves over the
presheaf represented by `S` and presheaves on `Over S`. -/
noncomputable def sigmaOverFunctorIsoInverse (S : C) :
    sigmaOverFunctor S ≅ (TauCeti.overYonedaEquivPresheafOver S).inverse :=
  letI E := TauCeti.overYonedaEquivPresheafOver S
  letI e : E.functor ⋙ sigmaOverFunctor S ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun F ↦ Over.isoMk (sigmaPresheafOverYonedaEquivPresheafOverIso F)
        (sigmaPresheafOverYonedaEquivPresheafOverIso_hom_comp_hom F))
      fun f ↦ Over.OverMorphism.ext
        (sigmaPresheafOverYonedaEquivPresheafOverIso_hom_naturality f)
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight E.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.inverse e ≪≫ Functor.rightUnitor _

instance isEquivalence_sigmaOverFunctor (S : C) : (sigmaOverFunctor S).IsEquivalence :=
  Functor.isEquivalence_of_iso (sigmaOverFunctorIsoInverse S).symm

/-- For `q : S' ⟶ S`, the morphism from the total presheaf of the restriction of `P` to `Over S'` to
that of `P`, sending `⟨h, s⟩` to `⟨h ≫ q, s⟩`. -/
def sigmaPresheafRestrict (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) :
    sigmaPresheaf ((Over.map q).op ⋙ P) ⟶ sigmaPresheaf P where
  app _ := ↾fun x ↦ ⟨x.1 ≫ q, x.2⟩
  naturality T T' g := by
    ext ⟨h, s⟩
    -- Restricting `⟨h ≫ q, s⟩` along the underlying morphism of the image under `Over.map q` of
    -- `g : (T', g ≫ h) ⟶ (T, h)`.
    exact (sigmaPresheaf_map_left_mk (P := P)
      ((Over.map q).map (homMk g.unop rfl : mk (g.unop ≫ h) ⟶ mk h)) s).symm

@[simp]
lemma sigmaPresheafRestrict_app_apply (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) (T : Cᵒᵖ)
    (x : (sigmaPresheaf ((Over.map q).op ⋙ P)).obj T) :
    (sigmaPresheafRestrict q P).app T x = ⟨x.1 ≫ q, x.2⟩ :=
  (rfl)

/-- The morphism `sigmaPresheafRestrict q P` lies over `q`. -/
@[reassoc (attr := simp)]
lemma sigmaPresheafRestrict_comp_sigmaPresheafFst (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) :
    sigmaPresheafRestrict q P ≫ sigmaPresheafFst P = sigmaPresheafFst _ ≫ yoneda.map q := by
  ext T x
  simp

/-- The morphism `sigmaPresheafRestrict q P` is natural in `P`. -/
@[reassoc]
lemma sigmaPresheafMap_whiskerLeft_comp_sigmaPresheafRestrict (q : S' ⟶ S)
    {P Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q) :
    sigmaPresheafMap (Functor.whiskerLeft (Over.map q).op φ) ≫ sigmaPresheafRestrict q Q =
      sigmaPresheafRestrict q P ≫ sigmaPresheafMap φ := by
  ext T x
  -- Both sides send `⟨h, s⟩` to `⟨h ≫ q, φ s⟩`.
  exact ((congrArg _ (sigmaPresheafMap_app_apply _ T x)).trans
    (sigmaPresheafRestrict_app_apply q Q T _)).trans
      ((congrArg _ (sigmaPresheafRestrict_app_apply q P T x)).trans
        (sigmaPresheafMap_app_apply φ T _)).symm

/-- **Base change of the total presheaf.** For `q : S' ⟶ S`, the total presheaf of the restriction
of `P` to `Over S'` is the fibre product over `S` of `S'` and the total presheaf of `P`. -/
theorem isPullback_sigmaPresheafRestrict (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) :
    IsPullback (sigmaPresheafRestrict q P) (sigmaPresheafFst _) (sigmaPresheafFst P)
      (yoneda.map q) := by
  refine .of_forall_isPullback_app fun T ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [← NatTrans.comp_app, sigmaPresheafRestrict_comp_sigmaPresheafFst, NatTrans.comp_app]
  · intro x y ⟨h₁, h₂⟩
    simp only [sigmaPresheafRestrict_app_apply, yoneda_obj_obj, sigmaPresheafFst_app_apply] at h₁ h₂
    obtain ⟨h, s⟩ := x
    obtain ⟨h', s'⟩ := y
    obtain rfl : h = h' := h₂
    exact congrArg (Sigma.mk h)
      (sigma_mk_injective (β := fun k : T.unop ⟶ S ↦ P.obj (op (mk k))) h₁)
  · intro x h w
    simp only [yoneda_obj_obj, sigmaPresheafFst_app_apply, yoneda_map_app, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk] at w
    obtain ⟨k, s⟩ := x
    obtain rfl : k = h ≫ q := w
    exact ⟨⟨h, s⟩, sigmaPresheafRestrict_app_apply q P T ⟨h, s⟩,
      sigmaPresheafFst_app_apply ((Over.map q).op ⋙ P) T ⟨h, s⟩⟩

/-- The total presheaf of the restriction of `P` along `q : S' ⟶ S` is the base change of the total
presheaf of `P`, as objects over `h_{S'}`. -/
noncomputable def sigmaOverRestrictIso (P : (Over S)ᵒᵖ ⥤ Type v) (q : S' ⟶ S) :
    sigmaOver ((Over.map q).op ⋙ P) ≅ (Over.pullback (yoneda.map q)).obj (sigmaOver P) :=
  Over.isoMk (isPullback_sigmaPresheafRestrict q P).isoPullback (by simp)

/-- After projection to the total presheaf of `P`, the isomorphism `sigmaOverRestrictIso` is the
morphism `(h, s) ↦ (h ≫ q, s)`. -/
@[reassoc (attr := simp)]
lemma sigmaOverRestrictIso_hom_left_fst (P : (Over S)ᵒᵖ ⥤ Type v) (q : S' ⟶ S) :
    (sigmaOverRestrictIso P q).hom.left ≫ pullback.fst (sigmaPresheafFst P) (yoneda.map q) =
      sigmaPresheafRestrict q P :=
  (isPullback_sigmaPresheafRestrict q P).isoPullback_hom_fst

/-- The base change isomorphism `sigmaOverRestrictIso` is natural in the presheaf. -/
@[reassoc]
lemma sigmaOverRestrictIso_hom_naturality {P Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q) (q : S' ⟶ S) :
    sigmaOverMap (Functor.whiskerLeft (Over.map q).op φ) ≫ (sigmaOverRestrictIso Q q).hom =
      (sigmaOverRestrictIso P q).hom ≫ (Over.pullback (yoneda.map q)).map (sigmaOverMap φ) := by
  have h (P : (Over S)ᵒᵖ ⥤ Type v) : (sigmaOverRestrictIso P q).hom.left ≫
      pullback.snd (sigmaPresheafFst P) (yoneda.map q) = sigmaPresheafFst _ :=
    Over.w (sigmaOverRestrictIso P q).hom
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp [sigmaPresheafMap_whiskerLeft_comp_sigmaPresheafRestrict]
  · simp [h]

/-- Base change of total presheaves as a natural isomorphism: restricting a presheaf along
`q : S' ⟶ S` and then taking the total presheaf is the same as taking the total presheaf and then
its base change along `q`. Its components are the isomorphisms `sigmaOverRestrictIso`. -/
noncomputable def sigmaOverRestrictNatIso (q : S' ⟶ S) :
    (Functor.whiskeringLeft _ _ _).obj (Over.map q).op ⋙ sigmaOverFunctor S' ≅
      sigmaOverFunctor S ⋙ Over.pullback (yoneda.map q) :=
  NatIso.ofComponents (fun P ↦ sigmaOverRestrictIso P q)
    fun φ ↦ sigmaOverRestrictIso_hom_naturality φ q

@[simp]
lemma sigmaOverRestrictNatIso_hom_app (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) :
    (sigmaOverRestrictNatIso q).hom.app P = (sigmaOverRestrictIso P q).hom :=
  (rfl)

end CategoryTheory.Over
