/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Sites.Over.Yoneda

/-!
# The total presheaf as an object over a representable presheaf

A presheaf of types `P` on `Over S` has a total presheaf `Over.sigmaPresheaf P` on `C`, whose
sections over `T` are the pairs of a morphism `h : T ⟶ S` and an element of `P (T, h)`. It lies over
the presheaf `h_S` represented by `S`, by the projection `Over.sigmaPresheafFst P`. This gives a
functor from presheaves on `Over S` to presheaves over `h_S`, which is an equivalence. The points of
the total presheaf with values in `Y : Over S` are the elements of `P Y`.

## Main declarations

* `CategoryTheory.Over.sigmaPresheafFst`: the projection to the presheaf represented by `S`.
* `CategoryTheory.Over.sigmaOver`, `CategoryTheory.Over.sigmaOverMap`: the total presheaf as an
  object over the presheaf represented by `S`, and its action on morphisms.
* `CategoryTheory.Over.sigmaOverFunctor`: the functor given by these. It is the inverse of the
  equivalence `TauCeti.overYonedaEquivPresheafOver S`
  (`CategoryTheory.Over.sigmaOverFunctorIsoInverse`).
* `CategoryTheory.Over.sigmaPointsEquiv P Y`: the points of `sigmaOver P` with values in
  `Y : Over S` are the elements of `P Y`, naturally in `Y` and `P`.
-/

public section

open Opposite

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S : C}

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
@[reassoc (attr := simp)]
lemma sigmaPresheafOverYonedaEquivPresheafOverIso_hom_comp_hom (F : Over (yoneda.obj S)) :
    (sigmaPresheafOverYonedaEquivPresheafOverIso F).hom ≫ F.hom = sigmaPresheafFst _ := by
  rw [← Iso.eq_inv_comp]
  refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, sigmaPresheafFst_app_apply,
    sigmaPresheafOverYonedaEquivPresheafOverIso_inv_app_apply_fst]

/-- The total presheaf of the presheaf on `Over S` attached to an object `F` over the presheaf
represented by `S` is `F`, naturally in `F`. Its components are the isomorphisms
`sigmaPresheafOverYonedaEquivPresheafOverIso F`. -/
noncomputable def overYonedaEquivPresheafOverCompSigmaOverFunctorIso (S : C) :
    (TauCeti.overYonedaEquivPresheafOver S).functor ⋙ sigmaOverFunctor S ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun F ↦ Over.isoMk (sigmaPresheafOverYonedaEquivPresheafOverIso F)
      (sigmaPresheafOverYonedaEquivPresheafOverIso_hom_comp_hom F))
    fun f ↦ Over.OverMorphism.ext (sigmaPresheafOverYonedaEquivPresheafOverIso_hom_naturality f)

@[simp]
lemma overYonedaEquivPresheafOverCompSigmaOverFunctorIso_hom_app_left (F : Over (yoneda.obj S)) :
    ((overYonedaEquivPresheafOverCompSigmaOverFunctorIso S).hom.app F).left =
      (sigmaPresheafOverYonedaEquivPresheafOverIso F).hom :=
  (rfl)

@[simp]
lemma overYonedaEquivPresheafOverCompSigmaOverFunctorIso_inv_app_left (F : Over (yoneda.obj S)) :
    ((overYonedaEquivPresheafOverCompSigmaOverFunctorIso S).inv.app F).left =
      (sigmaPresheafOverYonedaEquivPresheafOverIso F).inv :=
  (rfl)

/-- The total presheaf functor is the inverse of the equivalence between presheaves over the
presheaf represented by `S` and presheaves on `Over S`. -/
noncomputable def sigmaOverFunctorIsoInverse (S : C) :
    sigmaOverFunctor S ≅ (TauCeti.overYonedaEquivPresheafOver S).inverse :=
  Iso.isoInverseComp (overYonedaEquivPresheafOverCompSigmaOverFunctorIso S) ≪≫
    Functor.rightUnitor _

/-- At `P`, the isomorphism `sigmaOverFunctorIsoInverse S` rewrites `P` as the presheaf attached to
the object over `h_S` corresponding to `P`, and then identifies the total presheaf of the latter
with that object. -/
lemma sigmaOverFunctorIsoInverse_hom_app (P : (Over S)ᵒᵖ ⥤ Type v) :
    (sigmaOverFunctorIsoInverse S).hom.app P =
      (sigmaOverFunctor S).map ((TauCeti.overYonedaEquivPresheafOver S).counitIso.inv.app P) ≫
        (overYonedaEquivPresheafOverCompSigmaOverFunctorIso S).hom.app
          ((TauCeti.overYonedaEquivPresheafOver S).inverse.obj P) := by
  simp [sigmaOverFunctorIsoInverse]

/-- At `P`, the inverse of `sigmaOverFunctorIsoInverse S` is the inverse of the composite in
`sigmaOverFunctorIsoInverse_hom_app`. -/
lemma sigmaOverFunctorIsoInverse_inv_app (P : (Over S)ᵒᵖ ⥤ Type v) :
    (sigmaOverFunctorIsoInverse S).inv.app P =
      (overYonedaEquivPresheafOverCompSigmaOverFunctorIso S).inv.app
          ((TauCeti.overYonedaEquivPresheafOver S).inverse.obj P) ≫
        (sigmaOverFunctor S).map
          ((TauCeti.overYonedaEquivPresheafOver S).counitIso.hom.app P) := by
  simp [sigmaOverFunctorIsoInverse]

instance isEquivalence_sigmaOverFunctor (S : C) : (sigmaOverFunctor S).IsEquivalence :=
  Functor.isEquivalence_of_iso (sigmaOverFunctorIsoInverse S).symm

/-! ### Sections and points -/

/-- A morphism over `h_S` to a total presheaf sends a section `t` to the fibre over the image of `t`
in `h_S`. -/
lemma exists_sigmaOver_left_app_eq {P : (Over S)ᵒᵖ ⥤ Type v} {A : Over (yoneda.obj S)}
    (a : A ⟶ sigmaOver P) (T : Cᵒᵖ) (t : A.left.obj T) :
    ∃ s : P.obj (op (mk (A.hom.app T t))), a.left.app T t = ⟨A.hom.app T t, s⟩ := by
  rw [← sigmaOver_left_app_fst a T t]
  exact ⟨_, rfl⟩

/-- Postcomposition with `sigmaOverMap φ` applies `φ` in the fibres. -/
lemma comp_sigmaOverMap_left_app_of_eq {P Q : (Over S)ᵒᵖ ⥤ Type v} {A : Over (yoneda.obj S)}
    (a : A ⟶ sigmaOver P) (φ : P ⟶ Q) {T : Cᵒᵖ} {t : A.left.obj T} {h : T.unop ⟶ S}
    {s : P.obj (op (mk h))} (ha : a.left.app T t = ⟨h, s⟩) :
    (a ≫ sigmaOverMap φ).left.app T t = ⟨h, φ.app _ s⟩ := by
  rw [Over.comp_left, NatTrans.comp_app, ConcreteCategory.comp_apply, ha]
  -- The morphism underlying `sigmaOverMap φ` is `sigmaPresheafMap φ` by definition.
  exact sigmaPresheafMap_app_apply φ T _

section Points

variable (P : (Over S)ᵒᵖ ⥤ Type v) (Y : Over S)

/-- The point of the total presheaf of `P` with values in `Y : Over S` given by an element of
`P Y`. -/
private def sigmaPoint (s : P.obj (op Y)) : (Over.post yoneda).obj Y ⟶ sigmaOver P :=
  let x : (sigmaPresheaf P).obj (op Y.left) := ⟨Y.hom, s⟩
  Over.homMk (yonedaEquiv.symm x) <| yonedaEquiv.injective <| by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (sigmaPresheafFst_app_apply _ _ x).trans (yonedaEquiv_yoneda_map Y.hom).symm

private lemma sigmaPoint_left_app_id (s : P.obj (op Y)) :
    (sigmaPoint P Y s).left.app (op Y.left) (𝟙 Y.left) = ⟨Y.hom, s⟩ := by
  -- The morphism underlying `sigmaPoint P Y s` is `yonedaEquiv.symm ⟨Y.hom, s⟩` by definition.
  exact (yonedaEquiv_apply _).symm.trans (yonedaEquiv.apply_symm_apply _)

private lemma bijective_sigmaPoint : Function.Bijective (sigmaPoint P Y) := by
  refine ⟨fun s s' h ↦ ?_, fun g ↦ ?_⟩
  · have := (sigmaPoint_left_app_id P Y s).symm.trans
      (congr($(h).left.app (op Y.left) (𝟙 Y.left)).trans (sigmaPoint_left_app_id P Y s'))
    exact sigma_mk_injective (β := fun k : Y.left ⟶ S ↦ P.obj (op (mk k))) this
  · obtain ⟨h, s, hs⟩ : ∃ h, ∃ s : P.obj (op (mk h)),
      g.left.app (op Y.left) (𝟙 Y.left) = ⟨h, s⟩ := ⟨_, _, rfl⟩
    -- The structure morphism of `(Over.post yoneda).obj Y` is `yoneda.map Y.hom`, whose value at
    -- `𝟙 Y.left` is `𝟙 Y.left ≫ Y.hom` by definition.
    obtain rfl : Y.hom = h := (Category.id_comp _).symm.trans
      ((sigmaOver_left_app_fst g _ _).symm.trans (congrArg Sigma.fst hs))
    exact ⟨s, sigmaOver_hom_ext ((sigmaPoint_left_app_id P Y s).trans hs.symm)⟩

/-- **The points of a total presheaf.** The points of the total presheaf of `P` with values in
`Y : Over S`, that is, the morphisms over `h_S` from the presheaf represented by `Y`, are the
elements of `P Y`. -/
noncomputable def sigmaPointsEquiv : ((Over.post yoneda).obj Y ⟶ sigmaOver P) ≃ P.obj (op Y) :=
  (Equiv.ofBijective (sigmaPoint P Y) (bijective_sigmaPoint P Y)).symm

variable {P Y}

/-- The element of `P Y` attached to a point `g` with values in `Y` is the second component of the
universal section of `g`. -/
lemma sigmaOver_left_app_id (g : (Over.post yoneda).obj Y ⟶ sigmaOver P) :
    g.left.app (op Y.left) (𝟙 Y.left) = ⟨Y.hom, sigmaPointsEquiv P Y g⟩ := by
  obtain ⟨s, rfl⟩ := (sigmaPointsEquiv P Y).symm.surjective g
  rw [Equiv.apply_symm_apply]
  exact sigmaPoint_left_app_id P Y s

/-- A point `g` with values in `Y` corresponds to `s` when it sends the universal section to
`(Y.hom, s)`. -/
lemma sigmaPointsEquiv_eq_of_left_app_id {g : (Over.post yoneda).obj Y ⟶ sigmaOver P}
    {s : P.obj (op Y)} (h : g.left.app (op Y.left) (𝟙 Y.left) = ⟨Y.hom, s⟩) :
    sigmaPointsEquiv P Y g = s :=
  sigma_mk_injective (β := fun k : Y.left ⟶ S ↦ P.obj (op (mk k)))
    ((sigmaOver_left_app_id g).symm.trans h)

/-- The points of the total presheaf of `P` are natural in the test object: restriction of points
along `f : Y' ⟶ Y` is restriction of elements of `P`. -/
@[simp↓]
lemma sigmaPointsEquiv_comp {Y' : Over S} (f : Y' ⟶ Y)
    (g : (Over.post yoneda).obj Y ⟶ sigmaOver P) :
    sigmaPointsEquiv P Y' ((Over.post yoneda).map f ≫ g) =
      P.map f.op (sigmaPointsEquiv P Y g) := by
  apply sigmaPointsEquiv_eq_of_left_app_id
  -- The value of `g` at `𝟙 ≫ f.left = f.left ≫ 𝟙` is the restriction of its value at `𝟙`.
  have h : f.left.op.unop ≫ 𝟙 Y.left = 𝟙 Y'.left ≫ f.left := by simp
  rw [Over.comp_left, NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg (g.left.app (op Y'.left)) h.symm).trans
    ((NatTrans.naturality_apply g.left f.left.op (𝟙 Y.left)).trans ?_)
  rw [sigmaOver_left_app_id]
  exact sigmaPresheaf_map_left_mk f _

/-- The point given by the restriction of `s ∈ P Y` along `f : Y' ⟶ Y` is the restriction of the
point given by `s`. -/
lemma sigmaPointsEquiv_symm_map {Y' : Over S} (f : Y' ⟶ Y) (s : P.obj (op Y)) :
    (sigmaPointsEquiv P Y').symm (P.map f.op s) =
      (Over.post yoneda).map f ≫ (sigmaPointsEquiv P Y).symm s := by
  rw [Equiv.symm_apply_eq, sigmaPointsEquiv_comp, Equiv.apply_symm_apply]

/-- The points of the total presheaf of `P` are natural in `P`. -/
@[simp↓]
lemma sigmaPointsEquiv_comp_map {Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q)
    (g : (Over.post yoneda).obj Y ⟶ sigmaOver P) :
    sigmaPointsEquiv Q Y (g ≫ sigmaOverMap φ) = φ.app (op Y) (sigmaPointsEquiv P Y g) :=
  sigmaPointsEquiv_eq_of_left_app_id
    (comp_sigmaOverMap_left_app_of_eq g φ (sigmaOver_left_app_id g))

end Points

end CategoryTheory.Over
