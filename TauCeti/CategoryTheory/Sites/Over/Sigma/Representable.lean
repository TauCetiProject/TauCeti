/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Total presheaves of representable presheaves and of fibre products

Let `P` be a presheaf of types on the slice category `Over S`, and `sigmaPresheaf P` its total
presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)` on the ambient category. If `P` is represented by an object
`Y` over `S`, then `sigmaPresheaf P` is represented by the underlying object of `Y`
(`CategoryTheory.Over.sigmaPresheafIsoYoneda`), compatibly with morphisms of presheaves. The total
presheaf of a fibre product is the fibre product of the total presheaves
(`CategoryTheory.Over.isPullback_sigmaPresheafMap`).

## Main declarations

* `CategoryTheory.Over.sigmaPresheafIsoYoneda`: the total presheaf of a presheaf represented by `Y`
  is represented by `Y.left`.
* `CategoryTheory.Over.sigmaPresheafMap_comp_sigmaPresheafIsoYoneda_hom`: under these isomorphisms,
  the morphism of total presheaves induced by `φ : P ⟶ Q` is the morphism of representing objects
  corresponding to `φ`.
* `CategoryTheory.Over.isPullback_sigmaPresheafMap`: total presheaves preserve fibre products.
-/

public section

universe w v u

open CategoryTheory Opposite

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S : C}

section Representable

variable {P Q : (Over S)ᵒᵖ ⥤ Type v}

/-- The section of a represented presheaf given by a morphism `f : T ⟶ Y.left`, together with the
structure morphism `h` of `T` for which `f` lies over `S`. -/
private lemma mk_homEquiv_homMk {Y : Over S} (e : P.RepresentableBy Y) {T : C} {h : T ⟶ S}
    {f : T ⟶ Y.left} (w : f ≫ Y.hom = h) :
    (⟨f ≫ Y.hom, e.homEquiv (homMk f : mk (f ≫ Y.hom) ⟶ Y)⟩ : Σ k : T ⟶ S, P.obj (op (mk k))) =
      ⟨h, e.homEquiv (homMk f w : mk h ⟶ Y)⟩ := by
  subst w
  rfl

/-- If a presheaf `P` on `Over S` is represented by `Y`, its total presheaf
`T ↦ Σ (h : T ⟶ S), P (T, h)` is represented by `Y.left`: a morphism `f : T ⟶ Y.left` corresponds to
the pair of `f ≫ Y.hom` and the section of `P` given by `f`, viewed as a morphism over `S`. -/
def sigmaPresheafIsoYoneda {Y : Over S} (e : P.RepresentableBy Y) :
    sigmaPresheaf P ≅ yoneda.obj Y.left :=
  NatIso.ofComponents (fun T ↦ Equiv.toIso
    { toFun x := (e.homEquiv.symm x.2).left
      invFun f := ⟨f ≫ Y.hom, e.homEquiv (homMk f : mk (f ≫ Y.hom) ⟶ Y)⟩
      left_inv x := by
        obtain ⟨h, x⟩ := x
        refine (mk_homEquiv_homMk e (Over.w (e.homEquiv.symm x))).trans ?_
        exact Sigma.ext rfl (heq_of_eq (e.homEquiv.apply_symm_apply x))
      right_inv f := congrArg CommaMorphism.left (Equiv.symm_apply_apply _ _) })
    (fun {T T'} g ↦ by
      ext x
      exact (congrArg CommaMorphism.left (e.comp_homEquiv_symm x.2
        (homMk g.unop rfl : mk (g.unop ≫ x.1) ⟶ mk x.1))).symm)

/-- The isomorphism `sigmaPresheafIsoYoneda e` sends a pair of `h : T ⟶ S` and a section of `P` over
`(T, h)` to the morphism to `Y` corresponding to the section. -/
@[simp]
lemma sigmaPresheafIsoYoneda_hom_app_apply {Y : Over S} (e : P.RepresentableBy Y) (T : Cᵒᵖ)
    (x : (sigmaPresheaf P).obj T) :
    (sigmaPresheafIsoYoneda e).hom.app T x = (e.homEquiv.symm x.2).left :=
  (rfl)

/-- The inverse of `sigmaPresheafIsoYoneda e` sends a morphism `f : T ⟶ Y.left` to the pair of
`f ≫ Y.hom` and the section of `P` over it corresponding to `f`. -/
@[simp]
lemma sigmaPresheafIsoYoneda_inv_app_apply {Y : Over S} (e : P.RepresentableBy Y) (T : Cᵒᵖ)
    (f : T.unop ⟶ Y.left) :
    (sigmaPresheafIsoYoneda e).inv.app T f =
      ⟨f ≫ Y.hom, e.homEquiv (homMk f : mk (f ≫ Y.hom) ⟶ Y)⟩ :=
  (rfl)

/-- The isomorphisms `sigmaPresheafIsoYoneda` are natural: the morphism of total presheaves induced
by `φ : P ⟶ Q` corresponds to the morphism of representing objects given by `φ`. -/
@[reassoc]
lemma sigmaPresheafMap_comp_sigmaPresheafIsoYoneda_hom {Y Z : Over S} (e : P.RepresentableBy Y)
    (e' : Q.RepresentableBy Z) (φ : P ⟶ Q) :
    sigmaPresheafMap φ ≫ (sigmaPresheafIsoYoneda e').hom =
      (sigmaPresheafIsoYoneda e).hom ≫
        yoneda.map (e'.homEquiv.symm (φ.app _ (e.homEquiv (𝟙 Y)))).left := by
  ext T ⟨h, x⟩
  have key : e'.homEquiv.symm (φ.app _ x) =
      e.homEquiv.symm x ≫ e'.homEquiv.symm (φ.app _ (e.homEquiv (𝟙 Y))) := by
    rw [e'.comp_homEquiv_symm, ← NatTrans.naturality_apply, ← e.homEquiv_comp, Category.comp_id,
      Equiv.apply_symm_apply]
  exact (congrArg ((sigmaPresheafIsoYoneda e').hom.app T)
    (sigmaPresheafMap_app_apply φ T ⟨h, x⟩)).trans (congrArg CommaMorphism.left key)

end Representable

/-- **Total presheaves preserve fibre products.** -/
theorem isPullback_sigmaPresheafMap {R P Q B : (Over S)ᵒᵖ ⥤ Type w} {p : R ⟶ P} {q : R ⟶ Q}
    {f : P ⟶ B} {g : Q ⟶ B} (h : IsPullback p q f g) :
    IsPullback (sigmaPresheafMap p) (sigmaPresheafMap q) (sigmaPresheafMap f)
      (sigmaPresheafMap g) := by
  have h' (T : (Over S)ᵒᵖ) := (Limits.Types.isPullback_iff _ _ _ _).1 (h.app T)
  refine .of_forall_isPullback_app fun T ↦ (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← sigmaPresheafMap_comp, h.w,
      sigmaPresheafMap_comp]
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨h₁, h₂⟩
    replace h₁ := (sigmaPresheafMap_app_apply p T ⟨a, x⟩).symm.trans
      (h₁.trans (sigmaPresheafMap_app_apply p T ⟨b, y⟩))
    replace h₂ := (sigmaPresheafMap_app_apply q T ⟨a, x⟩).symm.trans
      (h₂.trans (sigmaPresheafMap_app_apply q T ⟨b, y⟩))
    obtain rfl : a = b := congrArg Sigma.fst h₁
    exact Sigma.ext rfl (heq_of_eq ((h' _).2.1 _ _ ⟨eq_of_heq (Sigma.mk.inj_iff.1 h₁).2,
      eq_of_heq (Sigma.mk.inj_iff.1 h₂).2⟩))
  · rintro ⟨a, x⟩ ⟨b, y⟩ hab
    replace hab := (sigmaPresheafMap_app_apply f T ⟨a, x⟩).symm.trans
      (hab.trans (sigmaPresheafMap_app_apply g T ⟨b, y⟩))
    obtain rfl : a = b := congrArg Sigma.fst hab
    obtain ⟨r, hr, hr'⟩ := (h' _).2.2 x y (eq_of_heq (Sigma.mk.inj_iff.1 hab).2)
    exact ⟨⟨a, r⟩, (sigmaPresheafMap_app_apply p T _).trans (Sigma.ext rfl (heq_of_eq hr)),
      (sigmaPresheafMap_app_apply q T _).trans (Sigma.ext rfl (heq_of_eq hr'))⟩

end CategoryTheory.Over
