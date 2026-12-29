/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Representable
import TauCeti.CategoryTheory.Yoneda

/-!
# Representable presheaves restricted along a left adjoint

Let `L : C ⥤ D` be left adjoint to `R : D ⥤ C`. If a presheaf `F` on `D` is represented by
`Y : D`, then its restriction `L.op ⋙ F` to `C` is represented by `R.obj Y`, through the natural
bijections `(X ⟶ R.obj Y) ≃ (L.obj X ⟶ Y) ≃ F.obj (op (L.obj X))`.

For example, restricting a presheaf on schemes over `S` along `Over.map g : Over S' ⥤ Over S`
for a morphism `g : S' ⟶ S` is base change of functors of points, and its right adjoint
`Over.pullback g` sends a representing `S`-scheme to the representing `S'`-scheme. Mathlib's
`CategoryTheory.Adjunction.representableBy` is the case of `F = yoneda.obj Y`, represented by
`Y`.

A presheaf isomorphic to the restriction of a represented presheaf also has a representation
by `R.obj Y`. The comparison with any other representative commutes with the point bijections
in both directions. For concrete presheaves, these constructions apply after forgetting to types.

As a special case, if `U₀` is a terminal object of `C` and the restriction `(Over.forget U₀).op ⋙ F`
is represented by `Over.mk (hU₀.from X)`, then `F` itself is represented by `X`
(`CategoryTheory.Functor.RepresentableBy.ofOverIsTerminal`).

## Main declarations

* `CategoryTheory.Adjunction.representableByComp`: `L.op ⋙ F` is represented by `R.obj Y`
  when `F` is represented by `Y`.
* `CategoryTheory.Adjunction.representableByCompOfTypeIso` transports this representation across
  an isomorphism of type-valued presheaves.
* `CategoryTheory.Adjunction.representableByCompIsoOfTypeIso` compares the transported
  representation with a chosen representative of the type-valued presheaf.
* `CategoryTheory.Adjunction.representableByCompOfIso` transports this representation across a
  concrete presheaf isomorphism, and `CategoryTheory.Adjunction.representableByCompIso`
  compares it with a chosen representative.
* `CategoryTheory.Adjunction.compYonedaIso_hom_app_app_apply` and
  `CategoryTheory.Adjunction.compYonedaIso_inv_app_app_apply`: evaluation formulas for
  `Adjunction.compYonedaIso`.
* `CategoryTheory.Functor.RepresentableBy.ofOverIsTerminal`: `F` is represented by `X` when its
  restriction to `Over U₀` at a terminal object `U₀` is represented by `Over.mk (hU₀.from X)`.
-/

public section

namespace CategoryTheory

open Opposite

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace Adjunction

section RepresentableBy

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {F : Dᵒᵖ ⥤ Type w} {Y : D}

/-- If `L ⊣ R` and the presheaf `F` on `D` is represented by `Y`, then its restriction
`L.op ⋙ F` along `L` is represented by `R.obj Y`: a morphism `X ⟶ R.obj Y` corresponds to its
adjoint `L.obj X ⟶ Y`, hence to an element of `F.obj (op (L.obj X))`. -/
def representableByComp (e : F.RepresentableBy Y) : (L.op ⋙ F).RepresentableBy (R.obj Y) where
  homEquiv := (adj.homEquiv _ _).symm.trans e.homEquiv
  homEquiv_comp f g := by simp [adj.homEquiv_naturality_left_symm, e.homEquiv_comp]

/-- The representation `representableByComp` sends `φ : X ⟶ R.obj Y` to the element of
`F.obj (op (L.obj X))` corresponding to its adjoint `L.obj X ⟶ Y`. -/
@[simp↓]
lemma representableByComp_homEquiv_apply (e : F.RepresentableBy Y) {X : C} (φ : X ⟶ R.obj Y) :
    (adj.representableByComp e).homEquiv φ = e.homEquiv ((adj.homEquiv _ _).symm φ) :=
  (rfl)

/-- A type-valued presheaf isomorphic to the restriction of `F` is represented by `R.obj Y`. -/
def representableByCompOfTypeIso {F' : Cᵒᵖ ⥤ Type w} (e : F' ≅ L.op ⋙ F)
    (hY : F.RepresentableBy Y) : F'.RepresentableBy (R.obj Y) :=
  (adj.representableByComp hY).ofIso e.symm

/-- Evaluate the transported representation by transposing the point and applying `e.inv`. -/
@[simp]
theorem representableByCompOfTypeIso_homEquiv_apply {F' : Cᵒᵖ ⥤ Type w} (e : F' ≅ L.op ⋙ F)
    (hY : F.RepresentableBy Y) {T : C} (a : T ⟶ R.obj Y) :
    (adj.representableByCompOfTypeIso e hY).homEquiv a =
      e.inv.app (Opposite.op T) (hY.homEquiv ((adj.homEquiv T Y).symm a)) := by
  rw [representableByCompOfTypeIso, Functor.RepresentableBy.ofIso_homEquiv_apply,
    representableByComp_homEquiv_apply, Iso.symm_hom]

variable {F' : Cᵒᵖ ⥤ Type w} (e : F' ≅ L.op ⋙ F) (hY : F.RepresentableBy Y)
  {Q : C} (hQ : F'.RepresentableBy Q)

/-- Compare a chosen representative with the representation obtained by restriction. -/
def representableByCompIsoOfTypeIso : Q ≅ R.obj Y :=
  hQ.uniqueUpToIso (adj.representableByCompOfTypeIso e hY)

/-- Applying the inverse comparison to a point preserves the represented class. -/
@[simp↓]
theorem homEquiv_comp_representableByCompIsoOfTypeIso_inv {T : C} (a : T ⟶ R.obj Y) :
    hQ.homEquiv (a ≫ (adj.representableByCompIsoOfTypeIso e hY hQ).inv) =
      e.inv.app (op T) (hY.homEquiv ((adj.homEquiv T Y).symm a)) := by
  rw [← representableByCompOfTypeIso_homEquiv_apply]
  exact hQ.homEquiv_comp_uniqueUpToIso_inv _ a

/-- Applying the forward comparison and then transposing transports the represented class. -/
@[simp↓]
theorem homEquiv_comp_representableByCompIsoOfTypeIso_hom {T : C} (a : T ⟶ Q) :
    hY.homEquiv ((adj.homEquiv T Y).symm (a ≫ (adj.representableByCompIsoOfTypeIso e hY hQ).hom)) =
      e.hom.app (op T) (hQ.homEquiv a) := by
  have h := adj.homEquiv_comp_representableByCompIsoOfTypeIso_inv e hY hQ
    (a ≫ (adj.representableByCompIsoOfTypeIso e hY hQ).hom)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  rw [h, Iso.inv_hom_id_app_apply]

/-- The adjoint of the forward comparison represents the transported universal point. -/
@[simp↓]
theorem homEquiv_representableByCompIsoOfTypeIso_hom :
    hY.homEquiv ((adj.homEquiv Q Y).symm (adj.representableByCompIsoOfTypeIso e hY hQ).hom) =
      e.hom.app (op Q) (hQ.homEquiv (𝟙 Q)) := by
  simpa only [Category.id_comp] using
    adj.homEquiv_comp_representableByCompIsoOfTypeIso_hom e hY hQ (𝟙 Q)

/-- The inverse comparison represents the class of the adjunction counit transported to `F'`. -/
@[simp↓]
theorem homEquiv_representableByCompIsoOfTypeIso_inv :
    hQ.homEquiv (adj.representableByCompIsoOfTypeIso e hY hQ).inv =
      e.inv.app (op (R.obj Y)) (hY.homEquiv (adj.counit.app Y)) := by
  simpa only [Category.id_comp, adj.homEquiv_symm_id] using
    adj.homEquiv_comp_representableByCompIsoOfTypeIso_inv e hY hQ (𝟙 (R.obj Y))

end RepresentableBy

/-- Evaluating the forward component of `adj.compYonedaIso` at `X` and `W` applies the inverse
adjunction equivalence `(adj.homEquiv W.unop X).symm`. -/
@[simp]
lemma compYonedaIso_hom_app_app_apply {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₁} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X : D) (W : Cᵒᵖ)
    (s : W.unop ⟶ R.obj X) :
    dsimp% ((adj.compYonedaIso.hom.app X).app W) s = (adj.homEquiv W.unop X).symm s := by
  simp only [compYonedaIso, NatIso.ofComponents_hom_app, Iso.symm_hom, Equiv.toIso_inv_hom_apply]

/-- Evaluating the inverse component of `adj.compYonedaIso` at `X` and `W` applies the
adjunction equivalence `adj.homEquiv W.unop X`. -/
@[simp]
lemma compYonedaIso_inv_app_app_apply {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₁} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X : D) (W : Cᵒᵖ)
    (s : L.obj W.unop ⟶ X) :
    dsimp% ((adj.compYonedaIso.inv.app X).app W) s = adj.homEquiv W.unop X s := by
  simp only [compYonedaIso, NatIso.ofComponents_inv_app, Iso.symm_inv, Equiv.toIso_hom_hom_apply]

end Adjunction

namespace Functor.RepresentableBy

/-- If `U₀` is a terminal object of `C` and the restriction `(Over.forget U₀).op ⋙ F` of a
presheaf `F : Cᵒᵖ ⥤ Type w` to `Over U₀` is represented by `Over.mk (hU₀.from X)`, then `F`
is represented by `X`. -/
def ofOverIsTerminal {U₀ : C} (hU₀ : Limits.IsTerminal U₀) {F : Cᵒᵖ ⥤ Type w} {X : C}
    (e : ((Over.forget U₀).op ⋙ F).RepresentableBy (Over.mk (hU₀.from X))) :
    F.RepresentableBy X where
  homEquiv {Y} :=
    { toFun φ := e.homEquiv (X := Over.mk (hU₀.from Y)) (Over.homMk φ (hU₀.hom_ext _ _))
      invFun y := ((e.homEquiv (X := Over.mk (hU₀.from Y))).symm y).left
      left_inv φ := by simp
      right_inv y := by
        refine (congrArg (e.homEquiv (X := Over.mk (hU₀.from Y))) ?_).trans
          ((e.homEquiv (X := Over.mk (hU₀.from Y))).apply_symm_apply y)
        ext1
        exact Over.homMk_left _ _ }
  homEquiv_comp {Y' Y} f φ := by
    have hcomp :
        (Over.homMk (f ≫ φ) (hU₀.hom_ext _ _) : Over.mk (hU₀.from Y') ⟶ Over.mk (hU₀.from X)) =
          (Over.homMk f (hU₀.hom_ext _ _) : Over.mk (hU₀.from Y') ⟶ Over.mk (hU₀.from Y)) ≫
            (Over.homMk φ (hU₀.hom_ext _ _) : Over.mk (hU₀.from Y) ⟶ Over.mk (hU₀.from X)) := by
      ext1
      simp only [Over.comp_left, Over.homMk_left]
    exact (congrArg (e.homEquiv (X := Over.mk (hU₀.from Y'))) hcomp).trans (e.homEquiv_comp _ _)

/-- The representation `ofOverIsTerminal` sends `φ : Y ⟶ X` to the section corresponding via `e`
to the induced morphism `Over.mk (hU₀.from Y) ⟶ Over.mk (hU₀.from X)` over `U₀`. -/
@[simp]
lemma ofOverIsTerminal_homEquiv_apply {U₀ : C} (hU₀ : Limits.IsTerminal U₀)
    {F : Cᵒᵖ ⥤ Type w} {X : C}
    (e : ((Over.forget U₀).op ⋙ F).RepresentableBy (Over.mk (hU₀.from X)))
    {Y : C} (φ : Y ⟶ X) :
    (ofOverIsTerminal hU₀ e).homEquiv φ =
      e.homEquiv (X := Over.mk (hU₀.from Y)) (Over.homMk φ (hU₀.hom_ext _ _)) :=
  (rfl)

end Functor.RepresentableBy

end CategoryTheory

public noncomputable section

open Opposite

namespace CategoryTheory.Adjunction

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  {CA : A → Type*} {FA : A → A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory A FA] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  {F : Dᵒᵖ ⥤ A} {F' : Cᵒᵖ ⥤ A} (e : F' ≅ L.op ⋙ F) {P : D}
  (hP : (F ⋙ forget A).RepresentableBy P)

/-- Transport the representation given by restriction along the left adjoint. -/
def representableByCompOfIso : (F' ⋙ forget A).RepresentableBy (R.obj P) :=
  adj.representableByCompOfTypeIso
    (Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _) hP

/-- The transported class is obtained by applying the inverse presheaf isomorphism to
the class of the adjoint point. -/
@[simp]
theorem representableByCompOfIso_homEquiv'_apply {T : C} (a : T ⟶ R.obj P) :
    (adj.representableByCompOfIso e hP).homEquiv' a =
      e.inv.app (op T) (hP.homEquiv' ((adj.homEquiv T P).symm a)) := by
  unfold Functor.RepresentableBy.homEquiv' representableByCompOfIso
  rw [representableByCompOfTypeIso_homEquiv_apply]
  -- The associator contributes the identity and right whiskering applies `forget A`
  -- to the inverse component, so the remaining map is its underlying function.
  rfl

/-- The evaluation of the transported representation, expressed using the underlying
point bijection. -/
@[simp↓]
theorem representableByCompOfIso_homEquiv_apply {T : C} (a : T ⟶ R.obj P) :
    (adj.representableByCompOfIso e hP).homEquiv a =
      e.inv.app (op T) (hP.homEquiv ((adj.homEquiv T P).symm a)) :=
  adj.representableByCompOfIso_homEquiv'_apply e hP a

variable {Q : C} (hQ : (F' ⋙ forget A).RepresentableBy Q)

/-- Compare a chosen representative with the representation obtained by restriction. -/
def representableByCompIso : Q ≅ R.obj P :=
  adj.representableByCompIsoOfTypeIso
    (Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _) hP hQ

/-- Applying the inverse comparison to a point preserves the represented class. -/
@[simp↓]
theorem homEquiv'_comp_representableByCompIso_inv {T : C} (a : T ⟶ R.obj P) :
    hQ.homEquiv' (a ≫ (adj.representableByCompIso e hP hQ).inv) =
      e.inv.app (op T) (hP.homEquiv' ((adj.homEquiv T P).symm a)) :=
  adj.homEquiv_comp_representableByCompIsoOfTypeIso_inv
    (Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _) hP hQ a

/-- Applying the forward comparison and then transposing identifies the class under the
forward presheaf isomorphism. -/
@[simp↓]
theorem homEquiv'_comp_representableByCompIso_hom {T : C} (a : T ⟶ Q) :
    hP.homEquiv' ((adj.homEquiv T P).symm (a ≫ (adj.representableByCompIso e hP hQ).hom)) =
      e.hom.app (op T) (hQ.homEquiv' a) :=
  adj.homEquiv_comp_representableByCompIsoOfTypeIso_hom
    (Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _) hP hQ a

/-- The adjoint of the forward comparison represents the transported universal point. -/
@[simp↓]
theorem homEquiv'_representableByCompIso_hom :
    hP.homEquiv' ((adj.homEquiv Q P).symm (adj.representableByCompIso e hP hQ).hom) =
      e.hom.app (op Q) (hQ.homEquiv' (𝟙 Q)) :=
  adj.homEquiv_representableByCompIsoOfTypeIso_hom
    (Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _) hP hQ

/-- The inverse comparison represents the class of the adjunction counit transported
to the restricted presheaf. -/
@[simp↓]
theorem homEquiv'_representableByCompIso_inv :
    hQ.homEquiv' (adj.representableByCompIso e hP hQ).inv =
      e.inv.app (op (R.obj P)) (hP.homEquiv' (adj.counit.app P)) :=
  adj.homEquiv_representableByCompIsoOfTypeIso_inv
    (Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _) hP hQ

end CategoryTheory.Adjunction
