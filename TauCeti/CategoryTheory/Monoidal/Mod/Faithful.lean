/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.OfMap

/-!
# Actions of monoid objects along faithful monoidal functors

Let `F : C ⥤ D` be a faithful monoidal functor, `M` a monoid object of `C` and `X : C`. A
monoidal functor carries an action of `M` on `X` to an action of `F.obj M` on `F.obj X`
(`CategoryTheory.Functor.modObjObj`). Conversely, an action of `F.obj M` on `F.obj X` comes from an
action of `M` on `X` as soon as its action morphism is the image under `F` of a morphism
`M ⊗ X ⟶ X`: the action axioms hold on `X` because they hold after applying `F`. Faithfulness
also makes the action on `X` unique, and it reflects equivariant morphisms. Between cartesian
monoidal categories, a monoidal functor which reflects isomorphisms also reflects the
pseudo-torsor condition that `(m, x) ↦ (m • x, x)` is an isomorphism.

This is the formal part of descent of group actions: for a base change functor along a morphism of
effective descent, the morphism-descent theorem supplies the required action morphism. The
construction parallels `CategoryTheory.Functor.monObjOfFaithful` for monoid objects.

## Main declarations

* `CategoryTheory.Functor.modObjOfFaithful`: the action of `M` on `X` whose action morphism is a
  given lift of that of `F.obj M` on `F.obj X`.
* `CategoryTheory.Functor.modObjObj_modObjOfFaithful`: its image under `F` is the given action.
* `CategoryTheory.Functor.modObjObj_injective`: a faithful monoidal functor is injective on
  actions.
* `CategoryTheory.Functor.FullyFaithful.modObjEquiv`: along a fully faithful monoidal functor, the
  actions of `M` on `X` are the actions of `F.obj M` on `F.obj X`.
* `CategoryTheory.Functor.modObj_eq_of_isModHom`: an action of `M` on `X` is determined by a
  monomorphism from `F.obj X` to an object with an action of `F.obj M` which is equivariant for it.
* `CategoryTheory.Functor.isModHom_map_iff`: a faithful monoidal functor reflects equivariant
  morphisms.
* `CategoryTheory.Functor.map_lift_snd`: a monoidal functor carries `(m, x) ↦ (s (m, x), x)` to the
  morphism of the same form for the image of `s`, up to the tensorators.
* `CategoryTheory.Functor.isIso_lift_smul_snd_modObjObj_iff`: a monoidal functor which reflects
  isomorphisms reflects the pseudo-torsor condition.
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory MonObj OplaxMonoidal LaxMonoidal
open scoped Obj

section Faithful

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Faithful] (M : C) [MonObj M]

/-- Pull back an action of `F.obj M` on `F.obj X` along a faithful monoidal functor `F`, given a
lift `smul : M ⊗ X ⟶ X` of its action morphism. -/
@[simps]
abbrev modObjOfFaithful (X : C) [ModObj (F.obj M) (F.obj X)] (smul : M ⊗ X ⟶ X)
    (h_smul : F.map smul = δ F M X ≫ γ[F.obj M,F.obj X]) : ModObj M X where
  smul := smul
  one_smul := F.map_injective <| by
    simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] using
      F.map_one_smul h_smul
  mul_smul := F.map_injective <| by
    simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, selfLeftAction_actionObj] using F.map_mul_smul h_smul

/-- The image under `F` of the action `F.modObjOfFaithful M X smul _` is the action of `F.obj M`
on `F.obj X` it was built from. -/
theorem modObjObj_modObjOfFaithful (X : C) [ModObj (F.obj M) (F.obj X)] (smul : M ⊗ X ⟶ X)
    (h_smul : F.map smul = δ F M X ≫ γ[F.obj M,F.obj X]) :
    letI := F.modObjOfFaithful M X smul h_smul
    F.modObjObj M X = ‹ModObj (F.obj M) (F.obj X)› :=
  ModObj.ext _ _ (by simp [h_smul])

/-- A faithful monoidal functor is injective on actions of a monoid object. -/
theorem modObjObj_injective (X : C) :
    Function.Injective fun _ : ModObj M X ↦ F.modObjObj M X := by
  intro h₁ h₂ e
  refine ModObj.ext _ _ (F.map_injective ?_)
  have := congr(($e).smul)
  simpa [← cancel_epi (LaxMonoidal.μ F M X)] using this

/-- **Uniqueness of an action through an equivariant monomorphism.** Let `f : F.obj X ⟶ Y` be a
monomorphism to an object with an action of `F.obj M`. At most one action of `M` on `X` makes `f`
equivariant for the transported action on `F.obj X`. -/
theorem modObj_eq_of_isModHom {X : C} {Y : D} [ModObj (F.obj M) Y] (f : F.obj X ⟶ Y) [Mono f]
    (m₁ m₂ : ModObj M X)
    (h₁ : letI := m₁
      letI := F.modObjObj M X
      IsModHom (F.obj M) f)
    (h₂ : letI := m₂
      letI := F.modObjObj M X
      IsModHom (F.obj M) f) : m₁ = m₂ := by
  refine F.modObjObj_injective M X ?_
  beta_reduce
  refine ModObj.ext _ _ ?_
  rw [← cancel_mono f]
  exact h₁.smul_hom.trans h₂.smul_hom.symm

/-- A faithful monoidal functor reflects equivariant morphisms. -/
theorem isModHom_map_iff {X Y : C} [ModObj M X] [ModObj M Y] (f : X ⟶ Y) :
    letI := F.modObjObj M X
    letI := F.modObjObj M Y
    IsModHom (F.obj M) (F.map f) ↔ IsModHom M f := by
  let := F.modObjObj M X
  let := F.modObjObj M Y
  refine ⟨fun h ↦ ⟨F.map_injective ?_⟩, fun _ ↦ F.modObjObj_isModHom M f⟩
  have := h.smul_hom
  simp only [modObjObj_smul, selfLeftAction_actionHomRight, Category.assoc,
    μ_natural_right_assoc, ← F.map_comp] at this
  simpa [← cancel_epi (LaxMonoidal.μ F M X)] using this

end Faithful

section FullyFaithful

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal]

/-- **Actions along a fully faithful monoidal functor.** For a fully faithful monoidal functor `F`,
the actions of a monoid object `M` on `X` are the actions of `F.obj M` on `F.obj X`. -/
def FullyFaithful.modObjEquiv (hF : F.FullyFaithful) (M X : C) [MonObj M] :
    ModObj M X ≃ ModObj (F.obj M) (F.obj X) where
  toFun _ := F.modObjObj M X
  invFun _ :=
    letI := hF.faithful
    F.modObjOfFaithful M X (hF.preimage (δ F M X ≫ γ[F.obj M,F.obj X])) (hF.map_preimage _)
  left_inv _ := by
    have := hF.faithful
    let := F.modObjObj M X
    exact F.modObjObj_injective M X (F.modObjObj_modObjOfFaithful M X _ (hF.map_preimage _))
  right_inv _ := by
    have := hF.faithful
    exact F.modObjObj_modObjOfFaithful M X _ (hF.map_preimage _)

@[simp]
theorem FullyFaithful.modObjEquiv_apply (hF : F.FullyFaithful) (M X : C) [MonObj M]
    (m : ModObj M X) : hF.modObjEquiv M X m = letI := m; F.modObjObj M X :=
  (rfl)

/-- The action of `M` on `X` attached to the image under `F` of an action is this action. -/
@[simp]
theorem FullyFaithful.modObjEquiv_symm_modObjObj (hF : F.FullyFaithful) (M X : C) [MonObj M]
    [m : ModObj M X] : (hF.modObjEquiv M X).symm (F.modObjObj M X) = m :=
  (hF.modObjEquiv M X).symm_apply_apply m

/-- The action morphism of the action of `M` on `X` that comes from an action of `F.obj M` on
`F.obj X`. -/
theorem FullyFaithful.map_modObjEquiv_symm_smul (hF : F.FullyFaithful) (M X : C) [MonObj M]
    (m : ModObj (F.obj M) (F.obj X)) :
    F.map ((hF.modObjEquiv M X).symm m).smul = δ F M X ≫ m.smul :=
  hF.map_preimage _

end FullyFaithful

section Cartesian

open CartesianMonoidalCategory

variable {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (M X : C) [MonObj M] [ModObj M X]

/-- The image under a monoidal functor `F` of a morphism `Y ⊗ Z ⟶ Z ⊗ Z` of the form
`(y, z) ↦ (s (y, z), z)` is the morphism of the same form for `μ ≫ F.map s`, up to the
tensorators. No action or monoid structure is assumed. -/
theorem map_lift_snd {Y Z : C} (s : Y ⊗ Z ⟶ Z) :
    F.map (lift s (snd Y Z)) =
      δ F Y Z ≫ lift (LaxMonoidal.μ F Y Z ≫ F.map s) (snd (F.obj Y) (F.obj Z)) ≫
        LaxMonoidal.μ F Z Z := by
  rw [← Monoidal.lift_μ, comp_lift_assoc]
  simp

/-- The image under a monoidal functor `F` of the morphism `M ⊗ X ⟶ X ⊗ X`, `(m, x) ↦ (m • x, x)`,
of an action is the corresponding morphism of the transported action, up to the tensorators. -/
theorem map_lift_smul_snd :
    letI := F.modObjObj M X
    F.map (lift γ[M,X] (snd M X)) =
      δ F M X ≫ lift γ[F.obj M,F.obj X] (snd (F.obj M) (F.obj X)) ≫ LaxMonoidal.μ F X X := by
  rw [map_lift_snd, modObjObj_smul]

/-- **Pseudo-torsors along a conservative monoidal functor.** For a monoidal functor `F` which
reflects isomorphisms, the morphism `(m, x) ↦ (m • x, x)` of an action of `M` on `X` is an
isomorphism if and only if that of the transported action of `F.obj M` on `F.obj X` is. -/
theorem isIso_lift_smul_snd_modObjObj_iff [F.ReflectsIsomorphisms] :
    letI := F.modObjObj M X
    IsIso (lift γ[F.obj M,F.obj X] (snd (F.obj M) (F.obj X))) ↔ IsIso (lift γ[M,X] (snd M X)) := by
  let := F.modObjObj M X
  rw [← isIso_iff_of_reflects_iso _ F, map_lift_smul_snd, isIso_comp_left_iff,
    isIso_comp_right_iff]

end Cartesian

end CategoryTheory.Functor
