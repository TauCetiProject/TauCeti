/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.CategoryTheory.Monoidal.Cartesian.FreeAction
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Stabilizer

/-!
# The groupoid object of an action of a relative group object

Let `A` be a presheaf of sets on `C`, let `G` be a group object of the category of presheaves over
`A`, and let `G` act on a presheaf `X` over `A`. The *action groupoid* is the groupoid object with
objects `X` and arrows `G ×_A X`, where `(g, x)` is an arrow from `x` to `g • x`. The composite of
`(g, x)` followed by `(h, g • x)` is `(h * g, x)`, the identity of `x` is `(1, x)`, and the inverse
of `(g, x)` is `(g⁻¹, g • x)`.

The action groupoid of an action of a sheaf of groups on a sheaf, for which `A` is terminal, is
`CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid`. Here `G` is only a family of groups
over `A`, for instance a group algebraic space over a scheme.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.ofModObj G X`: the action groupoid.
* `TauCeti.CategoryTheory.GroupoidObject.isIso_stabilizer_ofModObj_hom_iff`: the action is free if
  and only if the stabilizer of the action groupoid is trivial.
* `TauCeti.CategoryTheory.GroupoidObject.isIso_stabilizerι_ofModObj_iff`: the action is trivial if
  and only if the stabilizer is all of `G ×_A X`.

## References

* [Stacks Project, Definition 78.16.2](https://stacks.math.columbia.edu/tag/0448)
-/

public section

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

open scoped MonObj Obj

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {A : Cᵒᵖ ⥤ Type w}

attribute [local instance] Over.cartesianMonoidalCategory

/-! ### The action groupoid -/

section ModObj

variable {G X : Over A} {U : Cᵒᵖ}

/-- A morphism over `A` preserves the image of a section in `A`. -/
private lemma hom_app_left_app {Z W : Over A} (k : Z ⟶ W) (z : Z.left.obj U) :
    W.hom.app U (k.left.app U z) = Z.hom.app U z :=
  congr($(Over.w k).app U z)

/-- Two sections of a presheaf over `A` with the same image in `A` are the values of two points at
one section. -/
private lemma exists_points {Z W : Over A} (z : Z.left.obj U) (w : W.left.obj U)
    (h : Z.hom.app U z = W.hom.app U w) : ∃ y : (Z ⊗ W).left.obj U,
      (fst Z W).left.app U y = z ∧ (snd Z W).left.app U y = w :=
  ⟨FunctorToTypes.pullbackMk z w h, FunctorToTypes.fst_app_pullbackMk z w h,
    FunctorToTypes.snd_app_pullbackMk z w h⟩

section Comp

variable [MonObj G]

/-- The composite of the arrows defined by two points `f` and `f'` of `G ×_A X` and a section `y` of
their source is defined by the composite of the points. The laws of the action groupoid follow from
this and from the laws for points. -/
private lemma actionComp_left_app_pullbackMk {T : Over A} {f f' k : T ⟶ G ⊗ X}
    (e : TauCeti.ModObj.actionComp f f' = k) (y : T.left.obj U)
    (h : (G ⊗ X).hom.app U (f.left.app U y) = (G ⊗ X).hom.app U (f'.left.app U y)) :
    (TauCeti.ModObj.actionComp (fst (G ⊗ X) (G ⊗ X)) (snd (G ⊗ X) (G ⊗ X))).left.app U
      (FunctorToTypes.pullbackMk (f.left.app U y) (f'.left.app U y) h) = k.left.app U y := by
  have hy : (lift f f').left.app U y =
      FunctorToTypes.pullbackMk (f.left.app U y) (f'.left.app U y) h :=
    FunctorToTypes.pullback_app_ext
      (congr($(lift_fst f f').left.app U y).trans (FunctorToTypes.fst_app_pullbackMk _ _ h).symm)
      (congr($(lift_snd f f').left.app U y).trans (FunctorToTypes.snd_app_pullbackMk _ _ h).symm)
  have e' : lift f f' ≫ TauCeti.ModObj.actionComp (fst (G ⊗ X) (G ⊗ X)) (snd (G ⊗ X) (G ⊗ X)) =
      k := by
    rw [TauCeti.ModObj.comp_actionComp, lift_fst, lift_snd, e]
  exact (congrArg _ hy.symm).trans congr($(e').left.app U y)

variable [ModObj G X]

/-- Two composable arrows of the action groupoid lie over the same section of `A`. -/
private lemma hom_eq {r r' : (G ⊗ X).left.obj U}
    (h : γ[G,X].left.app U r = (snd G X).left.app U r') :
    (G ⊗ X).hom.app U r = (G ⊗ X).hom.app U r' :=
  (hom_app_left_app γ[G,X] r).symm.trans
    ((congrArg (X.hom.app U) h).trans (hom_app_left_app (snd G X) r'))

/-- Two composable arrows of the action groupoid are the values of two composable points at one
section. -/
private lemma exists_composable_points (r r' : (G ⊗ X).left.obj U)
    (h : γ[G,X].left.app U r = (snd G X).left.app U r') :
    ∃ (T : Over A) (f f' : T ⟶ G ⊗ X) (y : T.left.obj U),
      f ≫ γ[G,X] = f' ≫ snd G X ∧ f.left.app U y = r ∧ f'.left.app U y = r' := by
  let p := pullback.fst γ[G,X].left (snd G X).left
  let p' := pullback.snd γ[G,X].left (snd G X).left
  have w : p' ≫ (G ⊗ X).hom = p ≫ (G ⊗ X).hom :=
    (congrArg (p' ≫ ·) (Over.w (snd G X)).symm).trans
      ((pullback.condition_assoc _).symm.trans (congrArg (p ≫ ·) (Over.w γ[G,X])))
  exact ⟨Over.mk (p ≫ (G ⊗ X).hom), Over.homMk p rfl, Over.homMk p' w,
    FunctorToTypes.pullbackMk r r' h, Over.OverMorphism.ext pullback.condition,
    FunctorToTypes.fst_app_pullbackMk r r' h, FunctorToTypes.snd_app_pullbackMk r r' h⟩

end Comp

variable (G X) [GrpObj G] [ModObj G X]

/-- **The action groupoid** of an action of a group object `G` over `A` on a presheaf `X` over `A`:
its objects are the sections of `X`, and its arrows are the sections `(g, x)` of `G ×_A X`, with
source `x` and target `g • x`. The composite of `(g, x)` followed by `(h, g • x)` is `(h * g, x)`
(`ofModObj_c_app`), the identity of `x` is `(1, x)`, and the inverse of `(g, x)` is
`(g⁻¹, g • x)`. -/
@[expose, simps X R s t e i]
noncomputable def ofModObj : GroupoidObject.{w} C where
  X := X.left
  R := (G ⊗ X).left
  s := (snd G X).left
  t := γ[G,X].left
  e := (lift 1 (𝟙 X) : X ⟶ G ⊗ X).left
  i := (lift (fst G X)⁻¹ γ[G,X] : G ⊗ X ⟶ G ⊗ X).left
  c U r r' h :=
    (TauCeti.ModObj.actionComp (fst (G ⊗ X) (G ⊗ X)) (snd (G ⊗ X) (G ⊗ X))).left.app U
      (FunctorToTypes.pullbackMk r r' (by exact hom_eq h))
  map_c U V φ r r' h := by
    rw [← NatTrans.naturality_apply]
    exact congrArg _ (FunctorToTypes.map_pullbackMk φ r r' (hom_eq h))
  -- The value of a composite over `A` at a section is the composite of the values, and the value of
  -- `𝟙` at a section is that section, by definition. So each law below is the law for points of
  -- `G ⊗ X`, evaluated at a section; the laws for one arrow are those for the point `𝟙 (G ⊗ X)`.
  s_e U x := by exact congr($(lift_snd (1 : X ⟶ G) (𝟙 X)).left.app U x)
  t_e U x := by exact congr($(TauCeti.ModObj.actionUnit_smul (G := G) (X := X)).left.app U x)
  s_c U r r' h := by
    obtain ⟨y, rfl, rfl⟩ := exists_points r r' (hom_eq h)
    exact (congrArg _ (actionComp_left_app_pullbackMk rfl y _)).trans
      congr($(lift_snd _ (fst (G ⊗ X) (G ⊗ X) ≫ snd G X)).left.app U y)
  t_c U r r' h := by
    obtain ⟨T, f, f', y, e, rfl, rfl⟩ := exists_composable_points r r' h
    exact (congrArg _ (actionComp_left_app_pullbackMk rfl y _)).trans
      congr($(TauCeti.ModObj.actionComp_smul f f' e).left.app U y)
  e_c U r := by
    exact actionComp_left_app_pullbackMk (TauCeti.ModObj.actionUnit_actionComp (𝟙 (G ⊗ X))) r _
  c_e U r := by
    exact actionComp_left_app_pullbackMk (TauCeti.ModObj.actionComp_actionUnit (𝟙 (G ⊗ X))) r _
  c_assoc U r r' r'' h h' := by
    obtain ⟨z, rfl, rfl⟩ := exists_points r' r'' (hom_eq h')
    obtain ⟨y, rfl, rfl⟩ := exists_points r z
      ((hom_eq h).trans (hom_app_left_app (fst (G ⊗ X) (G ⊗ X)) z))
    let f := fst (G ⊗ X) ((G ⊗ X) ⊗ (G ⊗ X))
    let f' := snd (G ⊗ X) ((G ⊗ X) ⊗ (G ⊗ X)) ≫ fst (G ⊗ X) (G ⊗ X)
    let f'' := snd (G ⊗ X) ((G ⊗ X) ⊗ (G ⊗ X)) ≫ snd (G ⊗ X) (G ⊗ X)
    exact (congrArg _ (FunctorToTypes.pullbackMk_congr
        (actionComp_left_app_pullbackMk (f := f) (f' := f') rfl y _) rfl _)).trans
      ((actionComp_left_app_pullbackMk (f' := f'')
        (TauCeti.ModObj.actionComp_assoc f f' f'') y _).trans
      ((congrArg _ (FunctorToTypes.pullbackMk_congr rfl
        (actionComp_left_app_pullbackMk (f := f') (f' := f'') rfl y _) _)).trans
        (actionComp_left_app_pullbackMk (f := f) rfl y _)).symm)
  s_i U r := by exact congr($(lift_snd (fst G X)⁻¹ γ[G,X]).left.app U r)
  t_i U r := by exact congr($(TauCeti.ModObj.actionInv_smul (G := G) (X := X)).left.app U r)
  c_i U r := by
    exact actionComp_left_app_pullbackMk (TauCeti.ModObj.actionComp_actionInv (𝟙 (G ⊗ X))) r _
  i_c U r := by
    exact actionComp_left_app_pullbackMk (TauCeti.ModObj.actionInv_actionComp (𝟙 (G ⊗ X))) r _

variable {G X}

/-- **Composition in the action groupoid**: the composite of `(g, x)` followed by `(h, g • x)` is
`(h * g, x)`. It is stated for the arrows defined by two points `f` and `f'` of `G ×_A X` and a
section `y` of their source. -/
lemma ofModObj_c_app {T : Over A} (f f' : T ⟶ G ⊗ X) (y : T.left.obj U)
    (h : (ofModObj G X).t.app U (f.left.app U y) = (ofModObj G X).s.app U (f'.left.app U y)) :
    (ofModObj G X).c (f.left.app U y) (f'.left.app U y) h =
      (lift ((f' ≫ fst G X) * (f ≫ fst G X)) (f ≫ snd G X)).left.app U y :=
  actionComp_left_app_pullbackMk rfl y _

variable (X) in
omit [ModObj G X] in
/-- The morphism `X ×_A X ⟶ X × X`, `(x, y) ↦ (y, x)`, is a monomorphism. -/
private lemma mono_lift_snd_fst_left :
    Mono (lift (snd X X).left (fst X X).left : (X ⊗ X).left ⟶ X.left ⊗ X.left) :=
  have : JointlyMono₂ (snd X X).left (fst X X).left :=
    ⟨fun _ _ _ h₁ h₂ ↦ pullback.hom_ext h₂ h₁⟩
  JointlyMono₂.mono_lift _ _

/-- **An action is free if and only if the stabilizer of its action groupoid is trivial**, that is,
equal to `X`. -/
theorem isIso_stabilizer_ofModObj_hom_iff :
    IsIso (ofModObj G X).stabilizer.hom ↔ TauCeti.ModObj.IsFree G X := by
  -- `(g, x) ↦ (x, g • x)` is `(g, x) ↦ (g • x, x)` followed by the monomorphism
  -- `X ×_A X ⟶ X × X`, `(x, y) ↦ (y, x)`
  let m : (X ⊗ X).left ⟶ X.left ⊗ X.left := lift (snd X X).left (fst X X).left
  have hm : Mono m := mono_lift_snd_fst_left X
  have e : (ModObj.leftSMul G X).left ≫ m = lift (snd G X).left γ[G,X].left := by
    rw [comp_lift, ← Over.comp_left, ← Over.comp_left, ModObj.leftSMul, lift_fst, lift_snd]
  have h : Mono (lift (snd G X).left γ[G,X].left) ↔ Mono (ModObj.leftSMul G X) := by
    rw [← e]
    exact ⟨fun h ↦ have := mono_of_mono (ModObj.leftSMul G X).left m; Over.mono_of_mono_left _,
      fun h ↦ mono_comp _ _⟩
  exact (mono_lift_iff_isIso_stabilizer_hom (ofModObj G X)).symm.trans
    (h.trans TauCeti.ModObj.isFree_iff_mono_leftSMul.symm)

/-- The stabilizer of the action groupoid is all of `G ×_A X` if and only if the action is
trivial. -/
theorem isIso_stabilizerι_ofModObj_iff :
    IsIso (ofModObj G X).stabilizerι ↔ γ[G,X] = snd G X := by
  rw [isIso_stabilizerι_iff, ofModObj_s, ofModObj_t]
  exact ⟨fun h ↦ Over.OverMorphism.ext h.symm, fun h ↦ congrArg CommaMorphism.left h.symm⟩

end ModObj

end TauCeti.CategoryTheory.GroupoidObject
