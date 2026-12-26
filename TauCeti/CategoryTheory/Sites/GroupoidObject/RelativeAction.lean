/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.FreeAction
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Stabilizer

import TauCeti.CategoryTheory.Comma.Presheaf.OverSection
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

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

universe v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

open scoped MonObj Obj

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {A : Cᵒᵖ ⥤ Type v}

attribute [local instance] Over.cartesianMonoidalCategory

/-! ### Composition of points of `G ×_A X` -/

section Comp

variable {G X T : Over A} [GrpObj G] [ModObj G X]

/-- The point `(h * g, x)`, for `f = (g, x)` and `f' = (h, y)`. -/
private noncomputable def mulPt (f f' : T ⟶ G ⊗ X) : T ⟶ G ⊗ X :=
  lift ((f' ≫ fst G X) * (f ≫ fst G X)) (f ≫ snd G X)

omit [ModObj G X] in
private lemma mulPt_snd (f f' : T ⟶ G ⊗ X) : mulPt f f' ≫ snd G X = f ≫ snd G X :=
  lift_snd _ _

omit [ModObj G X] in
private lemma mulPt_fst (f f' : T ⟶ G ⊗ X) :
    mulPt f f' ≫ fst G X = (f' ≫ fst G X) * (f ≫ fst G X) :=
  lift_fst _ _

private lemma mulPt_act (f f' : T ⟶ G ⊗ X) (h : f ≫ γ[G,X] = f' ≫ snd G X) :
    mulPt f f' ≫ γ[G,X] = f' ≫ γ[G,X] := by
  rw [TauCeti.comp_smul_eq_fst_smul_snd, mulPt_fst, mulPt_snd, mul_smul,
    ← TauCeti.comp_smul_eq_fst_smul_snd f, h, ← TauCeti.comp_smul_eq_fst_smul_snd]

omit [ModObj G X] in
private lemma mulPt_assoc (f f' f'' : T ⟶ G ⊗ X) :
    mulPt (mulPt f f') f'' = mulPt f (mulPt f' f'') := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp only [mulPt_snd])
  simp only [mulPt_fst, mul_assoc]

variable (G X) in
/-- The morphism `x ↦ (1, x)`. -/
private noncomputable abbrev unitHom : X ⟶ G ⊗ X :=
  lift 1 (𝟙 X)

variable (G X) in
/-- The morphism `(g, x) ↦ (g⁻¹, g • x)`. -/
private noncomputable abbrev invHom : G ⊗ X ⟶ G ⊗ X :=
  lift (fst G X)⁻¹ γ[G,X]

omit [ModObj G X] in
private lemma unitHom_snd : unitHom G X ≫ snd G X = 𝟙 X :=
  lift_snd _ _

omit [ModObj G X] in
private lemma unitHom_fst : unitHom G X ≫ fst G X = 1 :=
  lift_fst _ _

private lemma unitHom_act : unitHom G X ≫ γ[G,X] = 𝟙 X := by
  rw [TauCeti.comp_smul_eq_fst_smul_snd, unitHom_fst, unitHom_snd, one_smul]

private lemma invHom_snd : invHom G X ≫ snd G X = γ[G,X] :=
  lift_snd _ _

private lemma invHom_fst : invHom G X ≫ fst G X = (fst G X)⁻¹ :=
  lift_fst _ _

private lemma invHom_act : invHom G X ≫ γ[G,X] = snd G X := by
  have h := TauCeti.comp_smul_eq_fst_smul_snd (𝟙 (G ⊗ X))
  simp only [Category.id_comp] at h
  rw [TauCeti.comp_smul_eq_fst_smul_snd, invHom_fst, invHom_snd, h, inv_smul_smul]

omit [ModObj G X] in
private lemma unit_mulPt (f : T ⟶ G ⊗ X) : mulPt ((f ≫ snd G X) ≫ unitHom G X) f = f := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [mulPt_fst, Category.assoc _ (unitHom G X), unitHom_fst, MonObj.comp_one, mul_one]
  · rw [mulPt_snd, Category.assoc _ (unitHom G X), unitHom_snd, Category.comp_id]

private lemma mulPt_unit (f : T ⟶ G ⊗ X) : mulPt f ((f ≫ γ[G,X]) ≫ unitHom G X) = f := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (mulPt_snd _ _)
  rw [mulPt_fst, Category.assoc _ (unitHom G X), unitHom_fst, MonObj.comp_one, one_mul]

private lemma mulPt_inv (f : T ⟶ G ⊗ X) :
    mulPt f (f ≫ invHom G X) = (f ≫ snd G X) ≫ unitHom G X := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [mulPt_fst, Category.assoc, invHom_fst, GrpObj.comp_inv, inv_mul_cancel, Category.assoc,
      unitHom_fst, MonObj.comp_one]
  · rw [mulPt_snd, Category.assoc _ (unitHom G X), unitHom_snd, Category.comp_id]

private lemma inv_mulPt (f : T ⟶ G ⊗ X) :
    mulPt (f ≫ invHom G X) f = (f ≫ γ[G,X]) ≫ unitHom G X := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [mulPt_fst, Category.assoc, invHom_fst, GrpObj.comp_inv, mul_inv_cancel, Category.assoc,
      unitHom_fst, MonObj.comp_one]
  · rw [mulPt_snd, Category.assoc, invHom_snd, Category.assoc, unitHom_snd, Category.comp_id]

omit [ModObj G X] in
private lemma comp_mulPt {T' : Over A} (k : T' ⟶ T) (f f' : T ⟶ G ⊗ X) :
    k ≫ mulPt f f' = mulPt (k ≫ f) (k ≫ f') := by
  rw [mulPt, comp_lift, MonObj.comp_mul, mulPt]
  simp only [Category.assoc]

end Comp

/-! ### The action groupoid -/

section ModObj

variable (G X : Over A) [GrpObj G] [ModObj G X] {U V : Cᵒᵖ}

/-- The sections of `G ×_A X` over a section `a` of `A`. By `Over.yonedaMkEquiv` they are the points
of `G ×_A X` with values in the presheaf represented by `U`, over `A` by `a`. -/
private abbrev SectionsOver (a : A.obj U) : Type v :=
  {r : (G ⊗ X).left.obj U // (G ⊗ X).hom.app U r = a}

variable {G X}

/-- The composite `(h * g, x)` of two sections `(g, x)` and `(h, g • x)` of `G ×_A X`. -/
private noncomputable def secMul {a : A.obj U} (r r' : SectionsOver G X a) : SectionsOver G X a :=
  Over.yonedaMkEquiv a _
    (mulPt ((Over.yonedaMkEquiv a _).symm r) ((Over.yonedaMkEquiv a _).symm r'))

private lemma hom_eq {r r' : (G ⊗ X).left.obj U}
    (h : γ[G,X].left.app U r = (snd G X).left.app U r') :
    (G ⊗ X).hom.app U r' = (G ⊗ X).hom.app U r :=
  (Over.hom_app_left_app (snd G X) r').symm.trans
    ((congrArg (X.hom.app U) h.symm).trans (Over.hom_app_left_app γ[G,X] r))

omit [ModObj G X] in
/-- The base section in `secMul` may be replaced by an equal one. -/
private lemma secMul_congr {a a' : A.obj U} (h : a = a') {r r' : SectionsOver G X a}
    {r₁ r₁' : SectionsOver G X a'} (e : r.val = r₁.val) (e' : r'.val = r₁'.val) :
    (secMul r r').val = (secMul r₁ r₁').val := by
  subst h
  rw [Subtype.ext e, Subtype.ext e']

omit [ModObj G X] in
private lemma secMul_assoc {a : A.obj U} (r r' r'' : SectionsOver G X a) :
    secMul (secMul r r') r'' = secMul r (secMul r' r'') := by
  simp only [secMul, Equiv.symm_apply_apply, mulPt_assoc]

omit [ModObj G X] in
private lemma snd_secMul {a : A.obj U} (r r' : SectionsOver G X a) :
    (snd G X).left.app U (secMul r r').val = (snd G X).left.app U r.val := by
  rw [secMul, ← Over.yonedaMkEquiv_comp, mulPt_snd, Over.yonedaMkEquiv_comp, Equiv.apply_symm_apply]

private lemma act_secMul {a : A.obj U} (r r' : SectionsOver G X a)
    (h : γ[G,X].left.app U r.val = (snd G X).left.app U r'.val) :
    γ[G,X].left.app U (secMul r r').val = γ[G,X].left.app U r'.val := by
  have h' : (Over.yonedaMkEquiv a _).symm r ≫ γ[G,X] =
      (Over.yonedaMkEquiv a _).symm r' ≫ snd G X := by
    rw [Over.yonedaMkEquiv_symm_comp, Over.yonedaMkEquiv_symm_comp]
    exact congrArg _ (Subtype.ext h)
  refine (Over.yonedaMkEquiv_comp (Z := G ⊗ X) _ γ[G,X]).symm.trans ?_
  rw [mulPt_act _ _ h']
  refine (Over.yonedaMkEquiv_comp (Z := G ⊗ X) _ γ[G,X]).trans ?_
  rw [Equiv.apply_symm_apply]

omit [ModObj G X] in
private lemma map_secMul (φ : U ⟶ V) {a : A.obj U} (r r' : SectionsOver G X a)
    (r₁ r₁' : SectionsOver G X (A.map φ a)) (h : (G ⊗ X).left.map φ r.val = r₁.val)
    (h' : (G ⊗ X).left.map φ r'.val = r₁'.val) :
    (G ⊗ X).left.map φ (secMul r r').val = (secMul r₁ r₁').val := by
  obtain ⟨_, _⟩ := r₁
  obtain ⟨_, _⟩ := r₁'
  subst h h'
  rw [secMul, secMul, ← Over.yonedaMkMap_comp_symm, ← Over.yonedaMkMap_comp_symm, ← comp_mulPt,
    Over.yonedaMkEquiv_map_comp]

variable (G X)

/-- The composite `(h * g, x)` of two composable arrows `(g, x)` and `(h, g • x)` of the action
groupoid `ofModObj G X`; see `ofModObj_c_app`. -/
noncomputable def ofModObjComp (r r' : (G ⊗ X).left.obj U)
    (h : γ[G,X].left.app U r = (snd G X).left.app U r') : (G ⊗ X).left.obj U :=
  (secMul ⟨r, rfl⟩ ⟨r', hom_eq h⟩).val

/-- **The action groupoid** of an action of a group object `G` over `A` on a presheaf `X` over `A`:
its objects are the sections of `X`, and its arrows are the sections `(g, x)` of `G ×_A X`, with
source `x` and target `g • x`. The composite of `(g, x)` followed by `(h, g • x)` is `(h * g, x)`
(`ofModObj_c_app`), the identity of `x` is `(1, x)`, and the inverse of `(g, x)` is
`(g⁻¹, g • x)`. -/
@[expose, simps X R s t e i]
noncomputable def ofModObj : GroupoidObject.{v} C where
  X := X.left
  R := (G ⊗ X).left
  s := (snd G X).left
  t := γ[G,X].left
  e := (lift 1 (𝟙 X) : X ⟶ G ⊗ X).left
  i := (lift (fst G X)⁻¹ γ[G,X] : G ⊗ X ⟶ G ⊗ X).left
  c _ r r' h := ofModObjComp G X r r' h
  map_c U V φ r r' h := by
    have ha := NatTrans.naturality_apply (G ⊗ X).hom φ r
    have ha' := (NatTrans.naturality_apply (G ⊗ X).hom φ r').trans
      (congrArg (A.map φ) (hom_eq h))
    exact (map_secMul φ _ _ ⟨_, ha⟩ ⟨_, ha'⟩ rfl rfl).trans (secMul_congr ha.symm rfl rfl)
  s_e U x := by exact congr($(unitHom_snd (G := G) (X := X)).left.app U x)
  t_e U x := by exact congr($(unitHom_act (G := G) (X := X)).left.app U x)
  s_c U r r' h := by exact snd_secMul _ _
  t_c U r r' h := by exact act_secMul _ _ h
  e_c U r := by
    have hx : X.hom.app U ((snd G X).left.app U r) = (G ⊗ X).hom.app U r :=
      Over.hom_app_left_app (snd G X) r
    have he := (Over.hom_app_left_app (unitHom G X) _).trans hx
    refine (secMul_congr (r₁ := ⟨_, he⟩) (r₁' := ⟨r, rfl⟩) he rfl rfl).trans ?_
    have h : (Over.yonedaMkEquiv _ _).symm ⟨_, he⟩ =
        ((Over.yonedaMkEquiv _ (G ⊗ X)).symm ⟨r, rfl⟩ ≫ snd G X) ≫ unitHom G X := by
      rw [Over.yonedaMkEquiv_symm_comp, Over.yonedaMkEquiv_symm_comp]
    rw [secMul, h, unit_mulPt, Equiv.apply_symm_apply]
  c_e U r := by
    have hx : X.hom.app U (γ[G,X].left.app U r) = (G ⊗ X).hom.app U r :=
      Over.hom_app_left_app (Z := G ⊗ X) γ[G,X] r
    have he := (Over.hom_app_left_app (unitHom G X) _).trans hx
    have h : (Over.yonedaMkEquiv _ _).symm ⟨_, he⟩ =
        ((Over.yonedaMkEquiv _ (G ⊗ X)).symm ⟨r, rfl⟩ ≫ γ[G,X]) ≫ unitHom G X := by
      rw [Over.yonedaMkEquiv_symm_comp, Over.yonedaMkEquiv_symm_comp]
    rw [ofModObjComp, secMul, h, mulPt_unit, Equiv.apply_symm_apply]
  c_assoc U r r' r'' h h' := by
    refine (secMul_congr (r₁ := secMul ⟨r, rfl⟩ ⟨r', hom_eq h⟩)
      (r₁' := ⟨r'', (hom_eq h').trans (hom_eq h)⟩) (secMul _ _).property rfl rfl).trans ?_
    rw [secMul_assoc]
    exact secMul_congr rfl rfl (secMul_congr (hom_eq h).symm rfl rfl)
  s_i U r := by exact congr($(invHom_snd (G := G) (X := X)).left.app U r)
  t_i U r := by exact congr($(invHom_act (G := G) (X := X)).left.app U r)
  c_i U r := by
    have h : (Over.yonedaMkEquiv _ _).symm ⟨_, Over.hom_app_left_app (invHom G X) r⟩ =
        (Over.yonedaMkEquiv _ (G ⊗ X)).symm ⟨r, rfl⟩ ≫ invHom G X := by
      rw [Over.yonedaMkEquiv_symm_comp]
    rw [ofModObjComp, secMul, h, mulPt_inv, Over.yonedaMkEquiv_comp, Over.yonedaMkEquiv_comp,
      Equiv.apply_symm_apply]
  i_c U r := by
    have hi := Over.hom_app_left_app (invHom G X) r
    refine (secMul_congr (r₁ := ⟨_, hi⟩) (r₁' := ⟨r, rfl⟩) hi rfl rfl).trans ?_
    have h : (Over.yonedaMkEquiv _ _).symm ⟨_, hi⟩ =
        (Over.yonedaMkEquiv _ (G ⊗ X)).symm ⟨r, rfl⟩ ≫ invHom G X := by
      rw [Over.yonedaMkEquiv_symm_comp]
    rw [secMul, h, inv_mulPt, Over.yonedaMkEquiv_comp, Over.yonedaMkEquiv_comp,
      Equiv.apply_symm_apply]

variable {G X}

/-- **Composition in the action groupoid**: the composite of `(g, x)` followed by `(h, g • x)` is
`(h * g, x)`. It is stated for the arrows defined by two points `f` and `f'` of `G ×_A X` and a
section `y` of their source. -/
lemma ofModObj_c_app {T : Over A} (f f' : T ⟶ G ⊗ X) (y : T.left.obj U)
    (h : (ofModObj G X).t.app U (f.left.app U y) = (ofModObj G X).s.app U (f'.left.app U y)) :
    (ofModObj G X).c (f.left.app U y) (f'.left.app U y) h =
      (lift ((f' ≫ fst G X) * (f ≫ fst G X)) (f ≫ snd G X)).left.app U y := by
  have hf := Over.hom_app_left_app f y
  have hf' := Over.hom_app_left_app f' y
  refine (secMul_congr (r₁ := ⟨_, hf⟩) (r₁' := ⟨_, hf'⟩) hf rfl rfl).trans ?_
  have e (k : T ⟶ G ⊗ X) (hk : (G ⊗ X).hom.app U (k.left.app U y) = T.hom.app U y) :
      (Over.yonedaMkEquiv _ _).symm ⟨_, hk⟩ = (Over.yonedaMkEquiv _ T).symm ⟨y, rfl⟩ ≫ k := by
    rw [Over.yonedaMkEquiv_symm_comp]
  rw [secMul, e f hf, e f' hf', ← comp_mulPt, Over.yonedaMkEquiv_comp, Equiv.apply_symm_apply,
    mulPt]

/-- **An action is free if and only if the stabilizer of its action groupoid is trivial**, that is,
equal to `X`. -/
theorem isIso_stabilizer_ofModObj_hom_iff :
    IsIso (ofModObj G X).stabilizer.hom ↔ TauCeti.ModObj.IsFree G X := by
  -- `(g, x) ↦ (x, g • x)` is `(g, x) ↦ (g • x, x)` followed by the monomorphism
  -- `X ×_A X ⟶ X × X`, `(x, y) ↦ (y, x)`
  let m : (X ⊗ X).left ⟶ X.left ⊗ X.left := lift (snd X X).left (fst X X).left
  have hm : Mono m := ⟨fun f g h ↦ by
    have h₁ : f ≫ (fst X X).left = g ≫ (fst X X).left := by simpa [m] using congr($h ≫ snd _ _)
    have h₂ : f ≫ (snd X X).left = g ≫ (snd X X).left := by simpa [m] using congr($h ≫ fst _ _)
    rw [Over.fst_left] at h₁
    rw [Over.snd_left] at h₂
    exact pullback.hom_ext h₁ h₂⟩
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
