/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.FreeAction
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Stabilizer

import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

/-!
# The groupoid object of an action of a relative group object

Let `A` be a presheaf of sets on `C`, let `G` be a group object of the category of presheaves over
`A`, and let `G` act on a presheaf `X` over `A`. The *action groupoid* is the groupoid object with
objects `X` and arrows `G ×_A X`, where `(g, x)` is an arrow from `x` to `g • x`. The composite of
`(g, x)` followed by `(h, g • x)` is `(h * g, x)`, the identity of `x` is `(1, x)`, and the inverse
of `(g, x)` is `(g⁻¹, g • x)`.

The action groupoid of an action of a sheaf of groups on a sheaf, for which `A` is terminal, is
`TauCeti.CategoryTheory.EquivariantSheaf.actionGroupoid`. Here `G` is only a family of groups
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

/-! ### Sections as points

A section `z` over `U` of a presheaf over `A` is a morphism over `A` from the presheaf represented
by `U`, with the structure morphism given by the image `a` of `z` in `A`. -/

section Points

variable {U V : Cᵒᵖ} {Z W : Over A}

/-- The presheaf represented by `U`, over `A` by the section `a` of `A`. -/
private abbrev base (a : A.obj U) : Over A :=
  Over.mk (yonedaEquiv.symm a : yoneda.obj U.unop ⟶ A)

/-- The point with values in `U` defined by a section. -/
private def pt (a : A.obj U) (z : Z.left.obj U) (h : Z.hom.app U z = a) : base a ⟶ Z :=
  Over.homMk (yonedaEquiv.symm z)
    ((yonedaEquiv_symm_naturality_right _ _ _).trans (congrArg yonedaEquiv.symm h))

/-- The section defined by a point with values in `U`. -/
private def sec {a : A.obj U} (f : base a ⟶ Z) : Z.left.obj U :=
  yonedaEquiv f.left

private lemma sec_pt (a : A.obj U) (z : Z.left.obj U) (h : Z.hom.app U z = a) :
    sec (pt a z h) = z :=
  yonedaEquiv.apply_symm_apply z

private lemma sec_injective {a : A.obj U} {f g : base a ⟶ Z} (h : sec f = sec g) : f = g :=
  Over.OverMorphism.ext (yonedaEquiv.injective h)

private lemma sec_comp {a : A.obj U} (f : base a ⟶ Z) (k : Z ⟶ W) :
    sec (f ≫ k) = k.left.app U (sec f) :=
  yonedaEquiv_comp _ _

private lemma pt_app (a : A.obj U) (z : Z.left.obj U) (h : Z.hom.app U z = a) (k : Z ⟶ W)
    (h' : W.hom.app U (k.left.app U z) = a) : pt a (k.left.app U z) h' = pt a z h ≫ k :=
  sec_injective (by rw [sec_pt, sec_comp, sec_pt])

private lemma hom_left_app (k : Z ⟶ W) (z : Z.left.obj U) :
    W.hom.app U (k.left.app U z) = Z.hom.app U z :=
  congr($(Over.w k).app U z)

/-- The morphism of representable presheaves over `A` induced by a morphism of `C`. -/
private def res (φ : U ⟶ V) (a : A.obj U) : base (A.map φ a) ⟶ base a :=
  Over.homMk (yoneda.map φ.unop) (yonedaEquiv_symm_map φ a).symm

private lemma sec_res_comp (φ : U ⟶ V) {a : A.obj U} (f : base a ⟶ Z) :
    sec (res φ a ≫ f) = Z.left.map φ (sec f) :=
  (yonedaEquiv_naturality' _ _).symm

private lemma pt_map (φ : U ⟶ V) (a : A.obj U) (z : Z.left.obj U) (h : Z.hom.app U z = a)
    (h' : Z.hom.app V (Z.left.map φ z) = A.map φ a) :
    pt (A.map φ a) (Z.left.map φ z) h' = res φ a ≫ pt a z h :=
  sec_injective (by rw [sec_pt, sec_res_comp, sec_pt])

end Points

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

variable {G X} in
/-- The composite `(h * g, x)` of two sections `(g, x)` and `(h, g • x)` of `G ×_A X`. -/
private noncomputable def secMul (a : A.obj U) (r r' : (G ⊗ X).left.obj U)
    (hr : (G ⊗ X).hom.app U r = a) (hr' : (G ⊗ X).hom.app U r' = a) : (G ⊗ X).left.obj U :=
  sec (mulPt (pt a r hr) (pt a r' hr'))

variable {G X} in
private lemma hom_eq {r r' : (G ⊗ X).left.obj U}
    (h : γ[G,X].left.app U r = (snd G X).left.app U r') :
    (G ⊗ X).hom.app U r' = (G ⊗ X).hom.app U r :=
  (hom_left_app (snd G X) r').symm.trans
    ((congrArg (X.hom.app U) h.symm).trans (hom_left_app γ[G,X] r))

variable {G X} in
omit [ModObj G X] in
private lemma hom_secMul (a : A.obj U) (r r' : (G ⊗ X).left.obj U)
    (hr : (G ⊗ X).hom.app U r = a) (hr' : (G ⊗ X).hom.app U r' = a) :
    (G ⊗ X).hom.app U (secMul a r r' hr hr') = a := by
  have h := hom_left_app (snd G X) (secMul a r r' hr hr')
  rw [secMul, ← sec_comp, mulPt_snd, sec_comp, sec_pt, hom_left_app] at h
  exact h.symm.trans hr

variable {G X} in
omit [ModObj G X] in
private lemma pt_secMul (a : A.obj U) (r r' : (G ⊗ X).left.obj U)
    (hr : (G ⊗ X).hom.app U r = a) (hr' : (G ⊗ X).hom.app U r' = a) :
    pt a (secMul a r r' hr hr') (hom_secMul a r r' hr hr') = mulPt (pt a r hr) (pt a r' hr') :=
  sec_injective (sec_pt _ _ _)

variable {G X} in
omit [ModObj G X] in
/-- The base section in `secMul` may be replaced by an equal one. -/
private lemma secMul_congr {a a' : A.obj U} (h : a = a') {r r₁ r' r₁' : (G ⊗ X).left.obj U}
    (e : r = r₁) (e' : r' = r₁') (hr : (G ⊗ X).hom.app U r = a)
    (hr' : (G ⊗ X).hom.app U r' = a) :
    secMul a r r' hr hr' = secMul a' r₁ r₁' (e ▸ h ▸ hr) (e' ▸ h ▸ hr') := by
  subst h e e'
  rfl

variable {G X} in
private lemma act_pt {a : A.obj U} {r r' : (G ⊗ X).left.obj U}
    (hr : (G ⊗ X).hom.app U r = a) (hr' : (G ⊗ X).hom.app U r' = a)
    (h : γ[G,X].left.app U r = (snd G X).left.app U r') :
    pt a r hr ≫ γ[G,X] = pt a r' hr' ≫ snd G X :=
  sec_injective (by rw [sec_comp, sec_comp, sec_pt, sec_pt, h])

variable {G X} in
omit [ModObj G X] in
private lemma secMul_assoc (a : A.obj U) (r r' r'' : (G ⊗ X).left.obj U)
    (hr : (G ⊗ X).hom.app U r = a) (hr' : (G ⊗ X).hom.app U r' = a)
    (hr'' : (G ⊗ X).hom.app U r'' = a) :
    secMul a (secMul a r r' hr hr') r'' (hom_secMul a r r' hr hr') hr'' =
      secMul a r (secMul a r' r'' hr' hr'') hr (hom_secMul a r' r'' hr' hr'') :=
  have h : mulPt (pt a (secMul a r r' hr hr') (hom_secMul a r r' hr hr')) (pt a r'' hr'') =
      mulPt (pt a r hr) (pt a (secMul a r' r'' hr' hr'') (hom_secMul a r' r'' hr' hr'')) := by
    rw [pt_secMul, pt_secMul, mulPt_assoc]
  congrArg sec h

/-- The composite `(h * g, x)` of two composable arrows `(g, x)` and `(h, g • x)` of the action
groupoid `ofModObj G X`; see `ofModObj_c_app`. -/
noncomputable def ofModObjComp (r r' : (G ⊗ X).left.obj U)
    (h : γ[G,X].left.app U r = (snd G X).left.app U r') : (G ⊗ X).left.obj U :=
  secMul _ r r' rfl (hom_eq h)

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
    refine Eq.trans ?_ (secMul_congr ha.symm rfl rfl ha ha')
    rw [ofModObjComp, secMul, secMul, pt_map φ _ r rfl, pt_map φ _ r' (hom_eq h), ← comp_mulPt,
      sec_res_comp]
  s_e U x := by exact congr($(unitHom_snd (G := G) (X := X)).left.app U x)
  t_e U x := by exact congr($(unitHom_act (G := G) (X := X)).left.app U x)
  s_c U r r' h := by
    rw [ofModObjComp, secMul, ← sec_comp, mulPt_snd, sec_comp, sec_pt]
  t_c U r r' h := by
    rw [ofModObjComp, secMul, ← sec_comp, mulPt_act _ _ (act_pt _ _ h), sec_comp, sec_pt]
  e_c U r := by
    have hx : X.hom.app U ((snd G X).left.app U r) = (G ⊗ X).hom.app U r :=
      hom_left_app (snd G X) r
    have he := (hom_left_app (unitHom G X) _).trans hx
    refine (secMul_congr he rfl rfl rfl _).trans ?_
    rw [secMul, pt_app (Z := X) _ _ hx (unitHom G X), pt_app (Z := G ⊗ X) _ r rfl (snd G X),
      unit_mulPt, sec_pt]
  c_e U r := by
    have hx : X.hom.app U (γ[G,X].left.app U r) = (G ⊗ X).hom.app U r :=
      hom_left_app (Z := G ⊗ X) γ[G,X] r
    rw [ofModObjComp, secMul, pt_app (Z := X) _ _ hx (unitHom G X),
      pt_app (Z := G ⊗ X) _ r rfl γ[G,X], mulPt_unit, sec_pt]
  c_assoc U r r' r'' h h' := by
    exact (secMul_congr (hom_secMul _ _ _ _ _) rfl rfl _ _).trans
      ((secMul_assoc _ r r' r'' rfl (hom_eq h) ((hom_eq h').trans (hom_eq h))).trans
        (secMul_congr rfl rfl (secMul_congr (hom_eq h).symm rfl rfl _ _) _ _))
  s_i U r := by exact congr($(invHom_snd (G := G) (X := X)).left.app U r)
  t_i U r := by exact congr($(invHom_act (G := G) (X := X)).left.app U r)
  c_i U r := by
    rw [ofModObjComp, secMul, pt_app (Z := G ⊗ X) _ r rfl (invHom G X), mulPt_inv, sec_comp,
      sec_comp, sec_pt]
  i_c U r := by
    refine (secMul_congr (hom_left_app (invHom G X) r) rfl rfl _ _).trans ?_
    rw [secMul, pt_app (Z := G ⊗ X) _ r rfl (invHom G X), inv_mulPt, sec_comp, sec_comp, sec_pt]

variable {G X}

/-- **Composition in the action groupoid**: the composite of `(g, x)` followed by `(h, g • x)` is
`(h * g, x)`. It is stated for the arrows defined by two points `f` and `f'` of `G ×_A X` and a
section `y` of their source. -/
lemma ofModObj_c_app {T : Over A} (f f' : T ⟶ G ⊗ X) (y : T.left.obj U)
    (h : (ofModObj G X).t.app U (f.left.app U y) = (ofModObj G X).s.app U (f'.left.app U y)) :
    (ofModObj G X).c (f.left.app U y) (f'.left.app U y) h =
      (lift ((f' ≫ fst G X) * (f ≫ fst G X)) (f ≫ snd G X)).left.app U y := by
  have hf := hom_left_app f y
  refine (secMul_congr hf rfl rfl rfl (hom_eq h)).trans ?_
  rw [secMul, pt_app _ y rfl f, pt_app _ y rfl f', ← comp_mulPt, sec_comp, sec_pt, mulPt]

/-- For a free action, a section `(g, x)` of `G ×_A X` with `g • x = x` is `(1, x)`. -/
private lemma eq_unit_of_isFree (h : TauCeti.ModObj.IsFree G X) (r : (G ⊗ X).left.obj U)
    (hr : (snd G X).left.app U r = γ[G,X].left.app U r) :
    r = (unitHom G X).left.app U ((snd G X).left.app U r) := by
  let f := pt _ r (rfl : (G ⊗ X).hom.app U r = _)
  have hs : sec f = r := sec_pt _ _ _
  have hf : f ≫ snd G X = f ≫ γ[G,X] :=
    sec_injective ((sec_comp f _).trans
      ((congrArg _ hs).trans (hr.trans ((congrArg _ hs.symm).trans (sec_comp f _).symm))))
  have h₁ : f ≫ fst G X = 1 :=
    TauCeti.ModObj.isFree_iff.1 h _ (f ≫ snd G X) (by rw [← TauCeti.comp_smul_eq_fst_smul_snd, hf])
  have h₂ : f = (f ≫ snd G X) ≫ unitHom G X := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [h₁, Category.assoc _ (unitHom G X), unitHom_fst, MonObj.comp_one]
    · rw [Category.assoc _ (unitHom G X), unitHom_snd, Category.comp_id]
  have h₃ := congrArg sec h₂
  rwa [sec_comp, sec_comp, hs] at h₃

/-- **An action is free if and only if the stabilizer of its action groupoid is trivial**, that is,
equal to `X`. -/
theorem isIso_stabilizer_ofModObj_hom_iff :
    IsIso (ofModObj G X).stabilizer.hom ↔ TauCeti.ModObj.IsFree G X := by
  rw [isIso_stabilizer_hom_iff]
  refine ⟨fun h ↦ TauCeti.ModObj.isFree_iff.2 fun T g x hgx ↦ ?_, fun h U r hr ↦ ?_⟩
  · -- the point `(g, x)` of the presheaf of arrows has equal source and target
    have h₁ : lift g x ≫ snd G X = lift g x ≫ γ[G,X] := by
      rw [lift_snd, ← CategoryTheory.Hom.smul_def, hgx]
    have h₂ : lift g x = x ≫ unitHom G X := by
      refine Over.OverMorphism.ext (NatTrans.ext (funext fun U ↦ ?_))
      ext y
      have h₃ := h ((lift g x).left.app U y) congr($(h₁).left.app U y)
      have h₄ : (snd G X).left.app U ((lift g x).left.app U y) = x.left.app U y :=
        congr($(lift_snd g x).left.app U y)
      exact h₃.trans (congrArg ((unitHom G X).left.app U) h₄)
    have h₅ := congr($h₂ ≫ fst G X)
    rwa [lift_fst, Category.assoc, unitHom_fst, MonObj.comp_one] at h₅
  · exact eq_unit_of_isFree h r hr

/-- The stabilizer of the action groupoid is all of `G ×_A X` if and only if the action is
trivial. -/
theorem isIso_stabilizerι_ofModObj_iff :
    IsIso (ofModObj G X).stabilizerι ↔ γ[G,X] = snd G X := by
  rw [isIso_stabilizerι_iff, ofModObj_s, ofModObj_t]
  exact ⟨fun h ↦ Over.OverMorphism.ext h.symm, fun h ↦ congrArg CommaMorphism.left h.symm⟩

end ModObj

end TauCeti.CategoryTheory.GroupoidObject
