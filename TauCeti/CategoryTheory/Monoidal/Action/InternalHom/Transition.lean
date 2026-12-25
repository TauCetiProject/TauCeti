/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.RightMod
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorStrength
public import TauCeti.CategoryTheory.Monoidal.Mod.Comap

/-!
# Comparing the internal Homs out of two objects

Let a monoidal category `C` act on `M` and on `N`, let `R` represent the internal Homs out of an
object `m` of `M` (`actionRight C m ⊣ R`) and let `S` represent those out of an object `n` of `N`.
A lax left-linear functor `G : M ⥤ N` and a morphism `t : n ⟶ G.obj m` give a comparison
`R.obj Y ⟶ S.obj (G.obj Y)`, natural in `Y`: apply `G` to the evaluation and precompose with `t`.
It is compatible with the identity endomorphisms, with composition of internal Homs, and with
composition of the pairs `(G, t)`. When it is invertible at `m`, it gives a morphism of monoids
`S.obj n ⟶ R.obj m` between the internal endomorphism objects, along which the right-module
structures of `internalHomRightModFunctor` correspond.

The motivating case is a functor `F : E ⥤ C` and an exhaustion of `E` by full subcategories `M`,
`N`, … on which `F` is representable by objects `m`, `n`, …. Here `R` and `S` are the restrictions
of `F` to `M` and to `N`. For an inclusion `G : M ⥤ N`, the functor `R` is the restriction of `S`
along `G`, and an identification `e : R ≅ G ⋙ S` of left-linear functors is the comparison for a
unique `t : n ⟶ G.obj m`, by the Yoneda lemma `internalHomMap_internalHomMapPoint`.
The resulting monoid morphisms are the transition morphisms of the pro-system of algebras in the
relative reconstruction theorem of Fargues and Scholze.

## Main definitions and results

* `internalHomMap`: the comparison `R ⟶ G ⋙ S` defined by `t`, the mate of the square
  `actionRightSquare`, with `internalHomMap_id` and `internalHomMap_comp`.
* `internalHomComp_comp_internalHomMap`: compatibility with composition of internal Homs.
* `internalHomMapPoint`, `internalHomMap_internalHomMapPoint`: a transformation `R ⟶ G ⋙ S`
  compatible with the tensor comparisons is the comparison defined by its value at the identity.
* `internalEndTransition`: the morphism `S.obj n ⟶ R.obj m`. It is a morphism of monoids
  (`isMonHom_internalEndTransition`), and is functorial (`internalEndTransition_id`,
  `internalEndTransition_comp`).
* `internalHomRightModTransition`: the comparison as a natural transformation of functors to right
  `S.obj n`-modules, an isomorphism when the comparison is.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VI.10.2 and its proof.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.9.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite MonObj Functor.LaxLeftLinear
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {m : M} {n : N} {R : M ⥤ C} {S : N ⥤ C}
  (adjR : actionRight C m ⊣ R) (adjS : actionRight C n ⊣ S)
  {G : M ⥤ N} [G.LaxLeftLinear C] (t : n ⟶ G.obj m)

variable (C) in
/-- The square of functors defined by a lax left-linear functor `G` and a morphism
`t : n ⟶ G.obj m`: act on `t`, and move the action through `G`. -/
def actionRightSquare : TwoSquare (𝟭 C) (actionRight C m) (actionRight C n) G where
  app X := X ⊴ₗ t ≫ μₗ G X m
  naturality X Y f := by
    -- Write the functors of the square as actions on `m` and `n`.
    change f ⊵ₗ n ≫ Y ⊴ₗ t ≫ μₗ G Y m = (X ⊴ₗ t ≫ μₗ G X m) ≫ G.map (f ⊵ₗ m)
    rw [← action_exchange_assoc, μₗ_naturality_left, Category.assoc]

/-- The component of the square at `X` acts on `t` and then moves the action through `G`. -/
@[simp]
theorem actionRightSquare_app (X : C) :
    (actionRightSquare C t).app X = X ⊴ₗ t ≫ μₗ G X m :=
  (rfl)

/-- The comparison of internal Homs `R.obj Y ⟶ S.obj (G.obj Y)` defined by a lax left-linear
functor `G` and a morphism `t : n ⟶ G.obj m`: apply `G` and precompose with `t`. It is the mate of
`actionRightSquare C t`. -/
noncomputable def internalHomMap : R ⟶ G ⋙ S :=
  R.rightUnitor.inv ≫ mateEquiv adjR adjS (actionRightSquare C t)

/-- The component of the comparison at `Y` is that of the mate of `actionRightSquare C t`. -/
theorem internalHomMap_app (Y : M) :
    (internalHomMap adjR adjS t).app Y =
      (mateEquiv adjR adjS (actionRightSquare C t)).app Y := by
  rw [internalHomMap, NatTrans.comp_app, Functor.rightUnitor_inv_app, Category.id_comp]

/-- Evaluating the comparison is applying `t` and then the image under `G` of the evaluation. -/
@[reassoc]
theorem internalHomMap_app_eval (Y : M) :
    (internalHomMap adjR adjS t).app Y ⊵ₗ n ≫ internalHomEval adjS (G.obj Y) =
      R.obj Y ⊴ₗ t ≫ μₗ G (R.obj Y) m ≫ G.map (internalHomEval adjR Y) := by
  have h := mateEquiv_counit adjR adjS (actionRightSquare C t) Y
  rw [actionRightSquare_app, ← internalHomEval_eq_counit_app, ← internalHomEval_eq_counit_app] at h
  rw [internalHomMap_app]
  -- `h` is the claim, with the action on `n` written as the functor `actionRight C n`.
  exact h.trans (Category.assoc _ _ _)

/-- Evaluating a morphism `f : X ⟶ R.obj Y` followed by the comparison is applying `t` and then the
image under `G` of the evaluation of `f`. -/
theorem comp_internalHomMap_app_eval {X : C} {Y : M} (f : X ⟶ R.obj Y) :
    (f ≫ (internalHomMap adjR adjS t).app Y) ⊵ₗ n ≫ internalHomEval adjS (G.obj Y) =
      X ⊴ₗ t ≫ μₗ G X m ≫ G.map (f ⊵ₗ m ≫ internalHomEval adjR Y) := by
  rw [comp_actionHomLeft, Category.assoc, internalHomMap_app_eval, ← action_exchange_assoc,
    μₗ_naturality_left_assoc, ← G.map_comp]

/-- The comparison sends the identity endomorphism of `m` to `t`. -/
theorem internalEndOne_comp_internalHomMap :
    internalEndOne adjR ≫ (internalHomMap adjR adjS t).app m =
      internalEndOne adjS ≫ S.map t := by
  apply internalHom_hom_ext adjS
  rw [comp_internalHomMap_app_eval, internalEndOne_eval, ← μₗ_unitality,
    ← actionUnitIso_hom_naturality, comp_actionHomLeft, Category.assoc, internalHomEval_naturality,
    reassoc_of% internalEndOne_eval adjS]

/-- The comparison is compatible with composition of internal Homs. Let `(m, n, t)` and
`(m', n', t')` be two sets of data for the comparison, and let `φ : S.obj n' ⟶ R.obj m'` lift
postcomposition with `t'` through the comparison at `m'`. Then composing with `S.obj n'` through `φ`
and comparing agrees with comparing and then composing with `S.obj n'`. -/
theorem internalHomComp_comp_internalHomMap {m' : M} {n' : N} {R' : M ⥤ C} {S' : N ⥤ C}
    (adjR' : actionRight C m' ⊣ R') (adjS' : actionRight C n' ⊣ S') (t' : n' ⟶ G.obj m')
    (φ : S.obj n' ⟶ R.obj m') (hφ : φ ≫ (internalHomMap adjR adjS t).app m' = S.map t') (Y : M) :
    R'.obj Y ◁ φ ≫ internalHomComp adjR adjR' Y ≫ (internalHomMap adjR adjS t).app Y =
      (internalHomMap adjR' adjS' t').app Y ▷ S.obj n' ≫ internalHomComp adjS adjS' (G.obj Y) := by
  have key : S.obj n' ⊴ₗ t ≫ μₗ G (S.obj n') m ≫ G.map (φ ⊵ₗ m ≫ internalHomEval adjR m') =
      internalHomEval adjS n' ≫ t' := by
    rw [← comp_internalHomMap_app_eval, hφ, internalHomEval_naturality]
  have hcomp : (R'.obj Y ◁ φ ≫ internalHomComp adjR adjR' Y) ⊵ₗ m ≫ internalHomEval adjR Y =
      (αₗ (R'.obj Y) (S.obj n') m).hom ≫ R'.obj Y ⊴ₗ (φ ⊵ₗ m ≫ internalHomEval adjR m') ≫
        internalHomEval adjR' Y := by
    simp only [comp_actionHomLeft, Category.assoc, internalHomComp_eval,
      whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc, actionHomRight_comp]
  -- Both sides evaluate to `rhs`: evaluate at `n'`, apply `t'`, and evaluate at `m'` under `G`.
  let rhs := (αₗ (R'.obj Y) (S.obj n') n).hom ≫ R'.obj Y ⊴ₗ (internalHomEval adjS n' ≫ t') ≫
    μₗ G (R'.obj Y) m' ≫ G.map (internalHomEval adjR' Y)
  have hleft : ((R'.obj Y ◁ φ ≫ internalHomComp adjR adjR' Y) ≫
      (internalHomMap adjR adjS t).app Y) ⊵ₗ n ≫ internalHomEval adjS (G.obj Y) = rhs := by
    rw [comp_internalHomMap_app_eval, hcomp, G.map_comp, G.map_comp, μₗ_associativity_assoc,
      ← μₗ_naturality_right_assoc]
    simp only [rhs, ← key, actionHomRight_comp, Category.assoc, tensor_actionHomRight,
      Iso.inv_hom_id_assoc]
  have hright : ((internalHomMap adjR' adjS' t').app Y ▷ S.obj n' ≫
      internalHomComp adjS adjS' (G.obj Y)) ⊵ₗ n ≫ internalHomEval adjS (G.obj Y) = rhs := by
    dsimp only [Functor.comp_obj]
    rw [comp_actionHomLeft, Category.assoc, internalHomComp_eval, whiskerRight_actionHomLeft,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc,
      internalHomMap_app_eval]
    simp only [rhs, actionHomRight_comp, Category.assoc]
  rw [← Category.assoc]
  exact internalHom_hom_ext adjS (hleft.trans hright.symm)

/-! ### Transformations of internal Homs are given by points -/

/-- The value at the identity endomorphism of `m` of a transformation `e : R ⟶ G ⋙ S`, as a
morphism `n ⟶ G.obj m`. -/
noncomputable def internalHomMapPoint (e : R ⟶ G ⋙ S) : n ⟶ G.obj m :=
  (λₗ n).inv ≫ (internalEndOne adjR ≫ e.app m) ⊵ₗ n ≫ internalHomEval adjS (G.obj m)

/-- The comparison defined by `t` has value `t` at the identity endomorphism. -/
@[simp]
theorem internalHomMapPoint_internalHomMap :
    internalHomMapPoint adjR adjS (internalHomMap adjR adjS t) = t := by
  rw [internalHomMapPoint, internalEndOne_comp_internalHomMap, comp_actionHomLeft, Category.assoc,
    internalHomEval_naturality, reassoc_of% internalEndOne_eval adjS, Iso.inv_hom_id_assoc]

/-- The Yoneda lemma for internal Homs: a transformation `e : R ⟶ G ⋙ S` compatible with the
tensor comparisons is the comparison defined by its value at the identity endomorphism. -/
theorem internalHomMap_internalHomMapPoint (e : R ⟶ G ⋙ S)
    (he : ∀ X : C, internalHomTensorStrength adjR X m ≫ e.app (X ⊙ₗ m) =
      X ◁ e.app m ≫ internalHomTensorStrength adjS X (G.obj m) ≫ S.map (μₗ G X m)) :
    internalHomMap adjR adjS (internalHomMapPoint adjR adjS e) = e := by
  ext Y
  -- The unit law of composition writes `e.app Y` through the value of `e` at the identity.
  have h : (ρ_ (R.obj Y)).hom ≫ e.app Y = R.obj Y ◁ (internalEndOne adjR ≫ e.app m) ≫
      internalHomTensorStrength adjS (R.obj Y) (G.obj m) ≫
        S.map (μₗ G (R.obj Y) m ≫ G.map (internalHomEval adjR Y)) := by
    rw [← internalHomComp_one_right adjR Y, internalHomComp_eq_strength_eval, Category.assoc,
      Category.assoc, e.naturality (internalHomEval adjR Y), reassoc_of% he (R.obj Y),
      MonoidalCategory.whiskerLeft_comp, S.map_comp, Category.assoc, Functor.comp_map]
  rw [← cancel_epi (ρ_ (R.obj Y)).hom, h]
  apply internalHom_hom_ext adjS
  dsimp only [Functor.comp_obj]
  rw [comp_actionHomLeft, Category.assoc, internalHomMap_app_eval, internalHomMapPoint,
    rightUnitor_actionHom]
  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality,
    whiskerLeft_actionHomLeft, actionHomRight_comp, actionHomRight_hom_inv_assoc,
    MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc,
    reassoc_of% internalHomTensorStrength_eval adjS]

/-! ### Transition morphisms between internal endomorphism monoids -/

/-- The transition morphism `S.obj n ⟶ R.obj m` between internal endomorphism objects: precompose
with `t`, and invert the comparison at `m`. -/
noncomputable def internalEndTransition [IsIso ((internalHomMap adjR adjS t).app m)] :
    S.obj n ⟶ R.obj m :=
  S.map t ≫ inv ((internalHomMap adjR adjS t).app m)

/-- The transition morphism followed by the comparison at `m` is composition with `t`. -/
@[reassoc (attr := simp)]
theorem internalEndTransition_comp_internalHomMap [IsIso ((internalHomMap adjR adjS t).app m)] :
    internalEndTransition adjR adjS t ≫ (internalHomMap adjR adjS t).app m = S.map t := by
  simp [internalEndTransition]

/-- The transition morphism is a morphism of monoids. -/
instance isMonHom_internalEndTransition [IsIso ((internalHomMap adjR adjS t).app m)] :
    letI := internalEndMonObj adjR
    letI := internalEndMonObj adjS
    IsMonHom (internalEndTransition adjR adjS t) := by
  let := internalEndMonObj adjR
  let := internalEndMonObj adjS
  have h := internalEndTransition_comp_internalHomMap adjR adjS t
  exact
    { one_hom := by
        rw [internalEndMonObj_one, internalEndMonObj_one,
          ← cancel_mono ((internalHomMap adjR adjS t).app m), Category.assoc, h,
          internalEndOne_comp_internalHomMap]
      mul_hom := by
        rw [internalEndMonObj_mul, internalEndMonObj_mul,
          ← cancel_mono ((internalHomMap adjR adjS t).app m), Category.assoc, h, Category.assoc,
          tensorHom_def, Category.assoc,
          internalHomComp_comp_internalHomMap adjR adjS t adjR adjS t _ h m,
          ← comp_whiskerRight_assoc, h, internalHomComp_naturality, tensorHom_id] }

/-- The comparison `internalHomMap` as a transformation of functors to right `S.obj n`-modules,
where `R.obj Y` is a module by restriction along the transition morphism. -/
noncomputable def internalHomRightModTransition [IsIso ((internalHomMap adjR adjS t).app m)] :
    letI := internalEndMonObj adjR
    letI := internalEndMonObj adjS
    internalHomRightModFunctor adjR ⋙ Mod.comap (internalEndTransition adjR adjS t).mop ⟶
      G ⋙ internalHomRightModFunctor adjS :=
  letI := internalEndMonObj adjR
  letI := internalEndMonObj adjS
  { app Y := Mod.Hom.mk' ((internalHomMap adjR adjS t).app Y).mop <| by
      apply Quiver.Hom.unmop_inj
      -- Write the restricted action on `R.obj Y` and the action on `S.obj (G.obj Y)` in `C`.
      change (R.obj Y ◁ internalEndTransition adjR adjS t ≫ internalHomComp adjR adjR Y) ≫
        (internalHomMap adjR adjS t).app Y =
          (internalHomMap adjR adjS t).app Y ▷ S.obj n ≫ internalHomComp adjS adjS (G.obj Y)
      rw [Category.assoc]
      exact internalHomComp_comp_internalHomMap adjR adjS t adjR adjS t _
        (internalEndTransition_comp_internalHomMap adjR adjS t) Y
    naturality Y Z f := Mod.hom_ext _ _ <|
      -- On underlying morphisms this is naturality of the comparison in `C`.
      congrArg Quiver.Hom.mop ((internalHomMap adjR adjS t).naturality f) }

/-- The underlying morphism of `internalHomRightModTransition` is the comparison. -/
@[simp]
theorem internalHomRightModTransition_app_hom [IsIso ((internalHomMap adjR adjS t).app m)] (Y : M) :
    letI := internalEndMonObj adjS
    ((internalHomRightModTransition adjR adjS t).app Y).hom =
      ((internalHomMap adjR adjS t).app Y).mop :=
  (rfl)

/-- If the comparison of internal Homs is invertible, so is the comparison of right modules. -/
instance isIso_internalHomRightModTransition [IsIso (internalHomMap adjR adjS t)] :
    IsIso (internalHomRightModTransition adjR adjS t) := by
  let _ := internalEndMonObj adjR
  let _ := internalEndMonObj adjS
  have (Y : M) : IsIso ((internalHomRightModTransition adjR adjS t).app Y) := by
    have : IsIso ((Mod.forget (mop (S.obj n))).map
        ((internalHomRightModTransition adjR adjS t).app Y)) := by
      have h : IsIso ((internalHomMap adjR adjS t).app Y).mop := inferInstance
      rwa [Mod.forget_map, internalHomRightModTransition_app_hom]
    exact isIso_of_reflects_iso _ (Mod.forget (mop (S.obj n)))
  exact NatIso.isIso_of_isIso_app _

/-! ### Functoriality -/

/-- The comparison defined by the identity functor and the identity morphism is the identity. -/
@[simp]
theorem internalHomMap_id : internalHomMap adjR adjR (G := 𝟭 M) (𝟙 m) = 𝟙 R := by
  ext Y
  apply internalHom_hom_ext adjR
  refine (internalHomMap_app_eval adjR adjR (G := 𝟭 M) (𝟙 m) Y).trans ?_
  simp

/-- The comparison defined by the identity functor and the identity morphism is invertible. -/
instance isIso_internalHomMap_id : IsIso (internalHomMap adjR adjR (G := 𝟭 M) (𝟙 m)) := by
  rw [internalHomMap_id]
  infer_instance

/-- The transition morphism of the identity functor and the identity morphism is the identity. -/
@[simp]
theorem internalEndTransition_id :
    internalEndTransition adjR adjR (G := 𝟭 M) (𝟙 m) = 𝟙 (R.obj m) := by
  rw [← cancel_mono ((internalHomMap adjR adjR (G := 𝟭 M) (𝟙 m)).app m),
    internalEndTransition_comp_internalHomMap, internalHomMap_id]
  simp

variable {P : Type u₄} [Category.{v₄} P] [MonoidalLeftAction C P] {p : P} {T : P ⥤ C}
  (adjT : actionRight C p ⊣ T) {H : N ⥤ P} [H.LaxLeftLinear C] (s : p ⟶ H.obj n)

open TwoSquare in
/-- The square defined by a composite is the composite of the squares. -/
theorem actionRightSquare_comp :
    actionRightSquare C (G := G ⋙ H) (s ≫ H.map t) =
      actionRightSquare C t ≫ₕ actionRightSquare C s := by
  ext X
  rw [hComp_app, actionRightSquare_app, actionRightSquare_app, actionRightSquare_app]
  -- Reduce the identity functor of `C` and the lax structure of `G ⋙ H`.
  change X ⊴ₗ (s ≫ H.map t) ≫ μₗ H X (G.obj m) ≫ H.map (μₗ G X m) =
    (X ⊴ₗ s ≫ μₗ H X n) ≫ H.map (X ⊴ₗ t ≫ μₗ G X m)
  simp

/-- The comparison defined by a composite is the composite of the comparisons. -/
theorem internalHomMap_comp (Y : M) :
    (internalHomMap adjR adjT (G := G ⋙ H) (s ≫ H.map t)).app Y =
      (internalHomMap adjR adjS t).app Y ≫ (internalHomMap adjS adjT s).app (G.obj Y) := by
  have h := congr($(mateEquiv_vcomp adjR adjS adjT (actionRightSquare C t)
    (actionRightSquare C s)).app Y)
  rw [TwoSquare.vComp_app] at h
  rw [internalHomMap_app, internalHomMap_app, internalHomMap_app, actionRightSquare_comp]
  -- The top functor of the composite square is `𝟭 C ⋙ 𝟭 C` in `h` and `𝟭 C` in the goal.
  exact h

/-- The transition morphism of a composite is the composite of the transition morphisms. -/
theorem internalEndTransition_comp [IsIso ((internalHomMap adjR adjS t).app m)]
    [IsIso ((internalHomMap adjS adjT s).app n)]
    [IsIso ((internalHomMap adjR adjT (G := G ⋙ H) (s ≫ H.map t)).app m)] :
    internalEndTransition adjR adjT (G := G ⋙ H) (s ≫ H.map t) =
      internalEndTransition adjS adjT s ≫ internalEndTransition adjR adjS t := by
  rw [← cancel_mono ((internalHomMap adjR adjT (G := G ⋙ H) (s ≫ H.map t)).app m),
    internalEndTransition_comp_internalHomMap, internalHomMap_comp adjR adjS t adjT s]
  rw [Category.assoc, internalEndTransition_comp_internalHomMap_assoc,
    (internalHomMap adjS adjT s).naturality t, internalEndTransition_comp_internalHomMap_assoc,
    Functor.comp_map, T.map_comp]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
