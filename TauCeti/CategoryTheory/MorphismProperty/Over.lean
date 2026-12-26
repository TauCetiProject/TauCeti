/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Comma.Over

/-!
# Presentations and iterated slices of a restricted over category

For a morphism property `P`, the category `P.Over ⊤ X` and the full subcategory of `Over X`
on `P.overObj` have the same objects and all morphisms over `X`. The equivalence
`overEquivFullSubcategory` keeps the underlying object and morphism of `Over X` unchanged,
allowing constructions stated for morphism-property over categories to be used with
object-property full subcategories.

When `P` is stable under composition and has right cancellation (`P.HasOfPostcompProperty P`),
a morphism `V ⟶ U` in `P.Over ⊤ X` automatically has its underlying morphism `V.left ⟶ U.left`
in `P`, and conversely any `W : P.Over ⊤ U.left` composes with `U.hom` to an object of
`P.Over ⊤ X` over `U`. Thus the slice category `CategoryTheory.Over U` is equivalent to
`P.Over ⊤ U.left` (`CategoryTheory.MorphismProperty.Over.iteratedSliceEquiv`), matching
`CategoryTheory.Over.iteratedSliceEquiv` on unrestricted slice categories.

On underlying objects, the base change functor `CategoryTheory.MorphismProperty.Over.pullback`
acts on morphisms by `CategoryTheory.Limits.pullback.map`
(`CategoryTheory.MorphismProperty.Over.pullback_map_left_eq_pullback_map`). The square of a
morphism and its base change is a pullback square
(`CategoryTheory.MorphismProperty.Over.isPullback_pullback_map_left`). Base change preserves the
limits of a nonempty shape, if the functor from `P.Over ⊤ Y` to `C` preserves them.

The equalizer in `C` of two morphisms of `P.Over ⊤ X` is also their equalizer in `P.Over ⊤ X`, when
its structure morphism has `P` (`CategoryTheory.MorphismProperty.Over.isLimitForkEqualizer`). So two
morphisms of `P.Over ⊤ X` have an equalizer if they have one in `C` whose structure morphism has `P`
(`CategoryTheory.MorphismProperty.Over.hasEqualizer`), and the two equalizers have the same
underlying object (`CategoryTheory.MorphismProperty.Over.equalizerLeftIso`).

Let `P` moreover be stable under base change, `f : X ⟶ Y`, and `U : P.Over ⊤ Y`. Under the
identifications of slices above, base change along the projection `U ×_Y X ⟶ U` is the functor on
slices induced by base change along `f`
(`CategoryTheory.MorphismProperty.Over.iteratedSlicePullbackIso`). So if base change along `f` is
an equivalence, then so is base change along `U ×_Y X ⟶ U`
(`CategoryTheory.MorphismProperty.Over.isEquivalence_pullback_fst`).
-/

public section

namespace CategoryTheory.MorphismProperty

section FullSubcategory

variable {C : Type*} [Category* C] (P : MorphismProperty C) (X : C)
  (Q : ObjectProperty (CategoryTheory.Over X)) (hQ : ∀ Y, Q Y ↔ P Y.hom)

/-- The morphism-property over category with unrestricted morphisms is equivalent to any full
subcategory of the ordinary over category characterized by the same structure morphisms.
Taking `Q = P.overObj` gives the canonical object-property presentation. -/
def overEquivFullSubcategory : P.Over ⊤ X ≌ Q.FullSubcategory where
  functor := Q.lift (Over.forget P ⊤ X) fun Y ↦ (hQ _).mpr Y.prop
  inverse := Comma.lift Q.ι (fun Y ↦ (hQ _).mp Y.property)
    (fun _ ↦ trivial) (fun _ ↦ trivial)
  unitIso := NatIso.ofComponents (fun Y ↦ Iso.refl Y) (by
    intros
    ext
    simp [Comma.lift, ObjectProperty.lift, Comma.forget])
  counitIso := NatIso.ofComponents (fun Y ↦ Iso.refl Y) (by
    intros
    ext
    simp [Comma.lift, ObjectProperty.lift, Comma.forget])
  functor_unitIso_comp Y := by
    ext
    simp [NatIso.ofComponents, Comma.lift, ObjectProperty.lift, Comma.forget]

/-- The comparison does not change the underlying object over the base. -/
@[simp]
theorem overEquivFullSubcategory_functor_obj_obj (Y : P.Over ⊤ X) :
    ((P.overEquivFullSubcategory X Q hQ).functor.obj Y).obj = (Over.forget P ⊤ X).obj Y :=
  (rfl)

/-- The inverse comparison does not change the underlying object over the base. -/
@[simp]
theorem overEquivFullSubcategory_inverse_obj_toComma (Y : Q.FullSubcategory) :
    ((P.overEquivFullSubcategory X Q hQ).inverse.obj Y).toComma = Y.obj :=
  (rfl)

/-- Forgetting the comparison recovers the usual forgetful functor to `Over X`. -/
@[simp]
theorem overEquivFullSubcategory_functor_comp_ι :
    (P.overEquivFullSubcategory X Q hQ).functor ⋙ Q.ι =
      Over.forget P ⊤ X :=
  (rfl)

/-- Forgetting the inverse comparison recovers the full-subcategory inclusion. -/
@[simp]
theorem overEquivFullSubcategory_inverse_comp_forget :
    (P.overEquivFullSubcategory X Q hQ).inverse ⋙ Over.forget P ⊤ X = Q.ι :=
  (rfl)

end FullSubcategory

namespace Over

section Backward

variable {C : Type*} [Category* C] {P : MorphismProperty C} [P.IsStableUnderComposition]
  {X : C} (U : P.Over ⊤ X)

/-- The inverse functor of `CategoryTheory.Over U ≌ P.Over ⊤ U.left`, sending `W : P.Over ⊤ U.left`
to `(Over.map ⊤ U.prop).obj W` equipped with the structure morphism `W.hom` over `U`. -/
-- The body is exposed so dependent `.left` and `.hom` types of mapped morphisms compute.
@[expose, simps! obj_left obj_hom_left map_left_left]
def iteratedSliceBackward : P.Over ⊤ U.left ⥤ CategoryTheory.Over U where
  obj W := CategoryTheory.Over.mk (Over.homMk W.hom rfl : (Over.map ⊤ U.prop).obj W ⟶ U)
  map g := CategoryTheory.Over.homMk ((Over.map ⊤ U.prop).map g)
    (Over.Hom.ext (Over.w g))

/-- Postcomposing `iteratedSliceBackward U` with `CategoryTheory.Over.forget U` recovers
`MorphismProperty.Over.map ⊤ U.prop : P.Over ⊤ U.left ⥤ P.Over ⊤ X`. -/
def iteratedSliceBackwardCompForgetIso :
    iteratedSliceBackward U ⋙ CategoryTheory.Over.forget U ≅ Over.map ⊤ U.prop :=
  NatIso.ofComponents
    (fun _ ↦ Over.isoMk (Iso.refl _) (Category.id_comp _))
    (fun _ ↦ Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))

@[simp]
lemma iteratedSliceBackwardCompForgetIso_hom_app_left (W : P.Over ⊤ U.left) :
    ((iteratedSliceBackwardCompForgetIso U).hom.app W).left = 𝟙 W.left := (rfl)

@[simp]
lemma iteratedSliceBackwardCompForgetIso_inv_app_left (W : P.Over ⊤ U.left) :
    ((iteratedSliceBackwardCompForgetIso U).inv.app W).left = 𝟙 W.left := (rfl)

end Backward

section Forward

variable {C : Type*} [Category* C] {P : MorphismProperty C} [P.HasOfPostcompProperty P]
  {X : C} (U : P.Over ⊤ X)

/-- The forward functor of `CategoryTheory.Over U ≌ P.Over ⊤ U.left`, sending an object `V` of
`CategoryTheory.Over U` to `V.left.left ⟶ U.left` in `P.Over ⊤ U.left`. -/
-- The body is exposed so dependent `.left` and `.hom` types of mapped morphisms compute.
@[expose, simps! obj_left obj_hom map_left]
def iteratedSliceForward : CategoryTheory.Over U ⥤ P.Over ⊤ U.left where
  obj V := Over.mk ⊤ V.hom.left
    (P.of_postcomp V.hom.left U.hom U.prop ((Over.w V.hom).symm ▸ V.left.prop))
  map f := Over.homMk f.left.left (congrArg (·.left) (CategoryTheory.Over.w f))

end Forward

section Equiv

variable {C : Type*} [Category* C] {P : MorphismProperty C}
  [P.IsStableUnderComposition] [P.HasOfPostcompProperty P]
  {X : C} (U : P.Over ⊤ X)

/-- When `P` is stable under composition and satisfies right cancellation, the slice category
`CategoryTheory.Over U` over `U : P.Over ⊤ X` is equivalent to `P.Over ⊤ U.left`. -/
-- The body is exposed so `functor` and `inverse` reduce to `iteratedSliceForward` and
-- `iteratedSliceBackward` in dependent `.left` and `.hom` types.
@[expose, simps! functor inverse unitIso_hom_app_left_left unitIso_inv_app_left_left
  counitIso_hom_app_left counitIso_inv_app_left]
def iteratedSliceEquiv : CategoryTheory.Over U ≌ P.Over ⊤ U.left where
  functor := iteratedSliceForward U
  inverse := iteratedSliceBackward U
  unitIso := NatIso.ofComponents
    (fun V ↦ CategoryTheory.Over.isoMk
      (Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Over.w V.hom)))
      (Over.Hom.ext (Category.id_comp _)))
    (fun _ ↦ CategoryTheory.Over.OverMorphism.ext
      (Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)))
  counitIso := NatIso.ofComponents
    (fun _ ↦ Over.isoMk (Iso.refl _) (Category.id_comp _))
    (fun _ ↦ Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp _ := Over.Hom.ext (Category.id_comp _)

/-- Postcomposing `iteratedSliceForward U` with `MorphismProperty.Over.map ⊤ U.prop` recovers
`CategoryTheory.Over.forget U : CategoryTheory.Over U ⥤ P.Over ⊤ X`. -/
def iteratedSliceForwardCompMapIso :
    iteratedSliceForward U ⋙ Over.map ⊤ U.prop ≅ CategoryTheory.Over.forget U :=
  NatIso.ofComponents
    (fun V ↦ Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Over.w V.hom).symm))
    (fun _ ↦ Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))

@[simp]
lemma iteratedSliceForwardCompMapIso_hom_app_left (V : CategoryTheory.Over U) :
    ((iteratedSliceForwardCompMapIso U).hom.app V).left = 𝟙 V.left.left := (rfl)

@[simp]
lemma iteratedSliceForwardCompMapIso_inv_app_left (V : CategoryTheory.Over U) :
    ((iteratedSliceForwardCompMapIso U).inv.app V).left = 𝟙 V.left.left := (rfl)

end Equiv

section Pullback

open Limits

variable {C : Type*} [Category* C] (P Q : MorphismProperty C) {X Y : C} (f : X ⟶ Y)
  [P.HasPullbacksAlong f] [P.IsStableUnderBaseChangeAlong f] [Q.IsMultiplicative]
  [Q.IsStableUnderBaseChange]

/-- On underlying objects, `(Over.pullback P Q f).map g` is `pullback.map` along `g.left` and
`𝟙 X`. -/
lemma pullback_map_left_eq_pullback_map {V W : P.Over Q Y} (g : V ⟶ W) :
    ((Over.pullback P Q f).map g).left =
      pullback.map V.hom f W.hom f g.left (𝟙 X) (𝟙 Y) (by simp) (by simp) := by
  rw [pullback_map_left]
  -- `simp` does not rewrite the left projections with `pullback.lift_fst` and `pullback.lift_snd`
  -- here, so they are applied by `exact`.
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (by simp)
  · exact (pullback.lift_snd _ _ _).trans (by simp)

/-- The square formed by a morphism `g` of `P.Over Q Y`, its base change along `f : X ⟶ Y`, and the
projections from the base changes is a pullback square. -/
theorem isPullback_pullback_map_left {V W : P.Over Q Y} (g : V ⟶ W) :
    IsPullback ((Over.pullback P Q f).map g).left (pullback.fst V.hom f) (pullback.fst W.hom f)
      g.left := by
  rw [pullback_map_left_eq_pullback_map]
  exact .pullback_map_fst (by simp) .of_id_snd

/-- Let `c` be a cone in `P.Over ⊤ Y` over a diagram `K` of nonempty shape, which is a limit cone in
`C`. A cone `s` over the base changes of `K` along `f : X ⟶ Y` gives a morphism over `Y` from the
point of `s` to the point of `c`, through the first projections of the base changes. -/
private theorem exists_lift_of_cone_pullback {J : Type*} [Category* J] [Nonempty J]
    {K : J ⥤ P.Over ⊤ Y} {c : Cone K}
    (hc : IsLimit ((Over.forget P ⊤ Y ⋙ CategoryTheory.Over.forget Y).mapCone c))
    (s : Cone (K ⋙ Over.pullback P ⊤ f)) :
    ∃ l : s.pt.left ⟶ c.pt.left, l ≫ c.pt.hom = s.pt.hom ≫ f ∧
      ∀ j, l ≫ (c.π.app j).left = (s.π.app j).left ≫ pullback.fst (K.obj j).hom f := by
  -- `p j` is the leg of `s` at `j`, as a morphism to the pullback in `C`.
  let p (j : J) : s.pt.left ⟶ Limits.pullback (K.obj j).hom f := (s.π.app j).left
  have hw {i j : J} (g : i ⟶ j) : p j ≫ pullback.fst (K.obj j).hom f =
      (p i ≫ pullback.fst (K.obj i).hom f) ≫ (K.map g).left :=
    calc p j ≫ pullback.fst (K.obj j).hom f
      _ = (p i ≫ ((Over.pullback P ⊤ f).map (K.map g)).left) ≫ pullback.fst (K.obj j).hom f :=
          congr($(s.w g).left ≫ pullback.fst (K.obj j).hom f).symm
      _ = p i ≫ pullback.fst (K.obj i).hom f ≫ (K.map g).left :=
          (Category.assoc _ _ _).trans (p i ≫= (isPullback_pullback_map_left P ⊤ f (K.map g)).w)
      _ = _ := (Category.assoc _ _ _).symm
  let t : Cone (K ⋙ Over.forget P ⊤ Y ⋙ CategoryTheory.Over.forget Y) :=
    { pt := s.pt.left
      π := { app := fun j ↦ p j ≫ pullback.fst (K.obj j).hom f
             naturality := fun _ _ g ↦ (Category.id_comp _).trans (hw g) } }
  let l : s.pt.left ⟶ c.pt.left := hc.lift t
  have hl (j : J) : l ≫ (c.π.app j).left = p j ≫ pullback.fst (K.obj j).hom f := hc.fac t j
  -- `l` is a morphism over `Y`, because the shape has an object `j`.
  obtain ⟨j⟩ := ‹Nonempty J›
  refine ⟨l, ?_, hl⟩
  calc l ≫ c.pt.hom = l ≫ (c.π.app j).left ≫ (K.obj j).hom := l ≫= (Over.w (c.π.app j)).symm
    _ = p j ≫ pullback.fst (K.obj j).hom f ≫ (K.obj j).hom := by
        rw [← Category.assoc, hl, Category.assoc]
    _ = p j ≫ pullback.snd (K.obj j).hom f ≫ f := p j ≫= pullback.condition
    _ = s.pt.hom ≫ f := (Category.assoc _ _ _).symm.trans (Over.w (s.π.app j) =≫ f)

/-- Let pullbacks of morphisms of `P` along `f : X ⟶ Y` exist and be in `P`. If the functor from
`P.Over ⊤ Y` to `C` preserves the limits of a nonempty shape, for example pullbacks, then base
change along `f` preserves them. -/
instance preservesLimitsOfShape_pullback {J : Type*} [Category* J] [Nonempty J]
    [PreservesLimitsOfShape J (Over.forget P ⊤ Y ⋙ CategoryTheory.Over.forget Y)] :
    PreservesLimitsOfShape J (Over.pullback P ⊤ f) where
  preservesLimit {K} := ⟨fun {c} hc ↦ ⟨by
    have hG := isLimitOfPreserves (Over.forget P ⊤ Y ⋙ CategoryTheory.Over.forget Y) hc
    choose l hY hl using exists_lift_of_cone_pullback P f hG
    -- `β j` is the base change of the leg of `c` at `j`, as a morphism between pullbacks in `C`.
    let β (j : J) : Limits.pullback c.pt.hom f ⟶ Limits.pullback (K.obj j).hom f :=
      ((Over.pullback P ⊤ f).map (c.π.app j)).left
    have hβ (j : J) : β j ≫ pullback.fst (K.obj j).hom f =
        pullback.fst c.pt.hom f ≫ (c.π.app j).left :=
      (isPullback_pullback_map_left P ⊤ f (c.π.app j)).w
    have hβ' (j : J) : β j ≫ pullback.snd (K.obj j).hom f = pullback.snd c.pt.hom f :=
      Over.w ((Over.pullback P ⊤ f).map (c.π.app j))
    exact
      { lift := fun s ↦ Over.homMk (pullback.lift (l s) s.pt.hom (hY s)) (pullback.lift_snd _ _ _)
        fac := fun s j ↦ Over.Hom.ext <| show pullback.lift (l s) s.pt.hom (hY s) ≫ β j = _ from
          pullback.hom_ext
            (by
              rw [Category.assoc, hβ, pullback.lift_fst_assoc]
              exact hl s j)
            (by
              rw [Category.assoc, hβ', pullback.lift_snd]
              exact (Over.w (s.π.app j)).symm)
        uniq := fun s m hm ↦ by
          let m' : s.pt.left ⟶ Limits.pullback c.pt.hom f := m.left
          have hm' (j : J) : m' ≫ β j = (s.π.app j).left := congr($(hm j).left)
          have h : m' ≫ pullback.fst c.pt.hom f = l s := hG.hom_ext fun j ↦
            show (m' ≫ pullback.fst c.pt.hom f) ≫ (c.π.app j).left = l s ≫ (c.π.app j).left by
              rw [Category.assoc, ← hβ, ← Category.assoc, hm']
              exact (hl s j).symm
          exact Over.Hom.ext (pullback.hom_ext (h.trans (pullback.lift_fst _ _ _).symm)
            ((Over.w m).trans (pullback.lift_snd _ _ _).symm)) }⟩⟩

end Pullback

section Equalizer

open Limits

variable {C : Type*} [Category* C] {P : MorphismProperty C} {S : C} {A B : P.Over ⊤ S}
  (u v : A ⟶ B) [HasEqualizer u.left v.left] (h : P (equalizer.ι u.left v.left ≫ A.hom))

/-- **The ambient equalizer is the equalizer of objects over `S` with a property.** Let
`u v : A ⟶ B` be morphisms over `S` between objects whose structure morphisms have `P`. If `u` and
`v` have an equalizer in the ambient category and its structure morphism to `S` has `P`, then that
equalizer, with its inclusion into `A`, is an equalizer of `u` and `v` in `P.Over ⊤ S`. -/
noncomputable def isLimitForkEqualizer :
    IsLimit (Fork.ofι (f := u) (g := v)
      (Over.homMk (equalizer.ι u.left v.left) rfl :
        Over.mk ⊤ (equalizer.ι u.left v.left ≫ A.hom) h ⟶ A)
      (Over.Hom.ext (equalizer.condition _ _))) :=
  Fork.IsLimit.mk' _ fun s ↦ ⟨Over.homMk (equalizer.lift s.ι.left
      (congrArg (·.left) s.condition)) ((equalizer.lift_ι_assoc _ _ _).trans (Over.w s.ι)),
    Over.Hom.ext (equalizer.lift_ι _ _), fun {_} hm ↦ Over.Hom.ext (equalizer.hom_ext
      ((congrArg (·.left) hm).trans
        (equalizer.lift_ι s.ι.left (congrArg (·.left) s.condition)).symm))⟩

include h in
/-- Two morphisms `u v : A ⟶ B` of `P.Over ⊤ S` have an equalizer if they have one in the ambient
category whose structure morphism to `S` has `P`. -/
theorem hasEqualizer : HasEqualizer u v :=
  ⟨⟨⟨_, isLimitForkEqualizer u v h⟩⟩⟩

variable [HasEqualizer u v]

/-- The object underlying the equalizer of `u v : A ⟶ B` in `P.Over ⊤ S` is the equalizer in the
ambient category, if the structure morphism of the latter has `P`. -/
noncomputable def equalizerLeftIso : (equalizer u v).left ≅ equalizer u.left v.left :=
  (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S).mapIso
    ((limit.isLimit _).conePointUniqueUpToIso (isLimitForkEqualizer u v h))

/-- `equalizerLeftIso` is compatible with the inclusions of the equalizers. -/
@[reassoc (attr := simp)]
theorem equalizerLeftIso_hom_comp_ι :
    (equalizerLeftIso u v h).hom ≫ equalizer.ι u.left v.left = (equalizer.ι u v).left :=
  congrArg (·.left) ((limit.isLimit _).conePointUniqueUpToIso_hom_comp
    (isLimitForkEqualizer u v h) WalkingParallelPair.zero)

/-- `equalizerLeftIso` is compatible with the inclusions of the equalizers. -/
@[reassoc (attr := simp)]
theorem equalizerLeftIso_inv_comp_ι :
    (equalizerLeftIso u v h).inv ≫ (equalizer.ι u v).left = equalizer.ι u.left v.left := by
  rw [Iso.inv_comp_eq, equalizerLeftIso_hom_comp_ι]

end Equalizer

section IteratedSlicePullback

open Limits

variable {C : Type*} [Category* C] {P : MorphismProperty C} [P.IsStableUnderComposition]
  [P.HasOfPostcompProperty P] [P.IsStableUnderBaseChange] {X Y : C} (f : X ⟶ Y)
  [HasPullbacksAlong f] (U : P.Over ⊤ Y)

/-- Base change along the projection `U ×_Y X ⟶ U` is the functor `Over U ⥤ Over (U ×_Y X)` induced
by base change along `f : X ⟶ Y`. On `W : P.Over ⊤ U.left` it is the isomorphism
`W ×_Y X ≅ W ×_U (U ×_Y X)`. -/
noncomputable def iteratedSlicePullbackIso :
    (iteratedSliceEquiv U).inverse ⋙ CategoryTheory.Over.post (Over.pullback P ⊤ f) ⋙
        (iteratedSliceEquiv ((Over.pullback P ⊤ f).obj U)).functor ≅
      Over.pullback P ⊤ (X := Limits.pullback U.hom f) (pullback.fst U.hom f) :=
  -- both proofs hold because `Over.pullback_map_left` is a definitional equality
  NatIso.ofComponents (fun W ↦ Over.isoMk (pullbackRightPullbackFstIso U.hom f W.hom).symm
      (pullback.hom_ext
        ((Category.assoc _ _ _).trans <|
          (pullbackRightPullbackFstIso_inv_snd_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
        ((Category.assoc _ _ _).trans <|
          (pullbackRightPullbackFstIso_inv_snd_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)))
    (fun h ↦ Over.Hom.ext
      (CategoryTheory.Over.pullbackRightPullbackFstIso_inv_comp_pullback_map f U.hom
        ((Over.forget P ⊤ U.left).map h)).symm)

@[simp]
lemma iteratedSlicePullbackIso_hom_app_left (W : P.Over ⊤ U.left) :
    ((iteratedSlicePullbackIso f U).hom.app W).left =
      (pullbackRightPullbackFstIso U.hom f W.hom).inv := (rfl)

@[simp]
lemma iteratedSlicePullbackIso_inv_app_left (W : P.Over ⊤ U.left) :
    ((iteratedSlicePullbackIso f U).inv.app W).left =
      (pullbackRightPullbackFstIso U.hom f W.hom).hom := (rfl)

/-- If base change along `f : X ⟶ Y` is an equivalence `P.Over ⊤ Y ⥤ P.Over ⊤ X`, then for
`U : P.Over ⊤ Y`, base change along the projection `U ×_Y X ⟶ U` is an equivalence. -/
instance isEquivalence_pullback_fst [(Over.pullback P ⊤ f).IsEquivalence] :
    (Over.pullback P ⊤ (pullback.fst U.hom f)).IsEquivalence :=
  (Functor.isEquivalence_iff_of_iso (iteratedSlicePullbackIso f U)).1
    ((iteratedSliceEquiv U).symm.trans
      ((CategoryTheory.Over.post (X := U) (Over.pullback P ⊤ f)).asEquivalence.trans
        (iteratedSliceEquiv ((Over.pullback P ⊤ f).obj U)))).isEquivalence_functor

end IteratedSlicePullback

end Over

end CategoryTheory.MorphismProperty
