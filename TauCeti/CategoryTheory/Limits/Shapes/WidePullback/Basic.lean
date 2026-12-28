/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Option

/-!
# Coordinatewise maps, reindexing, and morphism properties for wide pullbacks

Given morphisms `f : ∀ j : J, Y j ⟶ X` and `g : ∀ j : J, Z j ⟶ X`, a compatible family of
morphisms `u : ∀ j : J, Y j ⟶ Z j` induces `widePullbackMap f g u hu` between their wide
pullbacks over `X`. For a single family `f : ∀ j : J, Y j ⟶ X`, any map `g : J' → J` induces
contravariant reindexing `widePullbackMapOfFun f g`, which becomes an isomorphism
`widePullbackIsoOfEquiv f e` for an equivalence `e : J' ≃ J`. Splitting off one factor gives
`widePullbackOptionIso`, and every multiplicative morphism property stable under base change
passes from the factors of `f` outside the range of an injection `e : J' ↪ J` to
`widePullbackMapOfFun f e` (`widePullbackMapOfFun_mem_of_injective`).

As an object over `X`, the wide pullback represents the presheaf of families of morphisms to the
`f j` over `X` (`widePullbackRepresentableBy`). The projections, as morphisms over `X`, are
`widePullbackOverπ f j`, and `widePullbackOverLift x` is the morphism with components `x j`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w w' w''

namespace TauCeti.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

section Map

variable {X : C} {J : Type w} {Y Z : J → C}
  (f : ∀ j : J, Y j ⟶ X) (g : ∀ j : J, Z j ⟶ X)
  [HasWidePullback X Y f] [HasWidePullback X Z g]

/-- The morphism between wide pullbacks over `X` induced by a compatible family
`u j : Y j ⟶ Z j`. -/
noncomputable def widePullbackMap (u : ∀ j : J, Y j ⟶ Z j) (hu : ∀ j : J, u j ≫ g j = f j) :
    widePullback X Y f ⟶ widePullback X Z g :=
  WidePullback.lift (WidePullback.base f) (fun j ↦ WidePullback.π f j ≫ u j)
    (fun j ↦ by rw [Category.assoc, hu, WidePullback.π_arrow])

@[reassoc (attr := simp)]
theorem widePullbackMap_base (u : ∀ j : J, Y j ⟶ Z j) (hu : ∀ j : J, u j ≫ g j = f j) :
    widePullbackMap f g u hu ≫ WidePullback.base g = WidePullback.base f :=
  WidePullback.lift_base _ _ _ _

@[reassoc (attr := simp)]
theorem widePullbackMap_π (u : ∀ j : J, Y j ⟶ Z j) (hu : ∀ j : J, u j ≫ g j = f j) (j : J) :
    widePullbackMap f g u hu ≫ WidePullback.π g j = WidePullback.π f j ≫ u j :=
  WidePullback.lift_π _ _ _ _ j

end Map

/-- A family of pullback squares induces a pullback square on the wide pullbacks over
the two base objects. -/
theorem isPullback_widePullback_lift {J : Type w} {X X' : C} {Y Z : J → C}
    (f : ∀ j, Y j ⟶ X) (g : ∀ j, Z j ⟶ X')
    [HasWidePullback X Y f] [HasWidePullback X' Z g]
    (b : X ⟶ X') (u : ∀ j, Y j ⟶ Z j) (h : ∀ j, IsPullback (u j) (f j) (g j) b) :
    IsPullback (WidePullback.lift (WidePullback.base f ≫ b) (fun j ↦ WidePullback.π f j ≫ u j)
      (fun j ↦ by rw [Category.assoc, (h j).w, ← Category.assoc, WidePullback.π_arrow]))
      (WidePullback.base f) (WidePullback.base g) b := by
  refine IsPullback.mk' (WidePullback.lift_base ..) ?_ ?_
  · intro T a c hab hbase
    refine WidePullback.hom_ext _ a c (fun j ↦ (h j).hom_ext ?_ ?_) hbase
    · simpa [Category.assoc] using congrArg (· ≫ WidePullback.π _ j) hab
    · simpa [Category.assoc] using hbase
  · intro T a c hab
    have w (j : J) : (a ≫ WidePullback.π _ j) ≫ g j = c ≫ b := by
      simpa [Category.assoc] using hab
    refine ⟨WidePullback.lift c (fun j ↦ (h j).lift _ _ (w j)) (fun j ↦ (h j).lift_snd ..),
      WidePullback.hom_ext _ _ _ (fun j ↦ ?_) ?_, WidePullback.lift_base ..⟩
    · simp [Category.assoc]
    · simpa [Category.assoc] using hab.symm

section Reindex

variable {X : C} {J : Type w} {J' : Type w'} {J'' : Type w''} {Y : J → C}
  (f : ∀ j : J, Y j ⟶ X)

/-- Contravariant reindexing morphism on wide pullbacks induced by `g : J' → J`. -/
noncomputable def widePullbackMapOfFun (g : J' → J)
    [HasWidePullback X Y f] [HasWidePullback X (fun j' ↦ Y (g j')) (fun j' ↦ f (g j'))] :
    widePullback X Y f ⟶ widePullback X (fun j' ↦ Y (g j')) (fun j' ↦ f (g j')) :=
  WidePullback.lift (WidePullback.base f) (fun j' ↦ WidePullback.π f (g j'))
    (fun j' ↦ WidePullback.π_arrow f (g j'))

@[reassoc (attr := simp)]
theorem widePullbackMapOfFun_base (g : J' → J)
    [HasWidePullback X Y f] [HasWidePullback X (fun j' ↦ Y (g j')) (fun j' ↦ f (g j'))] :
    widePullbackMapOfFun f g ≫ WidePullback.base (fun j' ↦ f (g j')) = WidePullback.base f :=
  WidePullback.lift_base _ _ _ _

@[reassoc (attr := simp)]
theorem widePullbackMapOfFun_π (g : J' → J)
    [HasWidePullback X Y f] [HasWidePullback X (fun j' ↦ Y (g j')) (fun j' ↦ f (g j'))]
    (j' : J') :
    widePullbackMapOfFun f g ≫ WidePullback.π (fun j' ↦ f (g j')) j' = WidePullback.π f (g j') :=
  WidePullback.lift_π _ _ _ _ j'

/-- The reindexing along `id` is the identity. The instance for the reindexed diagram is the
one for `f`, passed explicitly because instance search does not unfold `id`. -/
@[simp]
theorem widePullbackMapOfFun_id [HasWidePullback X Y f] :
    @widePullbackMapOfFun _ _ X J J Y f id _ ‹HasWidePullback X Y f› =
      𝟙 (widePullback X Y f) := by
  have : HasWidePullback X (fun j ↦ Y (id j)) (fun j ↦ f (id j)) := ‹HasWidePullback X Y f›
  ext1
  · rename_i j; exact (widePullbackMapOfFun_π f id j).trans (Category.id_comp _).symm
  · exact (widePullbackMapOfFun_base f id).trans (Category.id_comp _).symm

/-- Reindexing is contravariantly functorial. The instance for the diagram reindexed along
`g ∘ h` is the one along `fun j'' ↦ g (h j'')`, passed explicitly because instance search does
not unfold `Function.comp`. -/
@[reassoc (attr := simp)]
theorem widePullbackMapOfFun_comp (g : J' → J) (h : J'' → J')
    [HasWidePullback X Y f]
    [HasWidePullback X (fun j' ↦ Y (g j')) (fun j' ↦ f (g j'))]
    [HasWidePullback X (fun j'' ↦ Y (g (h j''))) (fun j'' ↦ f (g (h j'')))] :
    widePullbackMapOfFun f g ≫ widePullbackMapOfFun (fun j' ↦ f (g j')) h =
      @widePullbackMapOfFun _ _ X J J'' Y f (g ∘ h) _
        ‹HasWidePullback X (fun j'' ↦ Y (g (h j''))) (fun j'' ↦ f (g (h j'')))› := by
  have : HasWidePullback X (fun j'' ↦ Y ((g ∘ h) j'')) (fun j'' ↦ f ((g ∘ h) j'')) :=
    ‹HasWidePullback X (fun j'' ↦ Y (g (h j''))) (fun j'' ↦ f (g (h j'')))›
  ext1
  · rename_i j''
    rw [Category.assoc, widePullbackMapOfFun_π, widePullbackMapOfFun_π]
    exact (widePullbackMapOfFun_π f (g ∘ h) j'').symm
  · rw [Category.assoc, widePullbackMapOfFun_base, widePullbackMapOfFun_base]
    exact (widePullbackMapOfFun_base f (g ∘ h)).symm

/-- The limit cone of the wide pullback of `f`, reindexed along `e : J' ≃ J`, is a limit cone
for the reindexed family. -/
private noncomputable def isLimitReindexCone (e : J' ≃ J) [HasWidePullback X Y f] :
    IsLimit (WidePullbackCone.reindex (limit.cone (WidePullbackShape.wideCospan X Y f)) e) :=
  (WidePullbackCone.reindexIsLimitEquiv
    (limit.cone (WidePullbackShape.wideCospan X Y f)) e).symm (limit.isLimit _)

/-- Reindexing the factors of a wide pullback along an equivalence `e : J' ≃ J`. -/
noncomputable def widePullbackIsoOfEquiv (e : J' ≃ J)
    [HasWidePullback X Y f] [HasWidePullback X (fun j' ↦ Y (e j')) (fun j' ↦ f (e j'))] :
    widePullback X Y f ≅ widePullback X (fun j' ↦ Y (e j')) (fun j' ↦ f (e j')) :=
  IsLimit.conePointUniqueUpToIso (isLimitReindexCone f e) (limit.isLimit _)

@[simp]
theorem widePullbackIsoOfEquiv_hom (e : J' ≃ J)
    [HasWidePullback X Y f] [HasWidePullback X (fun j' ↦ Y (e j')) (fun j' ↦ f (e j'))] :
    (widePullbackIsoOfEquiv f e).hom = widePullbackMapOfFun f e := by
  ext1
  · rename_i j'
    rw [widePullbackMapOfFun_π]
    exact IsLimit.conePointUniqueUpToIso_hom_comp (isLimitReindexCone f e) _ (some j')
  · rw [widePullbackMapOfFun_base]
    exact IsLimit.conePointUniqueUpToIso_hom_comp (isLimitReindexCone f e) _ none

@[reassoc (attr := simp)]
theorem widePullbackIsoOfEquiv_inv_base (e : J' ≃ J)
    [HasWidePullback X Y f] [HasWidePullback X (fun j' ↦ Y (e j')) (fun j' ↦ f (e j'))] :
    (widePullbackIsoOfEquiv f e).inv ≫ WidePullback.base f =
      WidePullback.base (fun j' ↦ f (e j')) :=
  IsLimit.conePointUniqueUpToIso_inv_comp (isLimitReindexCone f e) _ none

@[reassoc (attr := simp)]
theorem widePullbackIsoOfEquiv_inv_π (e : J' ≃ J)
    [HasWidePullback X Y f] [HasWidePullback X (fun j' ↦ Y (e j')) (fun j' ↦ f (e j'))]
    (j' : J') :
    (widePullbackIsoOfEquiv f e).inv ≫ WidePullback.π f (e j') =
      WidePullback.π (fun k ↦ f (e k)) j' :=
  IsLimit.conePointUniqueUpToIso_inv_comp (isLimitReindexCone f e) _ (some j')

end Reindex

section Representable

variable {X : C} {J J' : Type w} {Y : J → C}
  (f : ∀ j : J, Y j ⟶ X) [HasWidePullback X Y f]

/-- The `j`-th projection of the wide pullback of the `f j`, as a morphism over `X`. -/
noncomputable abbrev widePullbackOverπ (j : J) : Over.mk (WidePullback.base f) ⟶ Over.mk (f j) :=
  Over.homMk (WidePullback.π f j) (WidePullback.π_arrow f j)

variable {f} {T : Over X}

/-- A morphism over `X` into the wide pullback of the `f j` is determined by its composites with the
projections. -/
@[ext]
lemma widePullbackOver_hom_ext {a b : T ⟶ Over.mk (WidePullback.base f)}
    (h : ∀ j, a ≫ widePullbackOverπ f j = b ≫ widePullbackOverπ f j) : a = b := by
  ext1
  apply WidePullback.hom_ext
  · exact fun j ↦ by simpa using congrArg CommaMorphism.left (h j)
  · exact (Over.w a).trans (Over.w b).symm

/-- The morphism over `X` into the wide pullback of the `f j` given by a family of morphisms
`x j : T ⟶ f j` over `X`. -/
noncomputable def widePullbackOverLift (x : ∀ j, T ⟶ Over.mk (f j)) :
    T ⟶ Over.mk (WidePullback.base f) :=
  Over.homMk (WidePullback.lift T.hom (fun j ↦ (x j).left) fun j ↦ Over.w (x j))
    (WidePullback.lift_base _ _ _ _)

/-- The morphism underlying `widePullbackOverLift x` is `WidePullback.lift`. -/
@[simp]
lemma widePullbackOverLift_left (x : ∀ j, T ⟶ Over.mk (f j)) :
    (widePullbackOverLift x).left =
      WidePullback.lift (arrows := f) T.hom (fun j ↦ (x j).left) fun j ↦ Over.w (x j) := (rfl)

/-- The components of `widePullbackOverLift x` are the `x j`. -/
@[reassoc (attr := simp)]
lemma widePullbackOverLift_comp_widePullbackOverπ (x : ∀ j, T ⟶ Over.mk (f j)) (j : J) :
    widePullbackOverLift x ≫ widePullbackOverπ f j = x j := by
  ext1
  simp

/-- Every morphism over `X` into the wide pullback is the one given by its components. -/
@[simp]
lemma widePullbackOverLift_eta (a : T ⟶ Over.mk (WidePullback.base f)) :
    widePullbackOverLift (fun j ↦ a ≫ widePullbackOverπ f j) = a :=
  widePullbackOver_hom_ext fun j ↦ widePullbackOverLift_comp_widePullbackOverπ _ j

variable (f)

/-- The wide pullback of `f`, as an object over `X`, represents the presheaf of families of
morphisms to the `f j` over `X`. -/
noncomputable def widePullbackRepresentableBy :
    (FunctorToTypes.pi fun j ↦ yoneda.obj (Over.mk (f j))).RepresentableBy
      (Over.mk (WidePullback.base f)) where
  homEquiv {T} := {
    toFun a j := a ≫ widePullbackOverπ f j
    invFun x := widePullbackOverLift x
    left_inv a := widePullbackOverLift_eta a
    right_inv x := funext (widePullbackOverLift_comp_widePullbackOverπ x) }
  homEquiv_comp a b := by
    have h (j : J) : (a ≫ b) ≫ widePullbackOverπ f j = a ≫ b ≫ widePullbackOverπ f j :=
      Category.assoc _ _ _
    -- By `FunctorToTypes.pi_map` the right-hand side is this family. `rw` cannot use that lemma
    -- here, because the family is not syntactically an element of the value of the presheaf.
    exact funext h

@[simp] lemma widePullbackRepresentableBy_homEquiv_apply
    (a : T ⟶ Over.mk (WidePullback.base f)) (j : J) :
    (widePullbackRepresentableBy f).homEquiv a j = a ≫ widePullbackOverπ f j := (rfl)

@[simp] lemma widePullbackRepresentableBy_homEquiv_symm_apply (x : ∀ j, T ⟶ Over.mk (f j)) :
    (widePullbackRepresentableBy f).homEquiv.symm x = widePullbackOverLift x := (rfl)

/-- Under `widePullbackRepresentableBy`, reindexing families of morphisms along `g : J' → J` is
composition with `widePullbackMapOfFun f g`. -/
lemma piReindex_app_widePullbackRepresentableBy_homEquiv (g : J' → J)
    [HasWidePullback X (fun j' ↦ Y (g j')) (fun j' ↦ f (g j'))]
    (a : T ⟶ Over.mk (WidePullback.base f)) :
    (FunctorToTypes.piReindex (fun j ↦ yoneda.obj (Over.mk (f j))) g).app (.op T)
        ((widePullbackRepresentableBy f).homEquiv a) =
      (widePullbackRepresentableBy fun j' ↦ f (g j')).homEquiv
        (a ≫ Over.homMk (widePullbackMapOfFun f g) (widePullbackMapOfFun_base f g)) := by
  rw [FunctorToTypes.piReindex_app]
  refine funext fun j' ↦ ?_
  rw [widePullbackRepresentableBy_homEquiv_apply]
  -- By definition the reindexed family has the value at `g j'` as its entry at `j'`.
  refine (widePullbackRepresentableBy_homEquiv_apply f a (g j')).trans (Over.OverMorphism.ext ?_)
  simp

end Representable

section OptionIso

variable {X : C} {I : Type w} {Y : Option I → C} (f : ∀ o : Option I, Y o ⟶ X)
  [HasWidePullback X Y f]
  [HasWidePullback X (fun i ↦ Y (some i)) (fun i ↦ f (some i))]
  [HasPullback (WidePullback.base (fun i : I ↦ f (some i))) (f none)]

/-- Splitting off the `none` factor from a wide pullback indexed by `Option I`. -/
noncomputable def widePullbackOptionIso :
    widePullback X Y f ≅ pullback (WidePullback.base (fun i : I ↦ f (some i))) (f none) where
  hom := pullback.lift (widePullbackMapOfFun f Option.some) (WidePullback.π f none) (by simp)
  inv := WidePullback.lift (pullback.fst _ _ ≫ WidePullback.base _)
    (Option.rec (pullback.snd _ _) (fun i ↦ pullback.fst _ _ ≫ WidePullback.π _ i))
    (fun o ↦ by cases o with
      | none => exact pullback.condition.symm
      | some i => simp [WidePullback.π_arrow])
  hom_inv_id := by ext1 <;> [ (rename_i o; cases o <;> simp); simp ]
  inv_hom_id := by ext1 <;> [ ext1 <;> simp; simp ]

@[reassoc (attr := simp)]
theorem widePullbackOptionIso_hom_fst :
    (widePullbackOptionIso f).hom ≫ pullback.fst _ (f none) = widePullbackMapOfFun f Option.some :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem widePullbackOptionIso_hom_snd :
    (widePullbackOptionIso f).hom ≫ pullback.snd _ (f none) = WidePullback.π f none :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem widePullbackOptionIso_inv_base :
    (widePullbackOptionIso f).inv ≫ WidePullback.base f =
      pullback.fst _ (f none) ≫ WidePullback.base (fun i : I ↦ f (some i)) :=
  WidePullback.lift_base _ _ _ _

@[reassoc (attr := simp)]
theorem widePullbackOptionIso_inv_π_none :
    (widePullbackOptionIso f).inv ≫ WidePullback.π f none = pullback.snd _ (f none) :=
  WidePullback.lift_π _ _ _ _ none

@[reassoc (attr := simp)]
theorem widePullbackOptionIso_inv_π_some (i : I) :
    (widePullbackOptionIso f).inv ≫ WidePullback.π f (some i) =
      pullback.fst _ (f none) ≫ WidePullback.π (fun j : I ↦ f (some j)) i :=
  WidePullback.lift_π _ _ _ _ (some i)

end OptionIso

section MorphismProperties

private theorem widePullbackMapOfFun_subtype_ne [HasFiniteWidePullbacks C]
    (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {X : C} {J : Type} [Finite J] {Y : J → C} (f : ∀ j : J, Y j ⟶ X) (j₀ : J)
    (hf : P (f j₀)) :
    P (widePullbackMapOfFun f (Subtype.val : {j : J // j ≠ j₀} → J)) := by
  classical
  let eqv : Option {j : J // j ≠ j₀} ≃ J := Equiv.optionSubtypeNe j₀
  have hsome : (eqv : Option {j : J // j ≠ j₀} → J) ∘ Option.some = Subtype.val :=
    funext fun j ↦ Equiv.optionSubtypeNe_some j₀ j
  have hfac : widePullbackMapOfFun f ((eqv : Option {j : J // j ≠ j₀} → J) ∘ Option.some) =
      (widePullbackIsoOfEquiv f eqv).hom ≫
        (widePullbackOptionIso (fun o ↦ f (eqv o))).hom ≫
        pullback.fst _ (f (eqv none)) := by
    rw [widePullbackOptionIso_hom_fst, widePullbackIsoOfEquiv_hom,
      widePullbackMapOfFun_comp f eqv Option.some]
  have hP : P (widePullbackMapOfFun f ((eqv : Option {j : J // j ≠ j₀} → J) ∘ Option.some)) := by
    rw [hfac]
    exact P.comp_mem _ _ (P.of_isIso _)
      (P.comp_mem _ _ (P.of_isIso _) (P.pullback_fst _ (f (eqv none))
        (by simpa only [eqv, Equiv.optionSubtypeNe_none] using hf)))
  rwa [hsome] at hP

private theorem widePullbackMapOfFun_mem_aux [HasFiniteWidePullbacks C]
    (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {X : C} :
    ∀ {n : ℕ} {J J' : Type} [Fintype J] [Fintype J'] {Y : J → C} (f : ∀ j : J, Y j ⟶ X)
      (e : J' ↪ J), (∀ j, j ∉ Set.range e → P (f j)) →
        Fintype.card J - Fintype.card J' = n → P (widePullbackMapOfFun f e)
  | 0, J, J', _, _, _, f, e, _hf, hn => by
    have hbij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, le_antisymm (Fintype.card_le_of_injective e e.injective)
        (Nat.sub_eq_zero_iff_le.mp hn)⟩
    let eqv := Equiv.ofBijective e hbij
    have heqv : (eqv : J' → J) = e := Equiv.coe_ofBijective _ hbij
    have hP : P (widePullbackMapOfFun f (eqv : J' → J)) := by
      rw [← widePullbackIsoOfEquiv_hom f eqv]
      exact P.of_isIso _
    rwa [heqv] at hP
  | n + 1, J, J', _, _, Y, f, e, hf, hn => by
    have : DecidableEq J := Classical.decEq J
    have hlt : Fintype.card J' < Fintype.card J := by omega
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, j₀ ∉ Set.range e := by
      by_contra h; push Not at h
      exact absurd (Fintype.card_le_of_surjective e fun j ↦ h j) (not_le_of_gt hlt)
    let e₁ : J' ↪ {j : J // j ≠ j₀} := ⟨fun j' ↦ ⟨e j', fun h ↦ hj₀ ⟨j', h⟩⟩,
      fun a b h ↦ e.injective (congrArg Subtype.val h)⟩
    have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
    have hcardJ'' : Fintype.card {j : J // j ≠ j₀} = Fintype.card J - 1 := by
      simp [Fintype.card_subtype_compl]
    have hP₁ := widePullbackMapOfFun_mem_aux P (n := n) (fun j : {j : J // j ≠ j₀} ↦ f j.val) e₁
      (fun j hj ↦ hf j.val fun ⟨j', hj'⟩ ↦ hj ⟨j', Subtype.ext hj'⟩) (by rw [hcardJ'']; omega)
    have he : (e : J' → J) = Subtype.val ∘ e₁ := funext fun _ ↦ rfl
    rw [he, ← widePullbackMapOfFun_comp f Subtype.val e₁]
    exact P.comp_mem _ _ (widePullbackMapOfFun_subtype_ne P f j₀ (hf j₀ hj₀)) hP₁

/-- Any multiplicative morphism property stable under base change passes from the forgotten
factors `f j`, `j ∉ Set.range e`, of a family `f : ∀ j : J, Y j ⟶ X` to the forgetful map
`widePullbackMapOfFun f e` along an injection `e : J' ↪ J`. -/
theorem widePullbackMapOfFun_mem_of_injective [HasFiniteWidePullbacks C]
    (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {X : C} {J J' : Type} [Finite J] [Finite J'] {Y : J → C} (f : ∀ j : J, Y j ⟶ X)
    (e : J' ↪ J) (hf : ∀ j, j ∉ Set.range e → P (f j)) :
    P (widePullbackMapOfFun f e) := by
  cases nonempty_fintype J
  cases nonempty_fintype J'
  exact widePullbackMapOfFun_mem_aux P f e hf rfl

end MorphismProperties

end TauCeti.CategoryTheory.Limits
