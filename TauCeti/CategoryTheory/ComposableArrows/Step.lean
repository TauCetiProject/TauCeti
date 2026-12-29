/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous
public import Mathlib.Order.SuccPred.Basic

/-!
# Diagrams with a single step

Let `J` be a linear order and `n : J`. The step function `ComposableArrows.stepIndex n : J → Fin 2`
is `0` up to `n` and `1` afterwards. Composing it with the diagram `ComposableArrows.mk₁ f` of a
morphism `f : X ⟶ Y` gives the functor `ComposableArrows.stepFunctor f n : J ⥤ C`, which is
constantly `X` up to `n` and constantly `Y` afterwards. Its transition maps are isomorphisms between
stages on the same side of the step (`ComposableArrows.isIso_stepFunctor_map`), in particular from a
stage other than `n` to its successor (`ComposableArrows.isIso_stepFunctor_map_succ`), and `f` from
a stage up to `n` to a stage after `n` (`ComposableArrows.stepFunctorArrowIso`). If `J` has no
maximum, the step function is final (`ComposableArrows.final_monotone_stepIndex_functor`), so that a
colimit of `mk₁ f` is also one of `stepFunctor f n`. The functor `stepFunctor f n` is always
well-order-continuous (`ComposableArrows.isWellOrderContinuous_stepFunctor`), since it is constant
on an interval below each limit stage.

Such diagrams describe transfinite compositions in which a given summand or cell is attached at one
stage only.
-/

public section

universe v u w

open CategoryTheory.Limits

namespace CategoryTheory.ComposableArrows

variable {J : Type w} [LinearOrder J]

/-- The step function `J → Fin 2` which is `0` up to `n` and `1` afterwards. -/
@[expose] def stepIndex (n k : J) : Fin 2 := if k ≤ n then 0 else 1

/-- Up to stage `n`, the index is `0`. -/
@[simp] lemma stepIndex_of_le {n k : J} (h : k ≤ n) : stepIndex n k = 0 := by
  simp [stepIndex, h]

/-- After stage `n`, the index is `1`. -/
@[simp] lemma stepIndex_of_lt {n k : J} (h : n < k) : stepIndex n k = 1 := by
  simp [stepIndex, not_le.2 h]

/-- The index is monotone in the stage. -/
lemma monotone_stepIndex (n : J) : Monotone (stepIndex n) := by
  intro k l hkl
  by_cases hl : l ≤ n
  · rw [stepIndex_of_le hl, stepIndex_of_le (hkl.trans hl)]
  · rw [stepIndex_of_lt (not_le.1 hl)]
    exact Fin.le_last _

/-- If `J` has no maximum, the step function is final as a functor `J ⥤ Fin 2`: it takes the value
`1`. -/
instance final_monotone_stepIndex_functor [NoMaxOrder J] (n : J) :
    (monotone_stepIndex n).functor.Final :=
  (Monotone.final_functor_iff _).2 fun _ ↦
    let ⟨m, hm⟩ := exists_gt n
    ⟨m, (Fin.le_last _).trans_eq (stepIndex_of_lt hm).symm⟩

/-- The index changes only from stage `n` to its successor. -/
lemma stepIndex_succ_of_ne [SuccOrder J] {n k : J} (h : k ≠ n) :
    stepIndex n (Order.succ k) = stepIndex n k := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [stepIndex_of_le (Order.succ_le_of_lt h), stepIndex_of_le h.le]
  · rw [stepIndex_of_lt (h.trans_le (Order.le_succ k)), stepIndex_of_lt h]

variable {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y)

/-- The diagram `mk₁ f` sends a morphism between equal objects of `Fin 2` to an isomorphism. -/
lemma isIso_mk₁_map_of_eq {a b : Fin 2} (φ : a ⟶ b) (h : a = b) :
    IsIso ((mk₁ f).map φ) :=
  have : IsIso φ := (PartialOrder.isIso_iff_eq φ).2 h
  (mk₁ f).map_isIso φ

/-- The diagram `mk₁ f` sends the morphism from `0` to `1` to `f`. The endpoints are variables, so
that this applies when they are only propositionally equal to `0` and `1`. -/
def mk₁ArrowIso {a b : Fin 2} (φ : a ⟶ b) (ha : a = 0) (hb : b = 1) :
    Arrow.mk f ≅ Arrow.mk ((mk₁ f).map φ) := by
  subst ha hb
  exact Iso.refl _

/-- The source component of `mk₁ArrowIso` is inverse to a transition map of the diagram `mk₁ f`. -/
@[reassoc]
lemma mk₁ArrowIso_hom_left_comp {a b : Fin 2} (φ : a ⟶ b) (ha : a = 0) (hb : b = 1) (ψ : a ⟶ 0) :
    (mk₁ArrowIso f φ ha hb).hom.left ≫ (mk₁ f).map ψ = 𝟙 X := by
  subst ha hb
  -- After `subst`, the isomorphism `mk₁ArrowIso` is `Iso.refl _` by definition.
  have h : (mk₁ArrowIso f φ rfl rfl).hom.left = 𝟙 X := rfl
  rw [Subsingleton.elim ψ (𝟙 _), CategoryTheory.Functor.map_id, h]
  exact Category.comp_id _

/-- The target component of `mk₁ArrowIso` is inverse to a transition map of the diagram `mk₁ f`. -/
@[reassoc]
lemma mk₁ArrowIso_hom_right_comp {a b : Fin 2} (φ : a ⟶ b) (ha : a = 0) (hb : b = 1)
    (ψ : b ⟶ Fin.last 1) :
    (mk₁ArrowIso f φ ha hb).hom.right ≫ (mk₁ f).map ψ = 𝟙 Y := by
  subst ha hb
  -- After `subst`, the isomorphism `mk₁ArrowIso` is `Iso.refl _` by definition.
  have h : (mk₁ArrowIso f φ rfl rfl).hom.right = 𝟙 Y := rfl
  rw [Subsingleton.elim ψ (𝟙 _), CategoryTheory.Functor.map_id, h]
  exact Category.comp_id _

/-- The functor `J ⥤ C` which is constantly `X` up to stage `n`, constantly `Y` after stage `n`, and
`f` from the stages up to `n` to the later ones. -/
abbrev stepFunctor (n : J) : J ⥤ C :=
  (monotone_stepIndex n).functor ⋙ mk₁ f

/-- The transition maps of `stepFunctor f n` between stages on the same side of the step are
isomorphisms. -/
lemma isIso_stepFunctor_map {n j k : J} (φ : j ⟶ k) (h : stepIndex n j = stepIndex n k) :
    IsIso ((stepFunctor f n).map φ) :=
  isIso_mk₁_map_of_eq f ((monotone_stepIndex n).functor.map φ) h

/-- The transition maps of `stepFunctor f n` from a stage other than `n` to its successor are
isomorphisms. -/
lemma isIso_stepFunctor_map_succ [SuccOrder J] {n k : J} (h : k ≠ n) :
    IsIso ((stepFunctor f n).map (homOfLE (Order.le_succ k))) :=
  isIso_stepFunctor_map f _ (stepIndex_succ_of_ne h).symm

/-- The transition maps of `stepFunctor f n` from a stage up to `n` to a stage after `n` are `f`. -/
def stepFunctorArrowIso {n j k : J} (φ : j ⟶ k) (hj : j ≤ n) (hk : n < k) :
    Arrow.mk f ≅ Arrow.mk ((stepFunctor f n).map φ) :=
  mk₁ArrowIso f ((monotone_stepIndex n).functor.map φ) (stepIndex_of_le hj) (stepIndex_of_lt hk)

/-- The source component of `stepFunctorArrowIso` is inverse to a transition map of the diagram
`mk₁ f`. -/
@[reassoc]
lemma stepFunctorArrowIso_hom_left_comp {n j k : J} (φ : j ⟶ k) (hj : j ≤ n) (hk : n < k)
    (ψ : stepIndex n j ⟶ 0) :
    (stepFunctorArrowIso f φ hj hk).hom.left ≫ (mk₁ f).map ψ = 𝟙 X :=
  mk₁ArrowIso_hom_left_comp f _ _ _ ψ

/-- The target component of `stepFunctorArrowIso` is inverse to a transition map of the diagram
`mk₁ f`. -/
@[reassoc]
lemma stepFunctorArrowIso_hom_right_comp {n j k : J} (φ : j ⟶ k) (hj : j ≤ n) (hk : n < k)
    (ψ : stepIndex n k ⟶ Fin.last 1) :
    (stepFunctorArrowIso f φ hj hk).hom.right ≫ (mk₁ f).map ψ = 𝟙 Y :=
  mk₁ArrowIso_hom_right_comp f _ _ _ ψ

/-- If `m` is on the same side of the step as some earlier stage `j₀`, then `stepFunctor f n` is
constant from `j₀` to `m`, so its value at `m` is the colimit of its values before `m`. -/
private lemma nonempty_isColimit_stepFunctor {n m : J} (j₀ : Set.Iio m)
    (h : stepIndex n j₀ = stepIndex n m) :
    Nonempty (IsColimit ((Set.principalSegIio m).cocone (stepFunctor f n))) := by
  have : Nonempty (Set.Iio m) := ⟨j₀⟩
  have hc : ((Set.principalSegIio m).monotone.functor ⋙
      stepFunctor f n).IsEventuallyConstantFrom j₀ := fun j φ ↦
    isIso_stepFunctor_map f (homOfLE (leOfHom φ) : (j₀ : J) ⟶ j)
      (le_antisymm (monotone_stepIndex _ (leOfHom φ))
        ((monotone_stepIndex _ j.property.le).trans h.ge))
  have : IsIso (((Set.principalSegIio m).cocone (stepFunctor f n)).ι.app j₀) :=
    isIso_stepFunctor_map f (homOfLE j₀.property.le : (j₀ : J) ⟶ m) h
  exact ⟨hc.isColimitOfIsIso _⟩

/-- For every linear order `J` and every `n : J`, the functor `stepFunctor f n` is
well-order-continuous: its value at a limit stage is the colimit of its values before that stage. -/
instance isWellOrderContinuous_stepFunctor (n : J) :
    (stepFunctor f n).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    by_cases h : n < m
    · obtain ⟨j, hnj, hjm⟩ := (not_covBy_iff h).1 (hm.isSuccPrelimit n)
      exact nonempty_isColimit_stepFunctor f ⟨j, hjm⟩
        ((stepIndex_of_lt hnj).trans (stepIndex_of_lt h).symm)
    · obtain ⟨j, hjm⟩ := not_isMin_iff.1 hm.not_isMin
      exact nonempty_isColimit_stepFunctor f ⟨j, hjm⟩
        ((stepIndex_of_le (hjm.le.trans (not_lt.1 h))).trans (stepIndex_of_le (not_lt.1 h)).symm)

end CategoryTheory.ComposableArrows
