/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Coproduct closure from transfinite-composition closure

A morphism property closed under pushouts and transfinite composition is also closed under
coproducts. A chain indexed by `WithTop α` changes one summand at each successor stage. The
individual summand chains are eventually constant at limit stages, so their continuity follows
from Mathlib's eventually-constant-functor theorem. The composite from the first to the last
stage is therefore a transfinite composite of pushouts and identifies with `Sigma.map`.
-/

public section

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- If one component of a natural transformation between discrete diagrams with colimits
satisfies `K`, and every other component is an isomorphism, then the induced map on colimits
satisfies `K`, provided `K` is stable under cobase change. -/
lemma colimMap_mem_of_isIso_of_ne (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    {α : Type w} {X Y : Discrete α ⥤ C} [HasColimit X] [HasColimit Y] (τ : X ⟶ Y) (i : α)
    (hi : K (τ.app ⟨i⟩)) (h : ∀ k, k ≠ i → IsIso (τ.app ⟨k⟩)) :
    K (colimMap τ) := by
  classical
  have sq : IsPushout (colimit.ι X ⟨i⟩) (τ.app ⟨i⟩) (colimMap τ)
      (colimit.ι Y ⟨i⟩) := by
    refine ⟨⟨by simp⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ colimit.desc Y ⟨s.pt, Discrete.natTrans fun ⟨k⟩ ↦
        if hk : k = i then Y.map (eqToHom (by rw [hk])) ≫ s.inr
        else
          have := h k hk
          inv (τ.app ⟨k⟩) ≫ colimit.ι X ⟨k⟩ ≫ s.inl⟩) ?_ ?_ ?_⟩⟩
    · intro s
      ext ⟨k⟩
      by_cases hk : k = i
      · subst hk
        simp [s.condition]
      · simp [hk]
    · intro s
      simp
    · intro s m h₁ h₂
      ext ⟨k⟩
      by_cases hk : k = i
      · subst hk
        simp [h₂]
      · have := h k hk
        simp [hk, ← h₁]
  exact K.of_isPushout sq hi

namespace CoproductChain

variable {α : Type w} [LinearOrder α] {A B : α → C} (f : ∀ i, A i ⟶ B i)

/-- The stage of the `i`-th summand: `0` up to `i` and `1` after `i`. -/
private def summandStage (i : α) : WithTop α →o Fin 2 where
  toFun j := if (i : WithTop α) < j then 1 else 0
  monotone' j k h := by
    dsimp only
    split_ifs with h₁ h₂
    · rfl
    · exact (h₂ (h₁.trans_le h)).elim
    · exact Fin.zero_le _
    · rfl

private lemma summandStage_of_lt {i : α} {j : WithTop α} (h : (i : WithTop α) < j) :
    summandStage i j = 1 := ite_eq_left h

private lemma summandStage_of_not_lt {i : α} {j : WithTop α} (h : ¬ (i : WithTop α) < j) :
    summandStage i j = 0 := ite_eq_right h

/-- The chain of the `i`-th summand, changing from `A i` to `B i` after stage `i`. -/
private def summandChain (i : α) : WithTop α ⥤ C :=
  (summandStage i).monotone.functor ⋙ ComposableArrows.mk₁ (f i)

private lemma isIso_map_of_eq {P : Type*} [PartialOrder P] (F : P ⥤ C) {a b : P}
    (φ : a ⟶ b) (h : a = b) :
    IsIso (F.map φ) := by
  subst h
  rw [Subsingleton.elim φ (𝟙 _)]
  infer_instance

private lemma isIso_summandChain_map (i : α) {j k : WithTop α} (φ : j ⟶ k)
    (h : summandStage i j = summandStage i k) : IsIso ((summandChain f i).map φ) :=
  isIso_map_of_eq (ComposableArrows.mk₁ (f i)) ((summandStage i).monotone.functor.map φ) h

private lemma mem_mk₁_map (K : MorphismProperty C) {X Y : C} {g : X ⟶ Y} (hg : K g)
    {a b : Fin 2} (φ : a ⟶ b) (ha : a = 0) (hb : b = 1) :
    K ((ComposableArrows.mk₁ g).map φ) := by
  subst ha hb
  exact hg

/-- The chains of all summands, packaged as a functor to a discrete-diagram category. -/
private def summandChains : WithTop α ⥤ Discrete α ⥤ C :=
  (Discrete.functor (summandChain f)).flip

variable [SuccOrder (WithTop α)] [OrderBot (WithTop α)] [WellFoundedLT α]

/-- Each summand chain is well-order-continuous. -/
private instance (i : α) : (summandChain f i).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    have : Nonempty (Set.Iio m) := ⟨⟨⊥, Order.IsSuccLimit.bot_lt hm⟩⟩
    by_cases h : (i : WithTop α) < m
    · let j₀ : Set.Iio m :=
        ⟨Order.succ (i : WithTop α), (Order.IsSuccLimit.succ_lt_iff hm).2 h⟩
      have h₀ : (i : WithTop α) < Order.succ (i : WithTop α) :=
        Order.lt_succ_of_not_isMax (by simp)
      have hc :
          ((Set.principalSegIio m).monotone.functor ⋙ summandChain f i).IsEventuallyConstantFrom
          j₀ := fun j φ ↦ isIso_summandChain_map f i
          (homOfLE (leOfHom φ) : (j₀ : WithTop α) ⟶ j) (by
        have : (i : WithTop α) < j.val := h₀.trans_le (leOfHom φ)
        exact (summandStage_of_lt h₀).trans (summandStage_of_lt this).symm)
      have : IsIso (((Set.principalSegIio m).cocone (summandChain f i)).ι.app j₀) :=
        isIso_summandChain_map f i (homOfLE j₀.property.le : (j₀ : WithTop α) ⟶ m)
          ((summandStage_of_lt h₀).trans (summandStage_of_lt h).symm)
      exact ⟨hc.isColimitOfIsIso _⟩
    · let j₀ : Set.Iio m := ⟨⊥, Order.IsSuccLimit.bot_lt hm⟩
      have hc :
          ((Set.principalSegIio m).monotone.functor ⋙ summandChain f i).IsEventuallyConstantFrom
          j₀ := fun j φ ↦ isIso_summandChain_map f i
          (homOfLE (leOfHom φ) : (j₀ : WithTop α) ⟶ j) (by
        have : ¬ (i : WithTop α) < j.val := fun h' ↦ h (h'.trans j.property)
        exact (summandStage_of_not_lt not_lt_bot).trans (summandStage_of_not_lt this).symm)
      have : IsIso (((Set.principalSegIio m).cocone (summandChain f i)).ι.app j₀) :=
        isIso_summandChain_map f i (homOfLE j₀.property.le : (j₀ : WithTop α) ⟶ m)
          ((summandStage_of_not_lt not_lt_bot).trans (summandStage_of_not_lt h).symm)
      exact ⟨hc.isColimitOfIsIso _⟩

private instance : (summandChains f).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨evaluationJointlyReflectsColimits _ fun ⟨i⟩ ↦
    (summandChain f i).isColimitOfIsWellOrderContinuous m hm⟩

variable [HasCoproducts.{w} C]

private instance : (summandChains f ⋙ colim).IsWellOrderContinuous where
  nonempty_isColimit m hm :=
    ⟨isColimitOfPreserves colim ((summandChains f).isColimitOfIsWellOrderContinuous m hm)⟩

/-- For `K` stable under pushouts and transfinite composition, the map from the first
to the last stage of the coproduct chain lies in `K` if every component of `f` does. -/
private lemma map_bot_top_mem (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} K] (hf : ∀ i, K (f i)) :
    K ((summandChains f ⋙ colim).map (homOfLE bot_le : (⊥ : WithTop α) ⟶ ⊤)) := by
  refine K.transfiniteCompositionsOfShape_le (WithTop α) _ ⟨{
    F := summandChains f ⋙ colim
    isoBot := Iso.refl _
    incl := (coconeOfDiagramTerminal isTerminalTop (summandChains f ⋙ colim)).ι
    isColimit := colimitOfDiagramTerminal isTerminalTop _
    fac := by simp; rfl
    map_mem := ?_ }⟩
  intro j hj
  induction j using WithTop.recTopCoe with
  | top => exact (hj isMax_top).elim
  | coe i =>
    have h₀ : (i : WithTop α) < Order.succ (i : WithTop α) := Order.lt_succ_of_not_isMax hj
    refine colimMap_mem_of_isIso_of_ne K ((summandChains f).map _) i ?_ ?_
    · have h₁ : summandStage i (i : WithTop α) = 0 := summandStage_of_not_lt (lt_irrefl _)
      have h₂ : summandStage i (Order.succ (i : WithTop α)) = 1 := summandStage_of_lt h₀
      exact mem_mk₁_map K (hf i)
        ((summandStage i).monotone.functor.map (homOfLE (Order.le_succ (i : WithTop α)))) h₁ h₂
    · intro k hk
      refine isIso_summandChain_map f k (homOfLE (Order.le_succ (i : WithTop α))) ?_
      have : (k : WithTop α) < Order.succ (i : WithTop α) ↔ (k : WithTop α) < i := by
        rw [Order.lt_succ_iff_of_not_isMax hj, le_iff_lt_or_eq]
        simp [hk]
      by_cases hki : (k : WithTop α) < i
      · exact (summandStage_of_lt hki).trans (summandStage_of_lt (this.2 hki)).symm
      · exact (summandStage_of_not_lt hki).trans (summandStage_of_not_lt (mt this.1 hki)).symm

/-- For `K` stable under pushouts and transfinite composition, `Sigma.map f` lies in `K`
if every component of `f` does. -/
private lemma sigmaMap_mem (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} K] (hf : ∀ i, K (f i)) :
    K (Limits.Sigma.map f) := by
  have h₀ (i : α) : summandStage i ⊥ = 0 := summandStage_of_not_lt not_lt_bot
  have h₁ (i : α) : summandStage i ⊤ = 1 := summandStage_of_lt (WithTop.coe_lt_top i)
  let e₀ : Discrete.functor A ≅ (summandChains f).obj ⊥ := Discrete.natIso fun ⟨i⟩ ↦
    (ComposableArrows.mk₁ (f i)).mapIso (eqToIso (h₀ i).symm)
  let e₁ : Discrete.functor B ≅ (summandChains f).obj ⊤ := Discrete.natIso fun ⟨i⟩ ↦
    (ComposableArrows.mk₁ (f i)).mapIso (eqToIso (h₁ i).symm)
  have w : e₀.hom ≫ (summandChains f).map (homOfLE bot_le : (⊥ : WithTop α) ⟶ ⊤) =
      Discrete.natTrans (fun ⟨i⟩ ↦ f i) ≫ e₁.hom := by
    ext ⟨i⟩
    -- Expand the endpoint maps through `ComposableArrows.mk₁` before combining them.
    change (ComposableArrows.mk₁ (f i)).map (eqToHom (h₀ i).symm) ≫
      (ComposableArrows.mk₁ (f i)).map ((summandStage i).monotone.functor.map (homOfLE bot_le)) =
        (ComposableArrows.mk₁ (f i)).map (homOfLE (Fin.zero_le 1)) ≫
          (ComposableArrows.mk₁ (f i)).map (eqToHom (h₁ i).symm)
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  refine (K.arrow_mk_iso_iff (Arrow.isoMk (colim.mapIso e₀) (colim.mapIso e₁) ?_)).2
    (map_bot_top_mem f K hf)
  -- Re-express the square of maps on colimits using `e₀`, `e₁` and the chain map.
  change colim.map _ ≫ colim.map _ = colim.map _ ≫ colim.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congr(colim.map $w)

end CoproductChain

/-- If `C` has `w`-small coproducts, a class stable under pushouts and transfinite
composition of `w`-small well-ordered shapes is stable under `w`-small coproducts. -/
instance (priority := low) isStableUnderCoproducts_of_isStableUnderTransfiniteComposition
    [HasCoproducts.{w} C] (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} K] : IsStableUnderCoproducts.{w} K where
  isStableUnderCoproductsOfShape α := by
    refine IsStableUnderCoproductsOfShape.mk _ _ fun X₁ X₂ _ _ f hf ↦ ?_
    obtain ⟨_, _⟩ := exists_wellFoundedLT α
    let _ : SuccOrder (WithTop α) := SuccOrder.ofLinearWellFoundedLT _
    let _ : OrderBot (WithTop α) := WellFoundedLT.toOrderBot _
    exact CoproductChain.sigmaMap_mem f K hf

end CategoryTheory.MorphismProperty
