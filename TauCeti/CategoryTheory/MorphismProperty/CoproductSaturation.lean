/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.SetTheory.Cardinal.Order
public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Preorder
public import TauCeti.CategoryTheory.MorphismProperty.Colimits

/-!
# Coproduct closure from transfinite-composition closure

Let `C` have `w`-small coproducts. A morphism property of `C` that is stable under cobase change and
under transfinite compositions of `w`-small shape is stable under `w`-small coproducts. So a class
that is only known to be stable under pushouts and transfinite compositions, such as the class of
trivial cofibrations in the hypotheses of Smith's recognition theorem, is automatically stable under
coproducts.

## Main results

* `isStableUnderCoproductsOfShape_of_isStableUnderTransfiniteCompositionOfShape`: the statement for
  coproducts indexed by one well-ordered type `α`, which needs only coproducts of shape `α` and
  transfinite compositions of shape `WithTop α`.
* `isStableUnderCoproducts_of_isStableUnderTransfiniteComposition`: the statement for all `w`-small
  coproducts.
-/

public section

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-! The proof considers the chain indexed by `WithTop α` that changes one summand at each successor
stage. Each summand is constant before and after its own stage, so the chain is continuous at limit
stages. Each step is a map of coproducts with only one component that is not an isomorphism, hence a
pushout of a map in the class, and the composite of the whole chain is `Sigma.map`. -/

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

private lemma isIso_summandChain_map (i : α) {j k : WithTop α} (φ : j ⟶ k)
    (h : summandStage i j = summandStage i k) : IsIso ((summandChain f i).map φ) := by
  have : IsIso ((summandStage i).monotone.functor.map φ) := (PartialOrder.isIso_iff_eq _).2 h
  exact (ComposableArrows.mk₁ (f i)).map_isIso ((summandStage i).monotone.functor.map φ)

private lemma mem_mk₁_map (K : MorphismProperty C) {X Y : C} {g : X ⟶ Y} (hg : K g)
    {a b : Fin 2} (φ : a ⟶ b) (ha : a = 0) (hb : b = 1) :
    K ((ComposableArrows.mk₁ g).map φ) := by
  subst ha hb
  exact hg

/-- The chains of all summands, packaged as a functor to a discrete-diagram category. -/
private def summandChains : WithTop α ⥤ Discrete α ⥤ C :=
  (Discrete.functor (summandChain f)).flip

/-- On the `i`-th summand, a transition map of `summandChains f` is the corresponding map of
`ComposableArrows.mk₁ (f i)`. This is the only place where the definitions of the chains are
unfolded. -/
private lemma summandChains_map_app {j k : WithTop α} (φ : j ⟶ k) (i : α) :
    ((summandChains f).map φ).app ⟨i⟩ =
      (ComposableArrows.mk₁ (f i)).map ((summandStage i).monotone.functor.map φ) :=
  rfl

/-- If the `i`-th summand is at the same stage at `j₀ < m` as at `m`, then its chain is constant
from `j₀` to `m`, so its value at `m` is the colimit of its values before `m`. -/
private lemma nonempty_isColimit_summandChain (i : α) {m : WithTop α} (j₀ : Set.Iio m)
    (h : summandStage i j₀ = summandStage i m) :
    Nonempty (IsColimit ((Set.principalSegIio m).cocone (summandChain f i))) := by
  have : Nonempty (Set.Iio m) := ⟨j₀⟩
  have hc : ((Set.principalSegIio m).monotone.functor ⋙ summandChain f i).IsEventuallyConstantFrom
      j₀ := fun j φ ↦
    isIso_summandChain_map f i (homOfLE (leOfHom φ) : (j₀ : WithTop α) ⟶ j)
      (le_antisymm ((summandStage i).monotone (leOfHom φ))
        (((summandStage i).monotone j.property.le).trans h.ge))
  have : IsIso (((Set.principalSegIio m).cocone (summandChain f i)).ι.app j₀) :=
    isIso_summandChain_map f i (homOfLE j₀.property.le : (j₀ : WithTop α) ⟶ m) h
  exact ⟨hc.isColimitOfIsIso _⟩

variable [SuccOrder (WithTop α)] [OrderBot (WithTop α)] [WellFoundedLT α]

/-- Each summand chain is well-order-continuous. -/
private instance (i : α) : (summandChain f i).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    by_cases h : (i : WithTop α) < m
    · exact nonempty_isColimit_summandChain f i
        ⟨Order.succ (i : WithTop α), (Order.IsSuccLimit.succ_lt_iff hm).2 h⟩
        ((summandStage_of_lt (Order.lt_succ_of_not_isMax (by simp))).trans
          (summandStage_of_lt h).symm)
    · exact nonempty_isColimit_summandChain f i ⟨⊥, Order.IsSuccLimit.bot_lt hm⟩
        ((summandStage_of_not_lt not_lt_bot).trans (summandStage_of_not_lt h).symm)

private instance : (summandChains f).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨evaluationJointlyReflectsColimits _ fun ⟨i⟩ ↦
    (summandChain f i).isColimitOfIsWellOrderContinuous m hm⟩

variable [HasColimitsOfShape (Discrete α) C]

/-- For `K` stable under pushouts and transfinite composition, the map from the first
to the last stage of the coproduct chain lies in `K` if every component of `f` does. -/
private lemma map_bot_top_mem (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [K.IsStableUnderTransfiniteCompositionOfShape (WithTop α)] (hf : ∀ i, K (f i)) :
    K ((summandChains f ⋙ colim).map (homOfLE bot_le : (⊥ : WithTop α) ⟶ ⊤)) := by
  refine K.transfiniteCompositionsOfShape_le (WithTop α) _ ⟨{
    F := summandChains f ⋙ colim
    isoBot := Iso.refl _
    incl := (coconeOfDiagramTerminal isTerminalTop (summandChains f ⋙ colim)).ι
    isColimit := colimitOfDiagramTerminal isTerminalTop _
    fac := Category.id_comp _
    map_mem := ?_ }⟩
  intro j hj
  induction j using WithTop.recTopCoe with
  | top => exact (hj isMax_top).elim
  | coe i =>
    have h₀ : (i : WithTop α) < Order.succ (i : WithTop α) := Order.lt_succ_of_not_isMax hj
    refine colimMap_mem_of_isIso_of_ne K ((summandChains f).map _) i ?_ ?_
    · have h₁ : summandStage i (i : WithTop α) = 0 := summandStage_of_not_lt (lt_irrefl _)
      have h₂ : summandStage i (Order.succ (i : WithTop α)) = 1 := summandStage_of_lt h₀
      rw [summandChains_map_app]
      exact mem_mk₁_map K (hf i) _ h₁ h₂
    · intro k hk
      rw [summandChains_map_app]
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
    [K.IsStableUnderTransfiniteCompositionOfShape (WithTop α)] (hf : ∀ i, K (f i)) :
    K (Limits.Sigma.map f) := by
  have h₀ (i : α) : summandStage i ⊥ = 0 := summandStage_of_not_lt not_lt_bot
  have h₁ (i : α) : summandStage i ⊤ = 1 := summandStage_of_lt (WithTop.coe_lt_top i)
  let e₀ : Discrete.functor A ≅ (summandChains f).obj ⊥ := Discrete.natIso fun ⟨i⟩ ↦
    (ComposableArrows.mk₁ (f i)).mapIso (eqToIso (h₀ i).symm)
  let e₁ : Discrete.functor B ≅ (summandChains f).obj ⊤ := Discrete.natIso fun ⟨i⟩ ↦
    (ComposableArrows.mk₁ (f i)).mapIso (eqToIso (h₁ i).symm)
  have w : e₀.hom ≫ (summandChains f).map (homOfLE bot_le : (⊥ : WithTop α) ⟶ ⊤) =
      Discrete.natTrans (fun i ↦ f i.as) ≫ e₁.hom := by
    ext ⟨i⟩
    -- Both sides are values of the functor `ComposableArrows.mk₁ (f i)` on maps of `Fin 2`. The
    -- objects of the chains agree with the values of this functor only by unfolding the chains, so
    -- `rw [← Functor.map_comp]` does not apply before this `change`.
    change (ComposableArrows.mk₁ (f i)).map (eqToHom (h₀ i).symm) ≫
      (ComposableArrows.mk₁ (f i)).map ((summandStage i).monotone.functor.map (homOfLE bot_le)) =
        (ComposableArrows.mk₁ (f i)).map (homOfLE (Fin.zero_le 1)) ≫
          (ComposableArrows.mk₁ (f i)).map (eqToHom (h₁ i).symm)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  have sq : colim.map e₀.hom ≫
      colim.map ((summandChains f).map (homOfLE bot_le : (⊥ : WithTop α) ⟶ ⊤)) =
        Limits.Sigma.map f ≫ colim.map e₁.hom := by
    rw [← Functor.map_comp, w, Functor.map_comp]
    rfl
  exact (K.arrow_mk_iso_iff (Arrow.isoMk (colim.mapIso e₀) (colim.mapIso e₁) sq)).2
    (map_bot_top_mem f K hf)

end CoproductChain

/-- Let `α` be well-ordered. If `C` has coproducts of shape `α`, a class stable under cobase change
and under transfinite compositions of shape `WithTop α` is stable under coproducts of shape `α`. -/
lemma isStableUnderCoproductsOfShape_of_isStableUnderTransfiniteCompositionOfShape
    (K : MorphismProperty C) [K.IsStableUnderCobaseChange] (α : Type w) [LinearOrder α]
    [WellFoundedLT α] [SuccOrder (WithTop α)] [OrderBot (WithTop α)]
    [HasColimitsOfShape (Discrete α) C]
    [K.IsStableUnderTransfiniteCompositionOfShape (WithTop α)] :
    K.IsStableUnderCoproductsOfShape α :=
  IsStableUnderCoproductsOfShape.mk _ _ fun _ _ _ _ f hf ↦ CoproductChain.sigmaMap_mem f K hf

/-- If `C` has `w`-small coproducts, a class stable under pushouts and transfinite
composition of `w`-small well-ordered shapes is stable under `w`-small coproducts. -/
instance (priority := low) isStableUnderCoproducts_of_isStableUnderTransfiniteComposition
    [HasCoproducts.{w} C] (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} K] : IsStableUnderCoproducts.{w} K where
  isStableUnderCoproductsOfShape α := by
    obtain ⟨_, _⟩ := exists_wellFoundedLT α
    let _ : SuccOrder (WithTop α) := SuccOrder.ofLinearWellFoundedLT _
    let _ : OrderBot (WithTop α) := WellFoundedLT.toOrderBot _
    exact K.isStableUnderCoproductsOfShape_of_isStableUnderTransfiniteCompositionOfShape α

end CategoryTheory.MorphismProperty
