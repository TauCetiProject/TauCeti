/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.SetTheory.Cardinal.Order
public import TauCeti.CategoryTheory.ComposableArrows.Step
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

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-! The proof considers the chain indexed by `WithTop α` that changes one summand at each successor
stage. Each summand is constant before and after its own stage, so the chain is continuous at limit
stages. Each step is a map of coproducts with only one component that is not an isomorphism, hence a
pushout of a map in the class, and the composite of the whole chain is `Sigma.map`. -/

namespace CoproductChain

variable {α : Type w} [LinearOrder α] {A B : α → C} (f : ∀ i, A i ⟶ B i)

/-- The chains of all summands, packaged as a functor to a discrete-diagram category. The chain of
the `i`-th summand is `stepFunctor (f i) i`, which changes from `A i` to `B i` after stage `i`. -/
private def summandChains : WithTop α ⥤ Discrete α ⥤ C :=
  (Discrete.functor fun i ↦ stepFunctor (f i) (i : WithTop α)).flip

/-- On the `i`-th summand, the transition maps of `summandChains f` are those of
`stepFunctor (f i) i`. -/
private lemma summandChains_map_app {j k : WithTop α} (φ : j ⟶ k) (i : α) :
    ((summandChains f).map φ).app ⟨i⟩ = (stepFunctor (f i) (i : WithTop α)).map φ :=
  rfl

/-- If the `i`-th summand is at the same stage at `j₀ < m` as at `m`, then its chain is constant
from `j₀` to `m`, so its value at `m` is the colimit of its values before `m`. -/
private lemma nonempty_isColimit_stepFunctor (i : α) {m : WithTop α} (j₀ : Set.Iio m)
    (h : stepIndex (i : WithTop α) j₀ = stepIndex (i : WithTop α) m) :
    Nonempty (IsColimit
      ((Set.principalSegIio m).cocone (stepFunctor (f i) (i : WithTop α)))) := by
  have : Nonempty (Set.Iio m) := ⟨j₀⟩
  have hc : ((Set.principalSegIio m).monotone.functor ⋙
      stepFunctor (f i) (i : WithTop α)).IsEventuallyConstantFrom j₀ := fun j φ ↦
    isIso_stepFunctor_map (f i) (homOfLE (leOfHom φ) : (j₀ : WithTop α) ⟶ j)
      (le_antisymm (monotone_stepIndex _ (leOfHom φ))
        ((monotone_stepIndex _ j.property.le).trans h.ge))
  have : IsIso (((Set.principalSegIio m).cocone
      (stepFunctor (f i) (i : WithTop α))).ι.app j₀) :=
    isIso_stepFunctor_map (f i) (homOfLE j₀.property.le : (j₀ : WithTop α) ⟶ m) h
  exact ⟨hc.isColimitOfIsIso _⟩

/-- Each summand chain is well-order-continuous. -/
private instance (i : α) : (stepFunctor (f i) (i : WithTop α)).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    by_cases h : (i : WithTop α) < m
    · obtain ⟨j, hij, hjm⟩ := (not_covBy_iff h).1 (hm.isSuccPrelimit (i : WithTop α))
      exact nonempty_isColimit_stepFunctor f i ⟨j, hjm⟩
        ((stepIndex_of_lt hij).trans (stepIndex_of_lt h).symm)
    · obtain ⟨j, hjm⟩ := not_isMin_iff.1 hm.not_isMin
      exact nonempty_isColimit_stepFunctor f i ⟨j, hjm⟩
        ((stepIndex_of_le (hjm.le.trans (not_lt.1 h))).trans (stepIndex_of_le (not_lt.1 h)).symm)

-- Colimits of functors to `Discrete α ⥤ C` are computed componentwise, and the component of
-- `summandChains f` at `⟨i⟩` is `stepFunctor (f i) i` by definition of `summandChains`.
private instance : (summandChains f).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨evaluationJointlyReflectsColimits _ fun ⟨i⟩ ↦
    (stepFunctor (f i) (i : WithTop α)).isColimitOfIsWellOrderContinuous m hm⟩

variable [SuccOrder (WithTop α)] [OrderBot (WithTop α)] [WellFoundedLT α]
  [HasColimitsOfShape (Discrete α) C]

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
    · rw [summandChains_map_app]
      exact (K.arrow_mk_iso_iff (stepFunctorArrowIso (f i) _ le_rfl h₀)).1 (hf i)
    · intro k hk
      rw [summandChains_map_app]
      refine isIso_stepFunctor_map (f k) _ ?_
      have : (k : WithTop α) < Order.succ (i : WithTop α) ↔ (k : WithTop α) < i := by
        rw [Order.lt_succ_iff_of_not_isMax hj, le_iff_lt_or_eq]
        simp [hk]
      by_cases hki : (k : WithTop α) < i
      · exact (stepIndex_of_lt hki).trans (stepIndex_of_lt (this.2 hki)).symm
      · exact (stepIndex_of_le (not_lt.1 hki)).trans
          (stepIndex_of_le (not_lt.1 (mt this.1 hki))).symm

/-- For `K` stable under pushouts and transfinite composition, `Sigma.map f` lies in `K`
if every component of `f` does. -/
private lemma sigmaMap_mem (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [K.IsStableUnderTransfiniteCompositionOfShape (WithTop α)] (hf : ∀ i, K (f i)) :
    K (Limits.Sigma.map f) := by
  have h₀ (i : α) : stepIndex (i : WithTop α) ⊥ = 0 := stepIndex_of_le bot_le
  have h₁ (i : α) : stepIndex (i : WithTop α) ⊤ = 1 := stepIndex_of_lt (WithTop.coe_lt_top i)
  -- By definition of `summandChains`, its value at stage `j` and summand `i` is the value of
  -- `mk₁ (f i)` at `stepIndex i j`. The values of `mk₁ (f i)` at `0` and `1` are `A i` and `B i`.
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
      (ComposableArrows.mk₁ (f i)).map ((monotone_stepIndex (i : WithTop α)).functor.map
        (homOfLE bot_le : (⊥ : WithTop α) ⟶ ⊤)) =
        (ComposableArrows.mk₁ (f i)).map (homOfLE (Fin.zero_le 1)) ≫
          (ComposableArrows.mk₁ (f i)).map (eqToHom (h₁ i).symm)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  have sq : colim.map e₀.hom ≫
      colim.map ((summandChains f).map (homOfLE bot_le : (⊥ : WithTop α) ⟶ ⊤)) =
        Limits.Sigma.map f ≫ colim.map e₁.hom := by
    -- `Sigma.map f` is defined as this map between colimits of discrete diagrams.
    have hσ : Limits.Sigma.map f = colim.map (Discrete.natTrans fun i ↦ f i.as) := rfl
    rw [← Functor.map_comp, w, Functor.map_comp, hσ]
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
