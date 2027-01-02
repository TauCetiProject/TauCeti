/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridMarking
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.MonicGrid

/-!
# Evaluating cartesianizations on grids

Evaluation on a grid of upper sets whose projections respect the axes preserves
both markings. When the initial corner of each rectangle is the meet of the two
adjacent corners, evaluation takes marked grids to monic grids and monic grids
to cartesian grids.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.27.
-/

open CategoryTheory Cartesianization Shape

universe u v w w'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}
    {P : Type w} [LinearOrder P] [OrderTop P] {F : P × P ⥤ C}
    {I : Type w'} [Preorder I]

private lemma hom_ext_of_meet {G : Shape (P × P) ⥤ C} (h : IsExact G)
    {S U V : Shape (P × P)} (e : S = U ⊓ V) {f : S ⟶ U} {g : S ⟶ V}
    {T : C} {a b : T ⟶ G.obj S} (hf : a ≫ G.map f = b ≫ G.map f)
    (hg : a ≫ G.map g = b ≫ G.map g) : a = b := by
  subst S
  exact (h U V).hom_ext hf hg

variable [Finite P]

private lemma isPullback_of_meet (hF : IsMonicGrid E₁ E₂ F) (A : GridKart F)
    {S U V T : Shape (P × P)} (e : S = U ⊓ V)
    {f : S ⟶ U} {g : S ⟶ V} {r : U ⟶ T} {s : V ⟶ T}
    (hu : (π _ U).2 = (π _ T).2) (hv : (π _ V).1 = (π _ T).1) :
    IsPullback (A.diagram.map f) (A.diagram.map g) (A.diagram.map r) (A.diagram.map s) := by
  subst S
  exact hF.isPullback_of_inf A (leOfHom r) (leOfHom s) hu hv

variable [E₁.ContainsIdentities] [E₂.ContainsIdentities]
    [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]

/-- Evaluation preserves the markings when projection respects the two axes. -/
public theorem IsMarkedGrid.eval (hF : IsMarkedGrid E₁ E₂ F)
    (h₁ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    (A : GridKart F) (Z : I × I ⥤ Shape (P × P))
    (hZ₁ : ∀ i i' j, (π _ (Z.obj (i, j))).2 = (π _ (Z.obj (i', j))).2)
    (hZ₂ : ∀ i j j', (π _ (Z.obj (i, j))).1 = (π _ (Z.obj (i, j'))).1) :
    IsMarkedGrid E₁ E₂ (Z ⋙ A.diagram) where
  fst_mem i i' hi j := hF.vertical A h₁
    (leOfHom (Z.map ((homOfLE hi, 𝟙 j) : ((i, j) : I × I) ⟶ (i', j)))) (hZ₁ i i' j)
  snd_mem i j j' hj := hF.horizontal A h₂
    (leOfHom (Z.map ((𝟙 i, homOfLE hj) : ((i, j) : I × I) ⟶ (i, j')))) (hZ₂ i j j')

/-- The two sides out of a meet are jointly monic after evaluation. -/
public theorem IsMarkedGrid.eval_monic (hF : IsMarkedGrid E₁ E₂ F)
    (h₁ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    (A : GridKart F) (Z : I × I ⥤ Shape (P × P))
    (hZ₁ : ∀ i i' j, (π _ (Z.obj (i, j))).2 = (π _ (Z.obj (i', j))).2)
    (hZ₂ : ∀ i j j', (π _ (Z.obj (i, j))).1 = (π _ (Z.obj (i, j'))).1)
    (hinf : ∀ ⦃i i' j j' : I⦄, i ≤ i' → j ≤ j' →
      Z.obj (i, j) = Z.obj (i, j') ⊓ Z.obj (i', j)) :
    IsMonicGrid E₁ E₂ (Z ⋙ A.diagram) where
  toIsMarkedGrid := hF.eval h₁ h₂ A Z hZ₁ hZ₂
  hom_ext _ _ _ _ hi hj _ _ _ hf hg :=
    hom_ext_of_meet A.isCartesianization.isExact (hinf hi hj) hf hg

/-- For a monic grid the evaluated meet rectangles are pullbacks. -/
public theorem IsMonicGrid.eval_cartesian (hF : IsMonicGrid E₁ E₂ F)
    (h₁ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    (A : GridKart F) (Z : I × I ⥤ Shape (P × P))
    (hZ₁ : ∀ i i' j, (π _ (Z.obj (i, j))).2 = (π _ (Z.obj (i', j))).2)
    (hZ₂ : ∀ i j j', (π _ (Z.obj (i, j))).1 = (π _ (Z.obj (i, j'))).1)
    (hinf : ∀ ⦃i i' j j' : I⦄, i ≤ i' → j ≤ j' →
      Z.obj (i, j) = Z.obj (i, j') ⊓ Z.obj (i', j)) :
    IsCartesianGrid E₁ E₂ (Z ⋙ A.diagram) where
  fst_mem := (hF.toIsMarkedGrid.eval h₁ h₂ A Z hZ₁ hZ₂).fst_mem
  snd_mem := (hF.toIsMarkedGrid.eval h₁ h₂ A Z hZ₁ hZ₂).snd_mem
  isPullback i i' j j' hi hj :=
    isPullback_of_meet hF A (hinf hi hj) (hZ₁ i i' j') (hZ₂ i' j j')

end TauCeti
