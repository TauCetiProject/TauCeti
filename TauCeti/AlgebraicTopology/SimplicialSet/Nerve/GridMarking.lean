/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CommutingGrid
public import TauCeti.CategoryTheory.Cartesianization.GridKart
public import TauCeti.CategoryTheory.Cartesianization.Marking

/-!
# Markings of cartesianized grids

For a marked grid the two axis markings extend to every cartesianization when
the corresponding morphism properties are admissible. Already in the original
grid the comparison map from any rectangle to a pullback lies in both classes.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Notation 5.25 and Lemma 5.27.
-/

open CategoryTheory Cartesianization

universe u v w w'

namespace TauCeti.IsMarkedGrid

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}

section

variable {P R : Type w} [LinearOrder P] [OrderTop P] [LinearOrder R]
    [OrderTop R] {F : P × R ⥤ C}

private lemma principal_mem (A : GridKart F) {E : MorphismProperty C} {x y : P × R}
    (hxy : x ≤ y) (he : E (F.map ((homOfLE hxy.1, homOfLE hxy.2) : x ⟶ y))) :
    E (A.diagram.map (homOfLE ((Shape.principal _).monotone hxy))) := by
  let := Preorder.smallCategory (P × R)
  change E ((inclusion _ ⋙ A.diagram).map (homOfLE hxy))
  rw [Kart.restrict A]
  exact he

variable [Finite P] [Finite R]

/-- A vertical arrow in a cartesianization lies in the first marking of the grid. -/
public theorem vertical [E₁.ContainsIdentities] [E₁.IsStableUnderBaseChange]
    (hF : IsMarkedGrid E₁ E₂ F) (A : GridKart F)
    (h₁ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    {U V : Shape (P × R)} (hUV : U ≤ V) (hπ : (Shape.π _ U).2 = (Shape.π _ V).2) :
    E₁ (A.diagram.map (homOfLE hUV)) := by
  have : E₁.IsMultiplicative := { comp_mem q p hq hp := (h₁ q p hp).mpr hq }
  refine A.isCartesianization.isExact.vertical E₁ h₁ ?_ hUV hπ
  rintro ⟨i, j⟩ ⟨i', j'⟩ hxy (rfl : j = j')
  exact principal_mem A hxy (hF.fst_mem hxy.1 j)

/-- A horizontal arrow in a cartesianization lies in the second marking of the grid. -/
public theorem horizontal [E₂.ContainsIdentities] [E₂.IsStableUnderBaseChange]
    (hF : IsMarkedGrid E₁ E₂ F) (A : GridKart F)
    (h₂ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    {U V : Shape (P × R)} (hUV : U ≤ V) (hπ : (Shape.π _ U).1 = (Shape.π _ V).1) :
    E₂ (A.diagram.map (homOfLE hUV)) := by
  have : E₂.IsMultiplicative := { comp_mem q p hq hp := (h₂ q p hp).mpr hq }
  refine A.isCartesianization.isExact.horizontal E₂ h₂ ?_ hUV hπ
  rintro ⟨i, j⟩ ⟨i', j'⟩ hxy (rfl : i = i')
  exact principal_mem A hxy (hF.snd_mem i hxy.2)

end

/-- For any rectangle in a marked grid the comparison to a chosen pullback is
simultaneously vertical and horizontal in the sense of the two markings. -/
public theorem comparison_mem {P : Type w} {R : Type w'} [Preorder P] [Preorder R]
    {F : P × R ⥤ C} [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]
    (hF : IsMarkedGrid E₁ E₂ F)
    (h₁ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
    {i i' : P} {j j' : R} (hi : i ≤ i') (hj : j ≤ j')
    {T : C} {a : T ⟶ F.obj (i, j')} {b : T ⟶ F.obj (i', j)}
    (sq : IsPullback a b
      (F.map ((homOfLE hi, 𝟙 j') : ((i, j') : P × R) ⟶ (i', j')))
      (F.map ((𝟙 i', homOfLE hj) : ((i', j) : P × R) ⟶ (i', j')))) :
    (E₁ ⊓ E₂) (sq.lift
      (F.map ((𝟙 i, homOfLE hj) : ((i, j) : P × R) ⟶ (i, j')))
      (F.map ((homOfLE hi, 𝟙 j) : ((i, j) : P × R) ⟶ (i', j)))
      (by rw [← F.map_comp, ← F.map_comp]; rfl)) := by
  constructor
  · apply (h₁ _ b (E₁.of_isPullback sq (hF.fst_mem hi j'))).mp
    rw [sq.lift_snd]
    exact hF.fst_mem hi j
  · apply (h₂ _ a (E₂.of_isPullback sq.flip (hF.snd_mem i' hj))).mp
    rw [sq.lift_fst]
    exact hF.snd_mem i hj

end TauCeti.IsMarkedGrid
