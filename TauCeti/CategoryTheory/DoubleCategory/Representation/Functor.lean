/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Reduction
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Square

/-!
# Functoriality of boundary reduction

A represented implicit double functor commutes with reducing all four path boundaries
of a cell to their chosen generators. This supplies the cell-level naturality of
expansion after extraction, including empty and arbitrarily long boundaries.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 3.13.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

namespace ImplicitDoubleFunctor.PreservesHorizontalRepresentation

private theorem map_horizontalReduction {F : ImplicitDoubleFunctor D₁ D₂}
    {S₁ : D₁.HorizontalRepresentation} {S₂ : D₂.HorizontalRepresentation}
    (hF : F.PreservesHorizontalRepresentation S₁ S₂)
    {a b c d : O₁} {p : @Quiver.Path O₁ H₁ a b} {q : @Quiver.Path O₁ H₁ c d}
    {l : @Quiver.Path O₁ V₁ a c} {r : @Quiver.Path O₁ V₁ b d} (α : D₁.Cell p q l r) :
    F.map (D₁.changeBottom (S₁.repIso q)
      (D₁.changeTop (S₁.repIso p) α)) =
      (D₂.changeBottom (S₂.repIso (F.hMap q))
        (D₂.changeTop (S₂.repIso (F.hMap p)) (F.map α))).cast
          (by rw [F.hMap_toPath, hF.map_rep])
          (by rw [F.hMap_toPath, hF.map_rep]) rfl rfl := by
  rw [hF.map_changeBottom_repIso (F.hMap q) rfl,
    hF.map_changeTop_repIso (F.hMap p) rfl]
  simp only [Cell.cast_rfl, D₂.changeBottom_cast, Cell.cast_cast]

end ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace RepresentedImplicitDoubleFunctor

/-- Mapping a cell and reducing its boundaries commutes with reducing first and
mapping the resulting square. Only the representing generators need transport. -/
@[simp]
theorem mapSquare_reduceCellEquiv (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b c d : O₁} {p : @Quiver.Path O₁ H₁ a b} {q : @Quiver.Path O₁ H₁ c d}
    {l : @Quiver.Path O₁ V₁ a c} {r : @Quiver.Path O₁ V₁ b d} (α : D₁.Cell p q l r) :
    F.toImplicitDoubleFunctor.mapSquare (R₁.reduceCellEquiv p q l r α) =
      (R₂.reduceCellEquiv (F.hMap p) (F.hMap q) (F.vMap l) (F.vMap r) (F.map α)).cast
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.hGenerator_rep p).symm)
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.hGenerator_rep q).symm)
        (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _) (F.vGenerator_rep l).symm)
        (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _) (F.vGenerator_rep r).symm) := by
  rw [ImplicitDoubleFunctor.mapSquare_def, R₁.reduceCellEquiv_apply,
    R₂.reduceCellEquiv_apply]
  rw [F.horizontal.map_horizontalReduction]
  have hv := F.vertical.map_horizontalReduction (S₁ := R₁.vertical) (S₂ := R₂.vertical) α
  -- Transposition exchanges the horizontal reductions with left/right boundary changes.
  dsimp only [ImplicitDoubleFunctor.transpose, StrictDoubleFunctor.transpose,
    ImplicitDoubleCategory.Representation.transpose] at hv
  erw [← D₁.changeLeft_eq_transpose_changeTop,
    ← D₁.changeRight_eq_transpose_changeBottom,
    ← D₂.changeLeft_eq_transpose_changeTop,
    ← D₂.changeRight_eq_transpose_changeBottom,
    DoubleCategoryStruct.transpose_cast] at hv
  rw [hv]
  -- Unfold the transposed cell family in the cast before commuting boundary changes.
  erw [D₂.changeTop_cast, D₂.changeBottom_cast]
  apply eq_of_heq
  exact (Cell.cast_heq _ _ _ _ _).trans
    ((Cell.cast_heq _ _ _ _ _).trans
      ((Cell.cast_heq _ _ _ _ _).trans (Cell.cast_heq _ _ _ _ _).symm))

end RepresentedImplicitDoubleFunctor

end TauCeti
