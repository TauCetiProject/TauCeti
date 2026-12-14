/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic

/-!
# Detecting faithfulness on the simplex category

A functor out of the simplex category is faithful precisely when it distinguishes
the two vertices of the interval. The same criterion holds for the augmented simplex
category: morphisms involving the empty ordinal are already unique.

Vertices detect a difference between two monotone maps, and Mathlib's cuts
`SimplexCategory.toMk₁` separate any two distinct vertices. This reduces faithfulness
of simplex realization functors to a single pair of maps.
-/

public section

open CategoryTheory Simplicial SimplexCategory

namespace CategoryTheory.Functor

universe v u
variable {C : Type u} [Category.{v} C]

private theorem map_const_injective (F : SimplexCategory ⥤ C)
    (hF : F.map (δ (0 : Fin 2)) ≠ F.map (δ (1 : Fin 2))) (X : SimplexCategory) :
    Function.Injective (fun i ↦ F.map (SimplexCategory.const ⦋0⦌ X i)) := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hi : (toMk₁ j.castSucc).toOrderHom i = 0 :=
    toMk₁_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)
  have hj : (toMk₁ j.castSucc).toOrderHom j = 1 := toMk₁_of_le_castSucc _ _ le_rfl
  have h := congrArg (fun k ↦ k ≫ F.map (toMk₁ j.castSucc)) hij
  rw [← F.map_comp, ← F.map_comp, const_comp, const_comp, hi, hj] at h
  apply hF
  simpa only [δ_zero_eq_const, δ_one_eq_const] using h.symm

/-- A functor out of the simplex category is faithful if and only if it distinguishes
the two cofaces from the singleton to the interval. -/
theorem faithful_iff_map_δ_zero_ne_map_δ_one (F : SimplexCategory ⥤ C) :
    F.Faithful ↔ F.map (δ (0 : Fin 2)) ≠ F.map (δ (1 : Fin 2)) := by
  constructor
  · intro hF h
    have := F.map_injective h
    exact (by decide : δ (0 : Fin 2) ≠ δ (1 : Fin 2)) this
  · intro hF
    constructor
    intro X Y f g h
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    apply map_const_injective F hF Y
    simpa only [← F.map_comp, const_comp] using
      congrArg (fun k ↦ F.map (SimplexCategory.const ⦋0⦌ X i) ≫ k) h

/-- A functor out of the augmented simplex category is faithful if and only if
it distinguishes the two vertices of the nonempty interval. -/
theorem faithful_iff_map_augmented_δ_zero_ne_map_augmented_δ_one
    (F : AugmentedSimplexCategory ⥤ C) :
    F.Faithful ↔
      F.map (AugmentedSimplexCategory.inclusion.map (δ (0 : Fin 2))) ≠
        F.map (AugmentedSimplexCategory.inclusion.map (δ (1 : Fin 2))) := by
  constructor
  · intro hF h
    have h' := AugmentedSimplexCategory.inclusion.map_injective (F.map_injective h)
    exact (by decide : δ (0 : Fin 2) ≠ δ (1 : Fin 2)) h'
  · intro hF
    have : (AugmentedSimplexCategory.inclusion ⋙ F).Faithful :=
      (faithful_iff_map_δ_zero_ne_map_δ_one _).2 hF
    constructor
    intro X Y f g h
    cases X with
    | star => exact WithInitial.starInitial.hom_ext _ _
    | of X =>
      cases Y with
      | star => exact (f : PEmpty).elim
      | of Y => exact (AugmentedSimplexCategory.inclusion ⋙ F).map_injective h

end CategoryTheory.Functor
