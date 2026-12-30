/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Nilpotent
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Indecomposability of the regular module of a locally finite p-group algebra

An idempotent augments to an idempotent of the coefficient ring. If that ring has only
trivial idempotents, either the original idempotent or its complement has augmentation zero.
In exponential characteristic `p` this makes it nilpotent, so it vanishes.
-/

public section

open MonoidAlgebra TauCeti

/-- For a locally finite `p`-group in exponential characteristic `p`, indecomposability of the left
regular module passes from the coefficient ring to the group algebra. -/
theorem IsPGroup.isIndecomposableModule_monoidAlgebra {R P : Type*} [Ring R] {p : ℕ}
    [ExpChar R p] [Group P] [Group.IsLocallyFinite P] (hP : IsPGroup p P)
    (hR : IsIndecomposableModule R R) :
    IsIndecomposableModule (MonoidAlgebra R P) (MonoidAlgebra R P) := by
  obtain ⟨h, hidem⟩ := (isIndecomposableModule_self_iff R).mp hR
  refine (isIndecomposableModule_self_iff _).mpr ⟨inferInstance, fun e he ↦ ?_⟩
  rcases hidem _ (he.map (augmentation R P)) with hε | hε
  · exact Or.inl (he.eq_zero_of_isNilpotent (hP.isNilpotent_of_augmentation_eq_zero hε))
  · refine Or.inr (sub_eq_zero.mp (he.one_sub.eq_zero_of_isNilpotent
      (hP.isNilpotent_of_augmentation_eq_zero ?_))).symm
    rw [map_sub, map_one, hε, sub_self]
