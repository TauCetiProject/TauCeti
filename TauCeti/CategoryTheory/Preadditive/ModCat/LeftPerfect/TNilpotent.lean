/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bass
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.TNilpotent.Basic

/-!
# Detecting T-nilpotence by Bass modules

A left morphism ideal is T-nilpotent exactly when the Bass modules of its sequences vanish.
The vanishing criterion for a Bass module asks for a zero composite out of each stage.
-/

public section

open CategoryTheory Limits

namespace TauCeti.LeftMorphismIdeal

variable {C : Type*} [Category* C] [Preadditive C]

/-- T-nilpotence is equivalent to vanishing of the Bass module of every sequence in
the ideal. -/
theorem isTNilpotent_iff_isZero_bassModule {I : LeftMorphismIdeal C} :
    I.IsTNilpotent ↔
      ∀ (c : ℕ → C) (f : ∀ i, c i ⟶ c (i + 1)), (∀ i, f i ∈ I.hom (c i) (c (i + 1))) →
        IsZero (ModCat.bassModule c f) := by
  rw [isTNilpotent_iff]
  refine ⟨fun h c f hf ↦ (ModCat.isZero_bassModule_iff c f).2 ?_,
    fun h c f hf ↦ ?_⟩
  · intro i
    -- Apply the initial-composite condition to the tail starting at `i`.
    let g : ∀ k : ℕ, c (i + k) ⟶ c (i + (k + 1)) := fun k ↦ f (i + k)
    have htail (n : ℕ) : (Functor.ofSequence g).map (homOfLE (Nat.zero_le n)) =
        (Functor.ofSequence f).map (homOfLE (Nat.le_add_right i n)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← homOfLE_comp (Nat.zero_le n) (n.le_add_right 1), Functor.map_comp,
          ← homOfLE_comp (Nat.le_add_right i n) ((i + n).le_add_right 1), Functor.map_comp, ih]
        simp [g]
    obtain ⟨n, hn⟩ := h (fun k ↦ c (i + k)) g (fun k ↦ hf (i + k))
    exact ⟨i + n, Nat.le_add_right i n, htail n ▸ hn⟩
  · obtain ⟨j, _, hj⟩ := (ModCat.isZero_bassModule_iff c f).1 (h c f hf) 0
    exact ⟨j, hj⟩

end TauCeti.LeftMorphismIdeal
