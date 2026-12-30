/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Factoring maps to `ℕ` through initial segments

A map from a finite type to `ℕ` is bounded, so it takes its values in some initial segment `Fin n`.
This passes from finitely many labels in `ℕ` to labels in a finite window.

## Main results

* `Fin.exists_val_comp_eq`: a map from a finite type to `ℕ` factors through `Fin.val : Fin n → ℕ`
  for some `n`.
* `Function.Injective.exists_embedding_val_comp_eq`: an injective map factors through an embedding
  into `Fin n`.
-/

public section

/-- A map from a finite type to `ℕ` factors through an initial segment `Fin n`. -/
theorem Fin.exists_val_comp_eq {ι : Type*} [Finite ι] (f : ι → ℕ) :
    ∃ (n : ℕ) (g : ι → Fin n), Fin.val ∘ g = f := by
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  exact ⟨b + 1, fun i => ⟨f i, Nat.lt_succ_of_le (hb ⟨i, rfl⟩)⟩, rfl⟩

/-- An injective map from a finite type to `ℕ` factors through an embedding into an initial segment
`Fin n`. -/
theorem Function.Injective.exists_embedding_val_comp_eq {ι : Type*} [Finite ι] {f : ι → ℕ}
    (hf : Function.Injective f) : ∃ (n : ℕ) (g : ι ↪ Fin n), Fin.val ∘ g = f := by
  obtain ⟨n, g, rfl⟩ := Fin.exists_val_comp_eq f
  exact ⟨n, ⟨g, hf.of_comp⟩, rfl⟩
