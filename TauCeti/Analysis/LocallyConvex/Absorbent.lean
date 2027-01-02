/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Basic

/-!
# Absorbent sets and finite families

An absorbent set of a space with a real scalar action has a positive dilate containing all members
of a given finite family (`Absorbent.exists_pos_forall_mem_smul`).
-/

public section

open scoped Pointwise

/-- A real absorbent set has a positive dilate containing every member of a finite family. -/
theorem Absorbent.exists_pos_forall_mem_smul {E α : Type*} [SMul ℝ E] [Finite α] {s : Set E}
    (hs : Absorbent ℝ s) (f : α → E) : ∃ t : ℝ, 0 < t ∧ ∀ a, f a ∈ t • s := by
  obtain ⟨t, ht, h⟩ := (hs.absorbs_finite (Set.finite_range f)).exists_pos
  exact ⟨t, ht, fun a ↦ h t (Real.norm_of_nonneg ht.le).ge ⟨a, rfl⟩⟩
