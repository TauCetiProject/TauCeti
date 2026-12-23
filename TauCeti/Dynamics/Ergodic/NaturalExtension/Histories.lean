/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Function.Iterate

/-!
# Backward histories of a map

A backward history, or backward orbit, of a map `T` is a sequence `x` with `T (x (n + 1)) = x n`
for every `n`: a point `x 0` with a choice of its past. The histories are the points of the natural
extension of `T`, and the unstable sets of a map that is not invertible depend on them. An
invertible map has one history of each point, given by the iterates of its inverse
(`TauCeti.mem_naturalExtensionHistories_iff_eq_iterate`).
-/

public section

namespace TauCeti

/-- The compatible backward histories of an endomorphism. -/
def naturalExtensionHistories {X : Type*} (T : X → X) : Set (ℕ → X) :=
  {x | ∀ n, T (x (n + 1)) = x n}

@[simp]
theorem mem_naturalExtensionHistories {X : Type*} {T : X → X} {x : ℕ → X} :
    x ∈ naturalExtensionHistories T ↔ ∀ n, T (x (n + 1)) = x n :=
  (Iff.rfl)

/-- A history of an invertible map is determined by its present: it consists of the iterates of the
inverse. -/
theorem mem_naturalExtensionHistories_iff_eq_iterate {X : Type*} {T g : X → X}
    (hl : Function.LeftInverse g T) (hr : Function.RightInverse g T) {x : ℕ → X} :
    x ∈ naturalExtensionHistories T ↔ x = fun n ↦ g^[n] (x 0) := by
  rw [mem_naturalExtensionHistories]
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h n ↦ ?_⟩
  · induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih, ← h n, hl]
  · rw [h]
    simp only [Function.iterate_succ_apply', hr _]

/-- For an invertible map, a property of some history of `y` is a property of the iterates of the
inverse at `y`. -/
theorem exists_mem_naturalExtensionHistories_iff {X : Type*} {T g : X → X}
    (hl : Function.LeftInverse g T) (hr : Function.RightInverse g T) {P : (ℕ → X) → Prop} {y : X} :
    (∃ x ∈ naturalExtensionHistories T, x 0 = y ∧ P x) ↔ P fun n ↦ g^[n] y := by
  refine ⟨?_, fun h ↦
    ⟨_, (mem_naturalExtensionHistories_iff_eq_iterate hl hr).2 rfl, rfl, h⟩⟩
  rintro ⟨x, hx, rfl, h⟩
  rwa [(mem_naturalExtensionHistories_iff_eq_iterate hl hr).1 hx] at h

end TauCeti
