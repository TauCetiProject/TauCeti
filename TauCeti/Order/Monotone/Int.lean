/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lattice

/-!
# Induction on antitone integer functions

Every antitone function `μ` from a finite preorder to `ℤ` is a sum of antitone functions which have
values in some `{m, m + 1}`: split off the indicator function of the set where `μ` is larger than
its minimum, and repeat. For `Fin n` this writes a dominant coweight of `GL_n` as a sum of minuscule
ones.

## Main results

* `Antitone.induction_int`: induction on antitone integer functions on a finite preorder, from the
  functions with values in some `{m, m + 1}` by addition.
-/

public section

open Set

/-- **Induction on antitone integer functions.** Every antitone function from a finite preorder to
`ℤ` is a sum of antitone functions each of which has values in `{m, m + 1}` for some `m`. So a
property of antitone functions holds for all of them if it holds for these and is preserved by
addition. -/
@[elab_as_elim]
theorem Antitone.induction_int {ι : Type*} [Preorder ι] [Finite ι]
    {P : ∀ μ : ι → ℤ, Antitone μ → Prop}
    (step : ∀ μ hμ, (∃ m, ∀ i, μ i = m ∨ μ i = m + 1) → P μ hμ)
    (add : ∀ μ ν (hμ : Antitone μ) (hν : Antitone ν), P μ hμ → P ν hν →
      P (μ + ν) fun _ _ h ↦ Int.add_le_add (hμ h) (hν h))
    {μ : ι → ℤ} (hμ : Antitone μ) : P μ hμ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i j, μ i ≤ μ j + N := by
    obtain ⟨a, ha⟩ := (finite_range μ).bddAbove
    obtain ⟨b, hb⟩ := (finite_range μ).bddBelow
    refine ⟨(a - b).toNat, fun i j ↦ ?_⟩
    have := ha ⟨i, rfl⟩
    have := hb ⟨j, rfl⟩
    omega
  rcases isEmpty_or_nonempty ι with h | h
  · exact step μ hμ ⟨0, h.elim⟩
  induction N generalizing μ with
  | zero =>
    obtain ⟨j⟩ := h
    exact step μ hμ ⟨μ j, fun i ↦
      .inl (le_antisymm (by simpa using hN i j) (by simpa using hN j i))⟩
  | succ N ih =>
    obtain ⟨j, hj⟩ := Finite.exists_min μ
    -- Split off the indicator of the entries above the minimum.
    have h₁ : Antitone fun i ↦ if μ j < μ i then (1 : ℤ) else 0 := fun a b hab ↦ by
      have := hμ hab
      dsimp only
      split_ifs <;> omega
    have h₂ : Antitone fun i ↦ max (μ j) (μ i - 1) := fun a b hab ↦ by
      have := hμ hab
      dsimp only
      omega
    have h : μ = (fun i ↦ if μ j < μ i then 1 else 0) + fun i ↦ max (μ j) (μ i - 1) := by
      ext i
      have := hj i
      simp only [Pi.add_apply]
      split_ifs <;> omega
    have := add _ _ h₁ h₂ (step _ h₁ ⟨0, fun i ↦ by split_ifs <;> simp⟩) (ih h₂ fun a b ↦ by
      have := hN a j
      have := hj b
      omega)
    simpa only [← h] using this
