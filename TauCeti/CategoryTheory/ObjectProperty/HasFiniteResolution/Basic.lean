/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic

/-!
# Finite resolutions and directed families of object properties

A resolution involves only finitely many objects. If a directed family covers the
resolving objects, one member suffices for the entire resolution.
-/

public section

universe v u

namespace CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength

open Limits

/-- If a directed family of object properties `Q` covers `P`, then an object with a
`P`-resolution of length `n` has a `Q i`-resolution of the same length for some `i`. -/
theorem exists_of_directed {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {ι : Type*} {P : ObjectProperty C} {Q : ι → ObjectProperty C}
    {n : ℕ} {M : C} (h : P.hasFiniteResolutionOfLength n M)
    (hQ : Directed (· ≤ ·) Q) (hPQ : ∀ X, P X → ∃ i, Q i X) :
    ∃ i, (Q i).hasFiniteResolutionOfLength n M := by
  induction h with
  | zero X hX =>
    obtain ⟨i, hi⟩ := hPQ X hX
    exact ⟨i, .zero X hi⟩
  | succ S n hS h₂ _ ih =>
    obtain ⟨i, hi⟩ := hPQ S.X₂ h₂
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hik, hjk⟩ := hQ i j
    exact ⟨k, .succ S n hS (hik _ hi) (monotone hjk _ hj)⟩

end CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength
