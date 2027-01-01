/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
import TauCeti.Algebra.Homology.ShortComplex.Exact

/-!
# Finite resolutions of zero objects and resolutions over directed families

A nonempty class resolves a zero object in one step, even if it does not contain zero.

A resolution involves only finitely many objects. If a directed family covers the
resolving objects, one member suffices for the entire resolution.
-/

public section

universe v u

namespace CategoryTheory.ObjectProperty

open Limits

/-- Any nonempty class resolves a zero object in one step by the identity of
an object in the class. The zero object itself need not belong to the class. -/
theorem hasFiniteResolutionOfLength_one_of_isZero {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] (P : ObjectProperty C) [P.Nonempty] {X : C} (hX : IsZero X) :
    P.hasFiniteResolutionOfLength 1 X := by
  obtain ⟨Y, hY⟩ := P.exists_prop_of_nonempty
  let S := ShortComplex.mk (𝟙 Y) (0 : Y ⟶ X) (by simp)
  refine .succ S 0 ?_ hY (.zero Y hY)
  refine .mk' ?_ (inferInstanceAs (Mono (𝟙 Y))) (hX.epi S.g)
  have := hX.hasZeroObject
  have : Epi S.f := inferInstanceAs (Epi (𝟙 Y))
  exact S.exact_of_epi_f

namespace hasFiniteResolutionOfLength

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

end hasFiniteResolutionOfLength

end CategoryTheory.ObjectProperty
