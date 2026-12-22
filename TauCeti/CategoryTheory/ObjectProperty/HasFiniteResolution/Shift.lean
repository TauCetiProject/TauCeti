/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic

/-!
# Detecting resolution length by shifting

The length-zero case asks whether the object belongs to the class `P`.
For longer resolutions we transfer positive-degree tests to the first syzygy.
This argument works in any category with zero morphisms and a zero object.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- Suppose that among objects with a finite `P`-resolution, membership in `P` is
equivalent to passing all the positive-degree tests `Q`. Suppose also that for a
short exact sequence `0 ⟶ K ⟶ E ⟶ X ⟶ 0` with `P E` and a finite `P`-resolution
of `K`, the test in degree `i + 2` on `X` is equivalent to the test in degree
`i + 1` on `K`. Then a finitely resolved object admits a `P`-resolution of
length `n` iff it passes every test in degree greater than `n`. -/
theorem hasFiniteResolutionOfLength_iff_of_shift (P : ObjectProperty C)
    (Q : ℕ → ObjectProperty C)
    (base : ∀ X, P.hasFiniteResolution X → (P X ↔ ∀ i : ℕ, Q (i + 1) X))
    (shift : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₂ → P.hasFiniteResolution S.X₁ →
      ∀ i : ℕ, Q (i + 2) S.X₃ ↔ Q (i + 1) S.X₁)
    {X : C} (hX : P.hasFiniteResolution X) (n : ℕ) :
    P.hasFiniteResolutionOfLength n X ↔ ∀ i : ℕ, n < i → Q i X := by
  induction n generalizing X with
  | zero =>
    rw [← hasFiniteResolutionOfLength.property, base X hX]
    exact ⟨fun h ↦ fun | 0, h₀ => (Nat.lt_irrefl 0 h₀).elim | i + 1, _ => h i,
      fun h i ↦ h (i + 1) (Nat.succ_pos i)⟩
  | succ n ih =>
    constructor
    · intro h i hi
      cases h with
      | succ S _ hS h₂ h₁ =>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
        have hfin := hasFiniteResolutionOfLength.le_hasFiniteResolution _ h₁
        have hQ := (ih hfin).1 h₁
        exact (shift hS h₂ hfin k).2 (hQ _ (Nat.lt_of_succ_lt_succ hi))
    · have step {S : ShortComplex C} (hS : S.ShortExact) (h₂ : P S.X₂)
          (h₁ : P.hasFiniteResolution S.X₁) (h : ∀ i : ℕ, n + 1 < i → Q i S.X₃) :
          P.hasFiniteResolutionOfLength (n + 1) S.X₃ := by
        refine .succ S n hS h₂ ((ih h₁).2 fun i hi ↦ ?_)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
        exact (shift hS h₂ h₁ j).1 (h _ (Nat.succ_lt_succ hi))
      obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hX
      cases h with
      | zero X h =>
        -- The two split sequences for the identity let us pad a length-zero resolution.
        let S := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp)
        have hS : S.ShortExact :=
          ⟨⟨ShortComplex.HomologyData.ofIsColimitCokernelCofork S rfl _
            (cokernel.isColimitCoconeZeroCocone (𝟙 X)), isZero_zero C⟩⟩
        let T := ShortComplex.mk (0 : (0 : C) ⟶ X) (𝟙 X) (by simp)
        have hT : T.ShortExact :=
          ⟨⟨ShortComplex.HomologyData.ofIsLimitKernelFork T rfl _
            (kernel.isLimitConeZeroCone (𝟙 X)), isZero_zero C⟩⟩
        exact step hT h (hasFiniteResolution.of_shortExact hS h (hasFiniteResolution.le _ h))
      | succ S _ hS h₂ h₁ =>
        exact step hS h₂ (hasFiniteResolutionOfLength.le_hasFiniteResolution _ h₁)

end CategoryTheory.ObjectProperty
