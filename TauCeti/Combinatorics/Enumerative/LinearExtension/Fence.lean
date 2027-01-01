/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent.Alternating
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic
public import TauCeti.Combinatorics.Enumerative.Zigzag
public import TauCeti.Order.Fence
import TauCeti.Combinatorics.Enumerative.Descent.Andre

/-!
# Linear extensions of a fence

A linear extension of the fence `x₀ < x₁ > x₂ < ⋯` with `n` elements gives each element a place in
`Fin n`. Reading off the places of `x₀, x₁, …, x_{n-1}` gives a permutation `σ` of `Fin n` with
`σ 0 < σ 1 > σ 2 < ⋯`, a reverse alternating permutation, and every reverse alternating permutation
arises once. By André's theorem the fence therefore has `E_n` linear extensions, where `E_n` is the
Euler zigzag number.

## Main definitions

* `TauCeti.Fence.linExtEquiv`: the linear extensions of the fence with `n` elements are the reverse
  alternating permutations of `Fin n`.

## Main results

* `Function.Injective.strictMono_comp_fence_toFin_iff`: a word with distinct letters is strictly
  monotone on the fence exactly when it is reverse alternating.
* `TauCeti.Fence.monotone_iff_isReverseAlternating`: an injective map from the fence to a linear
  order is monotone exactly when it is reverse alternating along `x₀, x₁, …, x_{n-1}`.
* `TauCeti.Fence.natCard_linExt`, `TauCeti.Fence.card_linExt`: the fence with `n` elements has `E_n`
  linear extensions.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Example 4.3.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.1.
-/

public section

open Equiv

namespace TauCeti

namespace Fence

variable {n : ℕ}

/-- A word with distinct letters in a linear order, read as a map out of the fence, is strictly
monotone exactly when it is reverse alternating. -/
theorem _root_.Function.Injective.strictMono_comp_fence_toFin_iff {L : Type*} [LinearOrder L]
    {u : Fin n → L} (hu : Function.Injective u) :
    StrictMono (u ∘ toFin) ↔ IsReverseAlternating u := by
  rw [strictMono_iff, isReverseAlternating_iff]
  refine forall₂_congr fun i h ↦ ?_
  have hne : u ⟨i, by omega⟩ ≠ u ⟨i + 1, h⟩ := hu.ne (by simp)
  rcases Nat.even_or_odd i with hi | hi
  · simp [hi, Nat.not_odd_iff_even.2 hi, hne.le_iff_lt]
  · simp [hi, Nat.not_even_iff_odd.2 hi]

/-- An injective map from the fence to a linear order is monotone exactly when, read along
`x₀, x₁, …, x_{n-1}`, it is reverse alternating: `f x₀ < f x₁ > f x₂ < ⋯`. -/
theorem monotone_iff_isReverseAlternating {L : Type*} [LinearOrder L] {f : Fence n → L}
    (hf : Function.Injective f) : Monotone f ↔ IsReverseAlternating (f ∘ equivFin.symm) := by
  have h : (f ∘ equivFin.symm) ∘ toFin = f := by ext; simp
  rw [← (hf.comp equivFin.symm.injective).strictMono_comp_fence_toFin_iff, h]
  exact ⟨fun h ↦ h.strictMono_of_injective hf, StrictMono.monotone⟩

/-- **The linear extensions of a fence are the reverse alternating permutations**: a linear
extension `w` of the fence `x₀ < x₁ > x₂ < ⋯` corresponds to the permutation that sends `i` to the
place of `xᵢ` in `w`. -/
def linExtEquiv (n : ℕ) :
    LinExt (Fence n) n ≃ {σ : Perm (Fin n) // IsReverseAlternating σ} :=
  ((symmEquiv _ _).trans (equivFin.equivCongr (.refl _))).subtypeEquiv fun w ↦ by
    rw [← (Equiv.injective _).strictMono_comp_fence_toFin_iff]
    simp [Function.comp_def]

/-- The permutation of a linear extension `w` of the fence sends `i` to the place of `xᵢ` in `w`. -/
@[simp]
theorem val_linExtEquiv_apply (w : LinExt (Fence n) n) (i : Fin n) :
    (linExtEquiv n w).val i = w.val.symm ⟨i⟩ := by
  simp [linExtEquiv]

/-- The linear extension of a reverse alternating permutation `σ` lists the element at position
`σ⁻¹ a` of the fence at place `a`. -/
@[simp]
theorem val_linExtEquiv_symm_apply (σ : {σ : Perm (Fin n) // IsReverseAlternating σ}) (a : Fin n) :
    ((linExtEquiv n).symm σ).val a = ⟨σ.val.symm a⟩ := by
  simp [linExtEquiv, symm_apply_eq]

/-- In the linear extension of a reverse alternating permutation `σ`, the element `xᵢ` of the fence
has place `σ i`. -/
@[simp]
theorem symm_val_linExtEquiv_symm_apply (σ : {σ : Perm (Fin n) // IsReverseAlternating σ})
    (i : Fin n) : ((linExtEquiv n).symm σ).val.symm ⟨i⟩ = σ.val i := by
  rw [← val_linExtEquiv_apply, apply_symm_apply]

/-- **The fence with `n` elements has `E_n` linear extensions**, where `E_n` is the Euler zigzag
number. -/
-- High priority: the order of the fence is decidable, so `Nat.card_eq_fintype_card` also applies to
-- the left-hand side.
@[simp high]
theorem natCard_linExt (n : ℕ) : Nat.card (LinExt (Fence n) n) = zigzag n := by
  rw [Nat.card_congr (linExtEquiv n), Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_filter_isReverseAlternating_eq_zigzag]

/-- The fence with `n` elements has `E_n` linear extensions, stated with `Fintype.card`. -/
@[simp]
theorem card_linExt (n : ℕ) : Fintype.card (LinExt (Fence n) n) = zigzag n := by
  rw [← Nat.card_eq_fintype_card, natCard_linExt]

end Fence

end TauCeti
