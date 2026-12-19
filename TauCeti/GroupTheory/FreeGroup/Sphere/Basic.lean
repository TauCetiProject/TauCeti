/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import TauCeti.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.List.OfFn

/-!
# Spheres in free groups and left multiplication by a letter

The norm `FreeGroup.norm x` of an element of a free group is the length of its reduced word.
Multiplying on the left by a letter `σ = (a, b)` either cancels the first letter of the reduced
word, when that letter is the inverse `(a, !b)`, or prepends `σ`
(`FreeGroup.norm_mk_singleton_mul`). Hence for `x ≠ 1` exactly one letter shortens `x` and the
other `2 |α| - 1` letters lengthen it (`FreeGroup.card_filter_norm_mk_singleton_mul`), while every
letter has norm `1`.

Over a finite alphabet the sphere `FreeGroup.sphere m` of the elements of norm `m` is a finite set.
These are the counts behind the recursion for the sphere sums in the group algebra, the
`2|α|`-regular tree seen from its root.

## Main definitions

* `FreeGroup.sphere m`: the finite set of elements of norm `m`.

## Main results

* `FreeGroup.mem_sphere`: membership in the sphere of radius `m` is having norm `m`.
* `FreeGroup.card_filter_norm_mk_singleton`, `FreeGroup.card_filter_norm_mk_singleton_mul`: the
  number of letters `σ` for which `σ x` has a given norm.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3, p. 188.
-/

public section

open Finset

namespace FreeGroup

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The sphere of radius `m` in the free group: the elements whose reduced word has length `m`. -/
def sphere (m : ℕ) : Finset (FreeGroup α) :=
  {x ∈ univ.image fun w : Fin m → α × Bool ↦ mk (List.ofFn w) | norm x = m}

/-- Unfolds `FreeGroup.sphere`. -/
theorem sphere_def (m : ℕ) : sphere (α := α) m =
    {x ∈ univ.image fun w : Fin m → α × Bool ↦ mk (List.ofFn w) | norm x = m} :=
  (rfl)

/-- Membership in the sphere of radius `m` is having norm `m`. -/
@[simp]
theorem mem_sphere {m : ℕ} {x : FreeGroup α} : x ∈ sphere m ↔ norm x = m := by
  simp only [sphere, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rw [norm] at h
  subst h
  exact ⟨x.toWord.get, by rw [List.ofFn_get, mk_toWord]⟩

/-- For `x ≠ 1`, one letter `σ` gives `σ x` of norm `norm x - 1` and the other `2 |α| - 1` letters
give norm `norm x + 1`. -/
theorem card_filter_norm_mk_singleton_mul {x : FreeGroup α} (hx : x ≠ 1) (m : ℕ) :
    #{σ : α × Bool | norm (mk [σ] * x) = m} =
      (if m + 1 = norm x then 1 else 0) +
        (if m = norm x + 1 then 2 * Fintype.card α - 1 else 0) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_norm_mk_singleton_mul_eq hx
  have hn : norm x ≠ 0 := mt norm_eq_zero.1 hx
  simp_rw [hσ₀]
  by_cases h₁ : m + 1 = norm x
  · have h₂ : ¬ m = norm x + 1 := by omega
    simp only [h₁, h₂, ↓reduceIte, add_zero, card_eq_one]
    refine ⟨σ₀, ?_⟩
    ext σ
    by_cases h : σ = σ₀ <;> simp [h] <;> omega
  · by_cases h₂ : m = norm x + 1
    · rw [ite_eq_right h₁, ite_eq_left h₂, zero_add]
      rw [filter_congr (q := (· ≠ σ₀)) fun σ _ ↦ by by_cases h : σ = σ₀ <;> simp [h] <;> omega,
        filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod,
        Fintype.card_bool, mul_comm]
    · rw [ite_eq_right h₁, ite_eq_right h₂, card_eq_zero, filter_eq_empty_iff]
      intro σ _
      split_ifs <;> omega

/-- All `2 |α|` letters have norm `1`. -/
theorem card_filter_norm_mk_singleton (m : ℕ) :
    #{σ : α × Bool | norm (mk [σ]) = m} = if m = 1 then 2 * Fintype.card α else 0 := by
  simp_rw [norm_mk_singleton]
  split_ifs with hm
  · simp [hm, Fintype.card_prod, mul_comm]
  · simp [Ne.symm hm]

end FreeGroup
