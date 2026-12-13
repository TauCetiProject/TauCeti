/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.FreeGroup.Reduce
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

* `FreeGroup.norm_mk_singleton_mul`, `FreeGroup.exists_norm_mk_singleton_mul_eq`: left
  multiplication by a letter changes the norm by one, and decreases it for exactly one letter.
* `FreeGroup.card_filter_norm_mk_singleton`, `FreeGroup.card_filter_norm_mk_singleton_mul`: the
  number of letters `σ` for which `σ x` has a given norm.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3, p. 188.
-/

public section

open Finset

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- Multiplying on the left by a letter shortens the reduced word by one when the letter cancels
its first letter, and lengthens it by one otherwise. -/
theorem norm_mk_singleton_mul (a : α) (b : Bool) (x : FreeGroup α) :
    norm (mk [(a, b)] * x) =
      if x.toWord.head? = some (a, !b) then norm x - 1 else norm x + 1 := by
  rw [norm, toWord_mk_mul_eq]
  split_ifs <;> simp [norm]

/-- For `x ≠ 1`, left multiplication by the inverse `σ₀` of the first letter of `x` shortens the
reduced word, and left multiplication by any other letter lengthens it. -/
theorem exists_norm_mk_singleton_mul_eq {x : FreeGroup α} (hx : x ≠ 1) :
    ∃ σ₀ : α × Bool, ∀ σ, norm (mk [σ] * x) = if σ = σ₀ then norm x - 1 else norm x + 1 := by
  obtain ⟨h, t, ht⟩ : ∃ h t, x.toWord = h :: t :=
    List.exists_cons_of_ne_nil (mt toWord_eq_nil_iff.1 hx)
  refine ⟨(h.1, !h.2), fun ⟨a, b⟩ ↦ ?_⟩
  rw [norm_mk_singleton_mul, ht]
  congr 1
  simp only [List.head?_cons, Option.some.injEq, Prod.ext_iff]
  grind

/-- Every letter has norm `1`. -/
theorem norm_mk_singleton (σ : α × Bool) : norm (mk [σ]) = 1 := by
  simp [norm, toWord_mk]

variable [Fintype α]

/-- The sphere of radius `m` in the free group: the elements whose reduced word has length `m`. -/
def sphere (m : ℕ) : Finset (FreeGroup α) :=
  {x ∈ univ.image fun w : Fin m → α × Bool ↦ mk (List.ofFn w) | norm x = m}

theorem sphere_def (m : ℕ) : sphere (α := α) m =
    {x ∈ univ.image fun w : Fin m → α × Bool ↦ mk (List.ofFn w) | norm x = m} :=
  (rfl)

@[simp]
theorem mem_sphere {m : ℕ} {x : FreeGroup α} : x ∈ sphere m ↔ norm x = m := by
  simp only [sphere, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  have h' : x.toWord.length = m := h
  subst h'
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
