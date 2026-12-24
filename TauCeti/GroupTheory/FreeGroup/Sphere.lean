/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Vector
public import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Spheres in a free group

For a finite type `α`, the sphere `FreeGroup.sphere m` is the finite set of elements of
`FreeGroup α` whose reduced word has length `m`, that is, of word length `FreeGroup.norm g = m`
for the free generators. These are the spheres about `1` in the Cayley graph of `FreeGroup α`,
the `2 |α|`-regular tree.

The basic step of every computation with them is the effect of left multiplication by a letter
`x : α × Bool` (the element `mk [x]`): it shortens `g` by one when the reduced word of `g` starts
with the inverse letter `(x.1, !x.2)`, and lengthens it by one otherwise
(`FreeGroup.norm_mk_singleton_mul`). A nontrivial element starts with exactly one letter, so
exactly one of the `2 |α|` letters shortens it, and none shortens `1`
(`FreeGroup.card_filter_head?_toWord_eq`, in `TauCeti.GroupTheory.FreeGroup.StartsWith`).
Counting the letters that carry `g` into a given sphere gives the three-term recursion of the
sphere sums in the group algebra of the free group.

## Main definitions

* `FreeGroup.sphere m`: the elements of `FreeGroup α` of word length `m`.

## Main results

* `FreeGroup.mem_sphere`: `g ∈ sphere m ↔ norm g = m`.
* `FreeGroup.sphere_one`: the sphere of radius one consists of the `2 |α|` letters `mk [x]`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3 (the spheres of the regular tree and the recursion (6.21)).
-/

public section

open Finset

namespace FreeGroup

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The sphere of radius `m` in the free group on a finite type: the finite set of elements whose
reduced word has length `m`. -/
def sphere (m : ℕ) : Finset (FreeGroup α) :=
  {g ∈ (univ : Finset (List.Vector (α × Bool) m)).image (fun v ↦ mk v.toList) | norm g = m}

/-- An element lies in the sphere of radius `m` exactly when its word length is `m`. -/
@[simp]
theorem mem_sphere {m : ℕ} {g : FreeGroup α} : g ∈ sphere m ↔ norm g = m := by
  simp only [sphere, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact ⟨⟨g.toWord, rfl⟩, mk_toWord⟩

/-- The sphere of radius zero is `{1}`. -/
@[simp]
theorem sphere_zero : sphere 0 = ({1} : Finset (FreeGroup α)) := by
  ext
  simp

/-- The sphere of radius one consists of the `2 |α|` letters `mk [x]`, that is, the free
generators and their inverses. -/
theorem sphere_one : sphere 1 = univ.map ⟨fun x : α × Bool ↦ mk [x], mk_singleton_injective⟩ := by
  ext g
  simp only [mem_sphere, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · intro hg
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hg
    exact ⟨x, by rw [← hx, mk_toWord]⟩
  · rintro ⟨x, rfl⟩
    exact norm_mk_singleton x

/-- The sphere of radius one has `2 |α|` elements. -/
theorem card_sphere_one : #(sphere 1 : Finset (FreeGroup α)) = 2 * Fintype.card α := by
  rw [sphere_one, card_map, card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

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
