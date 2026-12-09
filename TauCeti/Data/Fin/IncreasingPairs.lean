/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod

/-!
# Decomposing the increasing pairs of `Fin (m + 1)` and of a finset

The increasing pairs `i < j` of indices in `Fin (m + 1)` split in two ways into the image of the
increasing pairs of `Fin m` and the pairs through one index. Removing the index `0`, the remaining
pairs are the shifts `(i + 1, j + 1)`. Removing an index `j`, the pairs avoiding `j` are the images
under `j.succAbove`. These are the decompositions behind an expansion along the first row, or
along any row, of a function of the entries `i < j` of a matrix, such as the Pfaffian.

For a finset `s` of `k` elements of a linear order, the increasing pairs with both endpoints in `s`
are the images of the increasing pairs of `Fin k` under the increasing enumeration of `s`. This
restricts a function of the entries `i < j` of a matrix to a principal minor.

## Main results

* `Fin.filter_lt_eq_map_succEmb_union`: the pairs `i < j` in `Fin (m + 1)` are the pairs
  `(0, j + 1)` and the shifts of the pairs `i < j` in `Fin m`.
* `Fin.filter_lt_eq_map_succAboveEmb_union`: the pairs `i < j` in `Fin (m + 1)` are the images
  under `j.succAbove` of the pairs `i < j` in `Fin m` and the pairs having `j` as an endpoint.
* `Finset.mem_map_prodMap_orderEmbOfFin_iff`: the images of the pairs `i < j` in `Fin k` under
  the increasing enumeration of `s` are the pairs `a < b` with `a, b ∈ s`.
-/

public section

open Finset

namespace Fin

/-- The pairs `i < j` of indices in `Fin (m + 1)` are the pairs `(0, j + 1)` together with the
shifts of the pairs `i < j` in `Fin m`. -/
theorem filter_lt_eq_map_succEmb_union {m : ℕ} :
    ({p | p.1 < p.2} : Finset (Fin (m + 1) × Fin (m + 1))) =
      ({p | p.1 < p.2} : Finset (Fin m × Fin m)).map ((succEmb m).prodMap (succEmb m)) ∪
        (univ : Finset (Fin m)).map ((succEmb m).trans (Function.Embedding.sectR 0 _)) := by
  ext ⟨a, b⟩
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [succ_ne_zero, (succ_ne_zero _).symm]

/-- The pairs `i < j` of indices in `Fin (m + 1)` are the images under `j.succAbove` of the pairs
`i < j` in `Fin m`, together with the pairs having `j` as an endpoint. -/
theorem filter_lt_eq_map_succAboveEmb_union {m : ℕ} (j : Fin (m + 1)) :
    ({p | p.1 < p.2} : Finset (Fin (m + 1) × Fin (m + 1))) =
      ({p | p.1 < p.2} : Finset (Fin m × Fin m)).map (j.succAboveEmb.prodMap j.succAboveEmb) ∪
        ({p | p.1 < p.2 ∧ (j = p.1 ∨ j = p.2)} : Finset (Fin (m + 1) × Fin (m + 1))) := by
  ext ⟨a, b⟩
  simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, Prod.exists, Prod.mk.injEq,
    Function.Embedding.coe_prodMap, Prod.map, coe_succAboveEmb]
  constructor
  · intro hab
    by_cases h : j = a ∨ j = b
    · exact Or.inr ⟨hab, h⟩
    · rw [not_or] at h
      obtain ⟨a', rfl⟩ := exists_succAbove_eq (Ne.symm h.1)
      obtain ⟨b', rfl⟩ := exists_succAbove_eq (Ne.symm h.2)
      exact Or.inl ⟨a', b', succAbove_lt_succAbove_iff.1 hab, rfl, rfl⟩
  · rintro (⟨a', b', hab, rfl, rfl⟩ | ⟨hab, -⟩)
    exacts [succAbove_lt_succAbove_iff.2 hab, hab]

end Fin

namespace Finset

/-- **The increasing pairs of a finset.** The images of the pairs `i < j` in `Fin k` under the
increasing enumeration of a finset `s` of `k` elements of a linear order are the pairs `a < b`
with both endpoints in `s`. -/
theorem mem_map_prodMap_orderEmbOfFin_iff {α : Type*} [LinearOrder α] (s : Finset α) {k : ℕ}
    (h : s.card = k) {p : α × α} :
    p ∈ ({q | q.1 < q.2} : Finset (Fin k × Fin k)).map
        ((s.orderEmbOfFin h).toEmbedding.prodMap (s.orderEmbOfFin h).toEmbedding) ↔
      p.1 < p.2 ∧ p.1 ∈ s ∧ p.2 ∈ s := by
  constructor
  · rintro hp
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    simpa using hq
  · rintro ⟨hlt, h₁, h₂⟩
    obtain ⟨i, hi⟩ : p.1 ∈ Set.range (s.orderEmbOfFin h) := by simpa using h₁
    obtain ⟨j, hj⟩ : p.2 ∈ Set.range (s.orderEmbOfFin h) := by simpa using h₂
    refine mem_map.2 ⟨(i, j), ?_, ?_⟩
    · simpa [← hi, ← hj] using hlt
    · simp [hi, hj]

end Finset
