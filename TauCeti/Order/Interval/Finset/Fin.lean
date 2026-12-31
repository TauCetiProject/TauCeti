/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Data.Finset.Basic

/-!
# Finsets inside intervals of `Fin (n + 1)` and `Fin.castSucc`

Mathlib computes the images of the intervals of `Fin n` under `Fin.castSucc`. This file records the
consequences for finsets contained in such intervals, and that no element lies above `Fin.last n`.

## Main results

* `Fin.Ioi_last`: the interval above the last element is empty.
* `Fin.finsetImage_castSucc_subset_Ioo_last_iff`, `Fin.map_castSuccEmb_subset_Ioo_last_iff`: the
  image of `s` lies strictly between `i.castSucc` and the last element exactly when `s` lies above
  `i`.
* `Fin.exists_finsetImage_castSucc_eq_of_subset_Ioo`: an endpoint `i ≤ j.castSucc` and a finset
  inside `Ioo i j.castSucc` come from `Fin n`.
* `Fin.card_finsetImage_finsetImage_castSucc`,
  `Fin.finsetImage_finsetImage_castSucc_subset_Ioo_last_iff`: for the extension of a map
  `Fin m → Fin n` by the last element, the images of finsets of the first `m` elements.
-/

public section

open Finset

namespace Fin

variable {n : ℕ}

/-- No element of `Fin (n + 1)` lies above the last one. -/
@[simp]
theorem Ioi_last (n : ℕ) : Ioi (last n) = ∅ := by
  rw [← top_eq_last, Ioi_top]

/-- The image of a finset under `Fin.castSucc` lies strictly between `i.castSucc` and the last
element exactly when the finset lies above `i`. -/
@[simp]
theorem finsetImage_castSucc_subset_Ioo_last_iff {i : Fin n} {s : Finset (Fin n)} :
    s.image castSucc ⊆ Ioo i.castSucc (last n) ↔ s ⊆ Ioi i := by
  rw [← finsetImage_castSucc_Ioi, image_subset_image_iff (castSucc_injective n)]

/-- The image of a finset under `Fin.castSuccEmb` lies strictly between `i.castSucc` and the last
element exactly when the finset lies above `i`. -/
@[simp]
theorem map_castSuccEmb_subset_Ioo_last_iff {i : Fin n} {s : Finset (Fin n)} :
    s.map castSuccEmb ⊆ Ioo i.castSucc (last n) ↔ s ⊆ Ioi i := by
  rw [← map_castSuccEmb_Ioi, map_subset_map]

/-- An element `i ≤ j.castSucc` of `Fin (n + 1)` and a finset strictly between `i` and `j.castSucc`
are the images under `Fin.castSucc` of an element `i' ≤ j` of `Fin n` and of a finset strictly
between `i'` and `j`. -/
theorem exists_finsetImage_castSucc_eq_of_subset_Ioo {i : Fin (n + 1)} {j : Fin n}
    {s : Finset (Fin (n + 1))} (hij : i ≤ j.castSucc) (hs : s ⊆ Ioo i j.castSucc) :
    ∃ (i' : Fin n) (s' : Finset (Fin n)),
      i'.castSucc = i ∧ s'.image castSucc = s ∧ i' ≤ j ∧ s' ⊆ Ioo i' j := by
  obtain ⟨i', j', s', hi, hj, hs', hij', hsub⟩ :=
    strictMono_castSucc.exists_image_eq_of_subset_Ioo hij hs
      (exists_castSucc_eq.2 (hij.trans_lt (castSucc_lt_last j)).ne) ⟨j, rfl⟩
      fun t ht ↦ exists_castSucc_eq.2 ((mem_Ioo.1 (hs ht)).2.trans (castSucc_lt_last j)).ne
  obtain rfl := castSucc_injective n hj
  exact ⟨i', s', hi, hs', hij', hsub⟩

section Extension

variable {m : ℕ} {α : Fin m → Fin n} {α' : Fin (m + 1) → Fin (n + 1)}

/-- If `α'` extends `α` along `Fin.castSucc`, the image under `α'` of a finset of the first `m`
elements has as many elements as its image under `α`. -/
theorem card_finsetImage_finsetImage_castSucc (h : ∀ i, α' i.castSucc = (α i).castSucc)
    (s : Finset (Fin m)) :
    #((s.image castSucc).image α') = #(s.image α) := by
  rw [image_comm h, card_image_of_injective _ (castSucc_injective n)]

/-- If `α'` extends `α` by the last element, the image under `α'` of a finset of the first `m`
elements lies strictly between the values of `α'` at `i.castSucc` and at the last element exactly
when the image under `α` lies above `α i`. -/
theorem finsetImage_finsetImage_castSucc_subset_Ioo_last_iff
    (h : ∀ i, α' i.castSucc = (α i).castSucc) (hlast : α' (last m) = last n) {i : Fin m}
    {s : Finset (Fin m)} :
    (s.image castSucc).image α' ⊆ Ioo (α' i.castSucc) (α' (last m)) ↔ s.image α ⊆ Ioi (α i) := by
  rw [image_comm h, h, hlast, finsetImage_castSucc_subset_Ioo_last_iff]

end Extension

end Fin
