/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Fin

/-!
# Finsets inside intervals of `Fin (n + 1)` and `Fin.castSucc`

Mathlib computes the images of the intervals of `Fin n` under `Fin.castSucc`. This file records the
consequences for finsets contained in such intervals.

## Main results

* `Fin.image_castSucc_subset_Ioo_last_iff`, `Fin.map_castSuccEmb_subset_Ioo_last_iff`: the image of
  `s` lies strictly between `i.castSucc` and the last element exactly when `s` lies above `i`.
* `Fin.exists_image_castSucc_eq_of_subset_Ioo`: an endpoint `i ≤ j.castSucc` and a finset inside
  `Ioo i j.castSucc` come from `Fin n`.
-/

public section

open Finset

namespace Fin

variable {n : ℕ}

/-- The image of a finset under `Fin.castSucc` lies strictly between `i.castSucc` and the last
element exactly when the finset lies above `i`. -/
theorem image_castSucc_subset_Ioo_last_iff {i : Fin n} {s : Finset (Fin n)} :
    s.image castSucc ⊆ Ioo i.castSucc (last n) ↔ s ⊆ Ioi i := by
  rw [← finsetImage_castSucc_Ioi, image_subset_image_iff (castSucc_injective n)]

/-- The image of a finset under `Fin.castSuccEmb` lies strictly between `i.castSucc` and the last
element exactly when the finset lies above `i`. -/
theorem map_castSuccEmb_subset_Ioo_last_iff {i : Fin n} {s : Finset (Fin n)} :
    s.map castSuccEmb ⊆ Ioo i.castSucc (last n) ↔ s ⊆ Ioi i := by
  rw [← map_castSuccEmb_Ioi, map_subset_map]

/-- An element `i ≤ j.castSucc` of `Fin (n + 1)` and a finset strictly between `i` and `j.castSucc`
are the images under `Fin.castSucc` of an element `i' ≤ j` of `Fin n` and of a finset strictly
between `i'` and `j`. -/
theorem exists_image_castSucc_eq_of_subset_Ioo {i : Fin (n + 1)} {j : Fin n}
    {s : Finset (Fin (n + 1))} (hij : i ≤ j.castSucc) (hs : s ⊆ Ioo i j.castSucc) :
    ∃ (i' : Fin n) (s' : Finset (Fin n)),
      i'.castSucc = i ∧ s'.image castSucc = s ∧ i' ≤ j ∧ s' ⊆ Ioo i' j := by
  obtain ⟨i', rfl⟩ := exists_castSucc_eq.2 (hij.trans_lt (castSucc_lt_last j)).ne
  rw [← finsetImage_castSucc_Ioo] at hs
  obtain ⟨s', hs', rfl⟩ := subset_image_iff.1 hs
  exact ⟨i', s', rfl, rfl, castSucc_le_castSucc_iff.1 hij, hs'⟩

end Fin
