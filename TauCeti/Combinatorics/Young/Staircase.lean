/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Data.Fin.StrictAnti

/-!
# Adding a staircase to the first rows of a Young diagram

Lengthening the first `r` rows of a Young diagram by `r - 1, r - 2, …, 0` cells makes them pairwise
distinct, and leaves the later rows alone. The new row lengths are the beta-numbers
`YoungDiagram.betaNumber μ r i = μ.rowLen i + (r - 1 - i)`. There is no bound on the number
of rows of `μ`, so this is a map on all Young diagrams.

This is the standard passage between weakly and strictly decreasing rows: it is injective, its image
consists of the diagrams whose first `r` rows are strictly decreasing, and it adds
`(r - 1) + ⋯ + 1 + 0 = r.choose 2` cells.

## Main definitions

* `YoungDiagram.addStaircase`: the diagram with row lengths `μ.betaNumber r i`.

## Main results

* `YoungDiagram.addStaircase_zero`, `YoungDiagram.addStaircase_one`: for `r = 0` and `r = 1` no
  cells are added.
* `YoungDiagram.addStaircase_injective`: the staircase can be removed.
* `YoungDiagram.mem_range_addStaircase_iff`: the image is cut out by strict decrease of the first
  `r` rows.
* `YoungDiagram.card_addStaircase`: the number of cells grows by `r.choose 2`.
* `YoungDiagram.mem_addStaircase_bot`, `YoungDiagram.colLen_addStaircase_bot`: the cells and the
  column lengths of the staircase `(r - 1, …, 1, 0)` itself.
-/

public section

namespace YoungDiagram

variable {μ : YoungDiagram} {r : ℕ}

/-- The Young diagram obtained from `μ` by adding `r - 1 - i` cells to row `i` for every `i < r`. -/
def addStaircase (μ : YoungDiagram) (r : ℕ) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (max r (μ.colLen 0)) ↦ μ.betaNumber r i)
    ((μ.antitone_betaNumber r).comp_monotone Fin.val_strictMono.monotone)

/-- The rows of `μ.addStaircase r` are the beta-numbers of `μ` relative to `r`. -/
@[simp]
theorem rowLen_addStaircase (μ : YoungDiagram) (r i : ℕ) :
    (μ.addStaircase r).rowLen i = μ.betaNumber r i := by
  refine rowLen_ofRowLensFin_of_eq_zero_of_le _ (fun j hj ↦ ?_) i
  rw [betaNumber_def, rowLen_eq_zero_iff.mpr ((le_max_right _ _).trans hj)]
  omega

/-- Adding the empty staircase changes nothing. -/
@[simp]
theorem addStaircase_zero (μ : YoungDiagram) : μ.addStaircase 0 = μ :=
  rowLen_injective (funext fun i ↦ by simp [betaNumber_def])

/-- Adding the staircase with one row changes nothing, because that row has no cells. -/
@[simp]
theorem addStaircase_one (μ : YoungDiagram) : μ.addStaircase 1 = μ :=
  rowLen_injective (funext fun i ↦ by simp [betaNumber_def])

/-- The staircase `(r - 1, …, 1, 0)` consists of the cells `(i, j)` with `i + j + 1 < r`. -/
@[simp]
theorem mem_addStaircase_bot {i j : ℕ} :
    (i, j) ∈ (⊥ : YoungDiagram).addStaircase r ↔ i + j + 1 < r := by
  rw [mem_iff_lt_rowLen, rowLen_addStaircase, betaNumber_bot]
  omega

/-- The columns of the staircase `(r - 1, …, 1, 0)` have the same lengths as its rows. -/
@[simp]
theorem colLen_addStaircase_bot (r j : ℕ) :
    ((⊥ : YoungDiagram).addStaircase r).colLen j = r - 1 - j :=
  eq_of_forall_lt_iff fun i ↦ by
    rw [← mem_iff_lt_colLen, mem_addStaircase_bot]
    omega

/-- Adding the staircase `r - 1, …, 1, 0` adds `r.choose 2` cells. -/
@[simp]
theorem card_addStaircase (μ : YoungDiagram) (r : ℕ) :
    (μ.addStaircase r).card = μ.card + r.choose 2 := by
  rw [addStaircase, card_ofRowLensFin, Fin.sum_univ_eq_sum_range (μ.betaNumber r)]
  simp only [betaNumber_def]
  rw [Finset.sum_add_distrib, ← μ.card_eq_sum_range_rowLen (le_max_right _ _),
    ← Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left r (μ.colLen 0)))
      fun i _ hi ↦ by rw [Finset.mem_range] at hi; omega,
    Finset.sum_range_reflect (fun i ↦ i) r, Finset.sum_range_id, Nat.choose_two_right]

/-- Different diagrams stay different after adding the same staircase. -/
theorem addStaircase_injective (r : ℕ) : Function.Injective fun μ ↦ addStaircase μ r := by
  intro μ ν h
  refine rowLen_injective (funext fun i ↦ ?_)
  have := congrArg (fun ρ ↦ rowLen ρ i) h
  simpa [betaNumber_def] using this

/-- **The image of adding a staircase.** A diagram arises by adding a staircase to the first `r`
rows of a diagram exactly when its first `r` rows are strictly decreasing. -/
theorem mem_range_addStaircase_iff :
    (μ ∈ Set.range fun ν ↦ addStaircase ν r) ↔ StrictAntiOn μ.rowLen (Set.Iio r) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ν, rfl⟩
    simpa only [funext (rowLen_addStaircase ν r)] using ν.strictAntiOn_betaNumber r
  · have hstep (i : ℕ) (hi : i + 1 < r) : μ.rowLen (i + 1) < μ.rowLen i :=
      h (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hi) i.lt_succ_self
    -- The rows inside the staircase are long enough for it to be removed.
    have hle (i : ℕ) : r - 1 - i ≤ μ.rowLen i := by
      rcases lt_or_ge i r with hi | hi
      · have hη : StrictAnti fun j : Fin r ↦ μ.rowLen j := fun a b hab ↦ h a.isLt b.isLt hab
        exact (Nat.le_add_left _ _).trans
          (hη.add_sub_le_nat (i := ⟨i, hi⟩) (j := ⟨r - 1, by omega⟩) (Nat.le_sub_one_of_lt hi))
      · omega
    obtain ⟨ν, hν⟩ := exists_rowLen_eq (g := fun i ↦ μ.rowLen i - (r - 1 - i)) (n := μ.colLen 0)
      (antitone_nat_of_succ_le fun i ↦ by
        have := μ.rowLen_anti i (i + 1) i.le_succ
        by_cases hi : i + 1 < r
        · have := hstep i hi
          omega
        · omega)
      (by rw [rowLen_eq_zero_iff.mpr le_rfl, Nat.zero_sub])
    refine ⟨ν, rowLen_injective (funext fun i ↦ ?_)⟩
    rw [rowLen_addStaircase, betaNumber_def, hν]
    exact Nat.sub_add_cancel (hle i)

end YoungDiagram
