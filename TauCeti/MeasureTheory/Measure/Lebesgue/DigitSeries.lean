/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lebesgue measure of the set of values of a series with free digits

Let `ι` be a finite set of digits and `g : ℕ → ι → ℝ` a family of terms with `|g j i| ≤ u j` and
`∑ j, u j < ∞`. The Cantor set, the set of subsums of a series and the set of signed sums
`∑ j, ± c j` all have the form `{∑ j, g j (d j) | d : ℕ → ι}`. The sums with prescribed first `n`
digits lie in an interval of length `2 ∑ j, u (j + n)`, so the set of all sums is covered by
`(card ι) ^ n` intervals of that length (`TauCeti.volume_range_tsum_digit_le`). It is therefore
Lebesgue-null as soon as `(card ι) ^ n * ∑ j, u (j + n)` is arbitrarily small for suitable `n`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- Let the digits range over a finite type `ι`, and let the terms `g j i` of the `j`-th digit be
bounded by `u j` with `u` summable. For every `n`, the set of the sums `∑ j, g j (d j)` over all
digit sequences `d` has Lebesgue measure at most `(card ι) ^ n * (2 * ∑ j, u (j + n))`. -/
theorem volume_range_tsum_digit_le {ι : Type*} [Finite ι] {g : ℕ → ι → ℝ} {u : ℕ → ℝ}
    (hu : Summable u) (hg : ∀ j i, |g j i| ≤ u j) (n : ℕ) :
    volume (range fun d : ℕ → ι ↦ ∑' j, g j (d j)) ≤
      (Nat.card ι : ENNReal) ^ n * ENNReal.ofReal (2 * ∑' j, u (j + n)) := by
  have := Fintype.ofFinite ι
  -- The sums whose first `n` digits are `w` lie in the interval of radius `∑ j, u (j + n)`
  -- about the partial sum given by `w`.
  have hcover : (range fun d : ℕ → ι ↦ ∑' j, g j (d j)) ⊆
      ⋃ w : Fin n → ι, Metric.closedBall (∑ j : Fin n, g j (w j)) (∑' j, u (j + n)) := by
    rintro _ ⟨d, rfl⟩
    have hs : Summable fun j ↦ g j (d j) := .of_norm_bounded hu fun j ↦ hg j (d j)
    refine mem_iUnion.2 ⟨fun j ↦ d j, ?_⟩
    dsimp only
    rw [Metric.mem_closedBall, Real.dist_eq, ← hs.sum_add_tsum_nat_add n,
      Fin.sum_univ_eq_sum_range (fun j ↦ g j (d j)) n, add_sub_cancel_left]
    exact tsum_of_norm_bounded (f := fun j ↦ g (j + n) (d (j + n)))
      ((summable_nat_add_iff n).2 hu).hasSum fun j ↦ hg (j + n) (d (j + n))
  refine (measure_mono hcover).trans ((measure_iUnion_le _).trans ?_)
  simp [Real.volume_closedBall, Nat.card_eq_fintype_card]

end TauCeti
