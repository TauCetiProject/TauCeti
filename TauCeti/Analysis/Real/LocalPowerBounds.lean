/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Small steps under a local power bound

Let `η : ℝ → ℝ` satisfy `η h ≤ C * h ^ r` for `0 < h ≤ B`, where `B > 0`. This file shows that
`η h` is below a positive threshold for all sufficiently small positive `h`. The constant `C`
can have any sign, and `η` can be negative.

## Main results

* `TauCeti.exists_pos_forall_le_of_le_mul_pow`: for `r ≠ 0` and a threshold `tol > 0`, there is
  `δ > 0` with `η h ≤ tol` for `0 < h ≤ δ`.
* `TauCeti.exists_pos_forall_le_mul_of_le_mul_pow`: for `2 ≤ r` and `tol > 0`, there is `δ > 0`
  with `η h ≤ tol * h` for `0 < h ≤ δ`.
-/

public section

namespace TauCeti

variable {η : ℝ → ℝ} {B C tol : ℝ} {r : ℕ}

/-- If `η h ≤ C * h ^ r` with `r ≠ 0` for `0 < h ≤ B`, where `B > 0`, then for each `tol > 0`
there is `δ > 0` such that `η h ≤ tol` for `0 < h ≤ δ`. -/
theorem exists_pos_forall_le_of_le_mul_pow (hr : r ≠ 0) (hB : 0 < B) (htol : 0 < tol)
    (hη : ∀ h, 0 < h → h ≤ B → η h ≤ C * h ^ r) :
    ∃ δ, 0 < δ ∧ ∀ h, 0 < h → h ≤ δ → η h ≤ tol := by
  rcases le_or_gt C 0 with hC | hC
  · -- For `C ≤ 0` the bound is nonpositive, so `δ = B` works.
    refine ⟨B, hB, fun h hh hhB => (hη h hh hhB).trans ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hC (by positivity)).trans htol.le
  · refine ⟨min B (min 1 (tol / C)), by positivity, fun h hh hhδ =>
      (hη h hh (hhδ.trans (min_le_left _ _))).trans ?_⟩
    have hh1 : h ≤ min 1 (tol / C) := hhδ.trans (min_le_right _ _)
    calc C * h ^ r ≤ C * h := by
          gcongr
          exact pow_le_of_le_one hh.le (hh1.trans (min_le_left _ _)) hr
      _ ≤ tol := (le_div_iff₀' hC).mp (hh1.trans (min_le_right _ _))

/-- If `η h ≤ C * h ^ r` with `2 ≤ r` for `0 < h ≤ B`, where `B > 0`, then for each `tol > 0`
there is `δ > 0` such that `η h ≤ tol * h` for `0 < h ≤ δ`. This is the small-step bound for an
error-per-unit-time threshold. -/
theorem exists_pos_forall_le_mul_of_le_mul_pow (hr : 2 ≤ r) (hB : 0 < B) (htol : 0 < tol)
    (hη : ∀ h, 0 < h → h ≤ B → η h ≤ C * h ^ r) :
    ∃ δ, 0 < δ ∧ ∀ h, 0 < h → h ≤ δ → η h ≤ tol * h := by
  obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_of_le_mul_pow (η := fun h => η h / h)
    (r := r - 1) (by omega) hB htol fun h hh hhB => by
      rw [div_le_iff₀ hh, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      exact hη h hh hhB
  exact ⟨δ, hδ, fun h hh hhδ => (div_le_iff₀ hh).mp (hle h hh hhδ)⟩

end TauCeti
