/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Double series of powers

For sequences `u`, `v`, `w` with `u n = O(n ^ p)`, `v n = O(n ^ q)` and `w n = O(n ^ r)`, the
double series `∑ₘₙ u m v n w(m + n)` converges absolutely when `p + r < -1`, `q + r < -1` and
`p + q + r < -2`. For the powers themselves, `∑ m ^ p n ^ q (m + n) ^ r` over `m, n ≥ 1` is
Tornheim's double series.

## Main results

* `Asymptotics.IsBigO.summable_norm_mul_norm_mul_norm_add`: the absolute convergence.

## References

* L. Tornheim, *Harmonic double series*, Amer. J. Math. 72 (1950), 303–314.
-/

public section

open Asymptotics Filter

namespace TauCeti

/-- The bound `(1 + m + n) ^ r ≤ (1 + m) ^ α (1 + n) ^ β`, with exponents that make both series
`∑ (1 + m) ^ (p + α)` and `∑ (1 + n) ^ (q + β)` converge. -/
private theorem exists_one_add_add_rpow_le {p q r : ℝ} (hpr : p + r < -1) (hqr : q + r < -1)
    (hpqr : p + q + r < -2) :
    ∃ α β : ℝ, p + α < -1 ∧ q + β < -1 ∧ ∀ m n : ℕ,
      (1 + (m + n : ℕ) : ℝ) ^ r ≤ (1 + m : ℝ) ^ α * (1 + n : ℝ) ^ β := by
  rcases le_or_gt 0 r with hr | hr
  · refine ⟨r, r, hpr, hqr, fun m n ↦ ?_⟩
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hr
    push_cast
    nlinarith [mul_nonneg (m.cast_nonneg (α := ℝ)) (n.cast_nonneg (α := ℝ))]
  · obtain ⟨α, hα₁, hα₂⟩ : ∃ α, max r (r + 1 + q) < α ∧ α < min 0 (-1 - p) :=
      exists_between (max_lt (lt_min hr (by linarith)) (lt_min (by linarith) (by linarith)))
    obtain ⟨hrα, hqα⟩ := max_lt_iff.mp hα₁
    obtain ⟨hα0, hpα⟩ := lt_min_iff.mp hα₂
    refine ⟨α, r - α, by linarith, by linarith, fun m n ↦ ?_⟩
    calc (1 + (m + n : ℕ) : ℝ) ^ r
        = (1 + (m + n : ℕ) : ℝ) ^ α * (1 + (m + n : ℕ) : ℝ) ^ (r - α) := by
          rw [← Real.rpow_add (by positivity), add_sub_cancel]
      _ ≤ (1 + m : ℝ) ^ α * (1 + n : ℝ) ^ (r - α) := by
          push_cast
          exact mul_le_mul
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by simp) hα0.le)
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by simp) (by linarith))
            (by positivity) (by positivity)

end TauCeti

/-- **Absolute convergence of a double series of powers.** If `u n = O(n ^ p)`, `v n = O(n ^ q)` and
`w n = O(n ^ r)` with `p + r < -1`, `q + r < -1` and `p + q + r < -2`, then
`∑ₘₙ ‖u m‖ ‖v n‖ ‖w (m + n)‖` converges. -/
theorem Asymptotics.IsBigO.summable_norm_mul_norm_mul_norm_add {E F G : Type*}
    [SeminormedAddGroup E] [SeminormedAddGroup F] [SeminormedAddGroup G]
    {u : ℕ → E} {v : ℕ → F} {w : ℕ → G} {p q r : ℝ}
    (hu : u =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ p) (hv : v =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ q)
    (hw : w =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ r) (hpr : p + r < -1) (hqr : q + r < -1)
    (hpqr : p + q + r < -2) :
    Summable fun x : ℕ × ℕ ↦ ‖u x.1‖ * ‖v x.2‖ * ‖w (x.1 + x.2)‖ := by
  obtain ⟨α, β, hα, hβ, hle⟩ := TauCeti.exists_one_add_add_rpow_le hpr hqr hpqr
  obtain ⟨A, hu⟩ := hu.exists_norm_le_mul_one_add_rpow
  obtain ⟨B, hv⟩ := hv.exists_norm_le_mul_one_add_rpow
  obtain ⟨C, hw⟩ := hw.exists_norm_le_mul_one_add_rpow
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hw 0)
  have hsum {s : ℝ} (hs : s < -1) : Summable fun n : ℕ ↦ (1 + n : ℝ) ^ s := by
    simpa [add_comm] using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hs)
  refine (((hsum hα).mul_of_nonneg (hsum hβ) (fun n ↦ by simp only [Pi.zero_apply]; positivity)
    fun n ↦ by simp only [Pi.zero_apply]; positivity).mul_left (A * B * C)).of_nonneg_of_le
      (fun x ↦ by positivity) fun ⟨m, n⟩ ↦ ?_
  calc ‖u m‖ * ‖v n‖ * ‖w (m + n)‖
      ≤ (A * (1 + m : ℝ) ^ p) * (B * (1 + n : ℝ) ^ q) *
          (C * ((1 + m : ℝ) ^ α * (1 + n : ℝ) ^ β)) := by
        have hA := (norm_nonneg _).trans (hu m)
        have hB := (norm_nonneg _).trans (hv n)
        gcongr
        exacts [hu m, hv n, (hw _).trans (by gcongr; exact hle m n)]
    _ = A * B * C * ((1 + m : ℝ) ^ (p + α) * (1 + n : ℝ) ^ (q + β)) := by
        rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
        ring
