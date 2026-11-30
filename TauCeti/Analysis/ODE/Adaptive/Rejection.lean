/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Find
public import TauCeti.Analysis.Real.LocalPowerBounds
import Mathlib.Order.Nat
import Mathlib.Tactic.Positivity

/-!
# Geometric rejection of trial steps

An adaptive one-step method tries a step, computes an error indicator for it, and accepts the
step when the indicator is at most a threshold. A rejected trial step is multiplied by a fixed
factor `θ`, so the trials that start from a proposal `H` are `θ ^ k * H` for `k = 0, 1, 2, ...`.
This file studies the first accepted trial of this rejection loop for an arbitrary indicator
`indicator : ℝ → ℝ`. No monotonicity or continuity of the indicator is assumed: the only input
is that all sufficiently small admissible steps are accepted.

## Main definitions

* `TauCeti.FirstAccepted indicator threshold θ H k`: `k` is the least index whose trial is
  accepted.

## Main results

* `TauCeti.firstAccepted_iff`: trial `k` is accepted and each earlier trial is rejected.
* `TauCeti.firstAccepted_iff_isLeast`: the bridge to Mathlib's `IsLeast`.
* `TauCeti.firstAccepted_iff_nat_find_eq`, `TauCeti.firstAccepted_nat_find`,
  `TauCeti.exists_firstAccepted_iff`: the first accepted trial is `Nat.find` of the acceptance
  predicate, and it exists exactly when some trial is accepted.
* `TauCeti.exists_firstAccepted`: if `0 < θ < 1`, `H > 0` and every admissible step
  `0 < h ≤ min H δ` is accepted for some `δ > 0`, then the rejection loop terminates.
* `TauCeti.FirstAccepted.le_of_pow_mul_le`: if `0 ≤ θ`, `0 ≤ H` and every admissible step
  `0 < h ≤ min H δ` is accepted, then the first accepted trial comes no later than any index `m`
  with `θ ^ m * H ≤ δ`.
* `TauCeti.FirstAccepted.min_le_pow_mul`: if `0 ≤ θ ≤ 1` and every admissible step
  `0 < h ≤ min H δ` is accepted, then the first accepted step is at least `min H (θ * δ)`.
* `TauCeti.exists_firstAccepted_of_le_mul_pow`: if `0 < θ < 1`, `H > 0`, the threshold is
  positive, and the indicator satisfies `indicator h ≤ C * h ^ r` with `r ≠ 0` for the admissible
  steps `h ≤ B`, where `B > 0`, then the rejection loop terminates.

## References

* E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*,
  lecture notes, University of Oxford, 25 February 2022, Section 5: embedded error estimates and
  local step-size proposals. <https://people.maths.ox.ac.uk/suli/nsde.pdf>
-/

public section

namespace TauCeti

variable {indicator : ℝ → ℝ} {threshold θ H δ : ℝ} {k m : ℕ}

/-- The trial `θ ^ k * H` of a geometric rejection loop that starts from the proposal `H` is the
first accepted one: `k` is the least index `j` whose trial `θ ^ j * H` has indicator at most
`threshold`. `TauCeti.firstAccepted_iff` restates this as acceptance of trial `k` and rejection
of each earlier trial. -/
def FirstAccepted (indicator : ℝ → ℝ) (threshold θ H : ℝ) (k : ℕ) : Prop :=
  IsLeast {j : ℕ | indicator (θ ^ j * H) ≤ threshold} k

/-- `FirstAccepted` is `IsLeast` of the set of accepted indices. -/
theorem firstAccepted_iff_isLeast :
    FirstAccepted indicator threshold θ H k ↔
      IsLeast {j : ℕ | indicator (θ ^ j * H) ≤ threshold} k :=
  Iff.rfl

/-- Trial `k` is the first accepted one exactly when it is accepted and each earlier trial is
rejected. -/
theorem firstAccepted_iff :
    FirstAccepted indicator threshold θ H k ↔
      indicator (θ ^ k * H) ≤ threshold ∧ ∀ j < k, threshold < indicator (θ ^ j * H) :=
  and_congr_right fun _ =>
    ⟨fun h _ hj => lt_of_not_ge fun hle => (h hle).not_gt hj,
      fun h j hj => not_lt.mp fun hjk => (h j hjk).not_ge hj⟩

/-- The first accepted trial is accepted. -/
@[grind →]
theorem FirstAccepted.indicator_le (hk : FirstAccepted indicator threshold θ H k) :
    indicator (θ ^ k * H) ≤ threshold :=
  hk.1

/-- Each trial before the first accepted one is rejected. -/
@[grind →]
theorem FirstAccepted.lt_indicator (hk : FirstAccepted indicator threshold θ H k) {j : ℕ}
    (hj : j < k) : threshold < indicator (θ ^ j * H) :=
  (firstAccepted_iff.mp hk).2 j hj

/-- Trial `0` is the first accepted one exactly when the proposal `H` is accepted. -/
@[simp]
theorem firstAccepted_zero_iff :
    FirstAccepted indicator threshold θ H 0 ↔ indicator H ≤ threshold := by
  simp [firstAccepted_iff]

/-- The first accepted trial is `Nat.find` of the acceptance predicate. -/
theorem firstAccepted_iff_nat_find_eq
    [DecidablePred fun k : ℕ => indicator (θ ^ k * H) ≤ threshold]
    (h : ∃ k : ℕ, indicator (θ ^ k * H) ≤ threshold) :
    FirstAccepted indicator threshold θ H k ↔ Nat.find h = k :=
  (Nat.isLeast_find h).isLeast_iff_eq

/-- `Nat.find` of the acceptance predicate is the first accepted trial. -/
@[simp]
theorem firstAccepted_nat_find [DecidablePred fun k : ℕ => indicator (θ ^ k * H) ≤ threshold]
    (h : ∃ k : ℕ, indicator (θ ^ k * H) ≤ threshold) :
    FirstAccepted indicator threshold θ H (Nat.find h) :=
  Nat.isLeast_find h

/-- A first accepted trial exists exactly when some trial is accepted. -/
@[simp]
theorem exists_firstAccepted_iff :
    (∃ k, FirstAccepted indicator threshold θ H k) ↔
      ∃ k : ℕ, indicator (θ ^ k * H) ≤ threshold := by
  classical
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.indicator_le⟩, fun h => ⟨_, firstAccepted_nat_find h⟩⟩

/-- Local termination of geometric rejection: if every admissible step `0 < h ≤ H` with `h ≤ δ`
is accepted for some `δ > 0`, then the rejection loop that starts from `H > 0` and reduces by
`θ ∈ (0, 1)` has a first accepted trial. -/
theorem exists_firstAccepted (hθ : 0 < θ) (hθ1 : θ < 1) (hH : 0 < H) (hδ : 0 < δ)
    (hsmall : ∀ h, 0 < h → h ≤ H → h ≤ δ → indicator h ≤ threshold) :
    ∃ k, FirstAccepted indicator threshold θ H k := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ hH) hθ1
  refine exists_firstAccepted_iff.mpr ⟨m, hsmall _ (by positivity) ?_ ?_⟩
  · exact mul_le_of_le_one_left hH.le (pow_le_one₀ hθ.le hθ1.le)
  · exact ((lt_div_iff₀ hH).mp hm).le

/-- If `0 ≤ θ`, `0 ≤ H` and every admissible step `0 < h ≤ H` with `h ≤ δ` is accepted, then the
first accepted trial comes no later than any index `m` with `θ ^ m * H ≤ δ`. -/
theorem FirstAccepted.le_of_pow_mul_le (hk : FirstAccepted indicator threshold θ H k)
    (hθ : 0 ≤ θ) (hH : 0 ≤ H)
    (hsmall : ∀ h, 0 < h → h ≤ H → h ≤ δ → indicator h ≤ threshold) (hm : θ ^ m * H ≤ δ) :
    k ≤ m := by
  by_contra! hmk
  rcases (mul_nonneg (pow_nonneg hθ m) hH).eq_or_lt with h0 | hpos
  · -- A zero trial `θ ^ m * H = 0` forces `θ ^ k * H = 0` for the later index `k`, so trial `k`
    -- equals the rejected trial `m`.
    have hk0 : θ ^ k * H = θ ^ m * H := by
      rw [← h0]
      rcases mul_eq_zero.mp h0.symm with hθm | hH0
      · simp [pow_eq_zero_of_le hmk.le hθm]
      · simp [hH0]
    exact (hk.lt_indicator hmk).not_ge (hk0 ▸ hk.indicator_le)
  rcases le_or_gt (θ ^ m * H) H with hmH | hHm
  · exact (hk.lt_indicator hmk).not_ge (hsmall _ hpos hmH hm)
  · -- For `θ > 1` the trial `θ ^ m * H` exceeds `H`; then `H ≤ δ`, so trial `0` is accepted.
    have hH0 : 0 < H := hH.lt_of_ne (by rintro rfl; simp at hHm)
    exact (hk.lt_indicator (j := 0) (by omega)).not_ge <|
      hsmall _ (by simpa using hH0) (by simp) (by simpa using hHm.le.trans hm)

/-- If `0 ≤ θ ≤ 1` and every admissible step `0 < h ≤ H` with `h ≤ δ` is accepted, then the
first accepted trial `θ ^ k * H` is at least `min H (θ * δ)`. -/
theorem FirstAccepted.min_le_pow_mul (hk : FirstAccepted indicator threshold θ H k)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsmall : ∀ h, 0 < h → h ≤ H → h ≤ δ → indicator h ≤ threshold) :
    min H (θ * δ) ≤ θ ^ k * H := by
  rcases le_or_gt H 0 with hH | hH
  · exact (min_le_left _ _).trans (le_mul_of_le_one_left hH (pow_le_one₀ hθ hθ1))
  cases k with
  | zero => simp
  | succ j =>
    -- Trial `j` is rejected, so the index bound excludes `θ ^ j * H ≤ δ`.
    have hj : δ < θ ^ j * H := lt_of_not_ge fun hle =>
      Nat.not_succ_le_self j (hk.le_of_pow_mul_le hθ hH.le hsmall hle)
    calc min H (θ * δ) ≤ θ * δ := min_le_right _ _
      _ ≤ θ * (θ ^ j * H) := by gcongr
      _ = θ ^ (j + 1) * H := by rw [pow_succ', mul_assoc]

/-- Local termination of geometric rejection for an indicator with a local power bound: if
`0 < θ < 1`, `H > 0`, `threshold > 0` and `indicator h ≤ C * h ^ r` with `r ≠ 0` for the admissible
steps `0 < h ≤ H` with `h ≤ B`, where `B > 0`, then the rejection loop that starts from `H` has a
first accepted trial. -/
theorem exists_firstAccepted_of_le_mul_pow {B C : ℝ} {r : ℕ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hH : 0 < H) (hB : 0 < B) (hr : r ≠ 0) (hthreshold : 0 < threshold)
    (hbound : ∀ h, 0 < h → h ≤ H → h ≤ B → indicator h ≤ C * h ^ r) :
    ∃ k, FirstAccepted indicator threshold θ H k := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_forall_le_of_le_mul_pow hr (lt_min hH hB) hthreshold
    fun h hh hhHB => hbound h hh (hhHB.trans (min_le_left _ _)) (hhHB.trans (min_le_right _ _))
  exact exists_firstAccepted hθ hθ1 hH hδ fun h hh _ hhδ => hsmall h hh hhδ

end TauCeti
