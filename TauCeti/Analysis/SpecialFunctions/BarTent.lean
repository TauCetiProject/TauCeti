/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The tent function of an interval

For a pair `p = (b, d)` of real numbers, viewed as a bar with birth `b` and death `d`, the tent
function `barTent p t = max 0 (min (t - b) (d - t))` is continuous and piecewise linear. For
`b < d` it is positive exactly on `(b, d)` and has height `(d - b) / 2` at the midpoint; for
`d ≤ b` it vanishes identically. It is the bump function behind persistence landscapes, and a
continuous cutoff supported in a prescribed interval.

The function `TauCeti.hatFunction` is the tent of `(-1, 1)`, and `TauCeti.tent` is the tent map of
`[0, 1]` with height `1`.

## Main definitions

* `TauCeti.barTent p t`: the tent function of the bar `p`.

## Main results

* `TauCeti.continuous_barTent`: tent functions are continuous.
* `TauCeti.barTent_pos_iff`, `TauCeti.barTent_eq_zero_iff`: the tent value at `t` is positive
  exactly when `p.1 < t < p.2`, and zero otherwise.
* `TauCeti.barTent_le_half_sub`: the tent value of a bar with ordered endpoints is at most half its
  length.
* `TauCeti.barTent_le_sub_fst`, `TauCeti.barTent_eq_sub_fst`: from the birth on, the tent value is
  at most the time elapsed since the birth, with equality up to the midpoint.
* `TauCeti.barTent_le_barTent_add_abs_sub`, `TauCeti.barTent_le_barTent_add_max`: tent functions
  are `1`-Lipschitz in time, and in the bar for the `ℓ^∞` distance.
-/

public section

noncomputable section

namespace TauCeti

/-- The tent function of the bar `p = (b, d)`: `max 0 (min (t - b) (d - t))`, a hat of height
`(d - b) / 2` supported on `[b, d]`, identically zero when `d ≤ b`. -/
def barTent (p : ℝ × ℝ) (t : ℝ) : ℝ := max 0 (min (t - p.1) (p.2 - t))

/-- Unfolding `TauCeti.barTent`. -/
theorem barTent_def (p : ℝ × ℝ) (t : ℝ) : barTent p t = max 0 (min (t - p.1) (p.2 - t)) :=
  (rfl)

/-- Tent functions are nonnegative. -/
theorem barTent_nonneg (p : ℝ × ℝ) (t : ℝ) : 0 ≤ barTent p t :=
  le_max_left _ _

/-- Tent functions are continuous. -/
@[fun_prop]
theorem continuous_barTent (p : ℝ × ℝ) : Continuous (barTent p) := by
  unfold barTent
  fun_prop

/-- The tent value at `t` is positive exactly when the bar is born before `t` and dies after
`t`. -/
theorem barTent_pos_iff {p : ℝ × ℝ} {t : ℝ} : 0 < barTent p t ↔ p.1 < t ∧ t < p.2 := by
  simp [barTent_def]

/-- The tent value at `t` vanishes exactly when `t` lies outside the open interval of the bar. -/
theorem barTent_eq_zero_iff {p : ℝ × ℝ} {t : ℝ} : barTent p t = 0 ↔ t ≤ p.1 ∨ p.2 ≤ t := by
  simp [barTent_def]

/-- A bar with a positive tent value has birth strictly before death. -/
theorem fst_lt_snd_of_barTent_pos {p : ℝ × ℝ} {t : ℝ} (h : 0 < barTent p t) : p.1 < p.2 := by
  obtain ⟨hb, hd⟩ := barTent_pos_iff.1 h
  exact hb.trans hd

/-- A nonnegative bound on half the bar length bounds its tent value. -/
theorem barTent_le {p : ℝ × ℝ} {c : ℝ} (hc : 0 ≤ c) (hp : p.2 - p.1 ≤ 2 * c) (t : ℝ) :
    barTent p t ≤ c :=
  max_le hc (min_le_of_add_le_two_nsmul (by simpa only [sub_add_sub_cancel', two_nsmul,
    two_mul] using hp))

/-- The tent function of a reversed or empty bar, with `p.2 ≤ p.1`, vanishes. -/
theorem barTent_eq_zero_of_le {p : ℝ × ℝ} (h : p.2 ≤ p.1) (t : ℝ) : barTent p t = 0 :=
  le_antisymm (barTent_le le_rfl (by simpa using sub_nonpos.2 h) t) (barTent_nonneg p t)

/-- The tent value of a bar with ordered endpoints is at most half its length. -/
theorem barTent_le_half_sub {p : ℝ × ℝ} (h : p.1 ≤ p.2) (t : ℝ) :
    barTent p t ≤ (p.2 - p.1) / 2 :=
  barTent_le (div_nonneg (sub_nonneg.2 h) zero_le_two) (mul_div_cancel₀ _ two_ne_zero).ge t

/-- From the birth of the bar on, the tent value is at most the time elapsed since the birth. -/
theorem barTent_le_sub_fst {p : ℝ × ℝ} {t : ℝ} (h : p.1 ≤ t) : barTent p t ≤ t - p.1 :=
  max_le (sub_nonneg.2 h) (min_le_left _ _)

/-- Up to the midpoint of the bar, the tent value is the time elapsed since the birth. -/
theorem barTent_eq_sub_fst {p : ℝ × ℝ} {t : ℝ} (h₁ : p.1 ≤ t) (h₂ : 2 * (t - p.1) ≤ p.2 - p.1) :
    barTent p t = t - p.1 := by
  rw [barTent_def, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- Comparison of tent values: if `t - p.1 ≤ s - q.1 + δ` and `p.2 - t ≤ q.2 - s + δ` with
`0 ≤ δ`, then `barTent p t ≤ barTent q s + δ`. -/
theorem barTent_le_barTent_add {p q : ℝ × ℝ} {s t δ : ℝ} (hδ : 0 ≤ δ) (h₁ : t - p.1 ≤ s - q.1 + δ)
    (h₂ : p.2 - t ≤ q.2 - s + δ) : barTent p t ≤ barTent q s + δ := by
  refine max_le (add_nonneg (barTent_nonneg q s) hδ) ?_
  calc min (t - p.1) (p.2 - t) ≤ min (s - q.1 + δ) (q.2 - s + δ) := min_le_min h₁ h₂
    _ = min (s - q.1) (q.2 - s) + δ := min_add_add_right _ _ _
    _ ≤ barTent q s + δ := add_le_add_left (le_max_right _ _) _

/-- Tent functions are `1`-Lipschitz in time. -/
theorem barTent_le_barTent_add_abs_sub (p : ℝ × ℝ) (s t : ℝ) :
    barTent p t ≤ barTent p s + |t - s| :=
  barTent_le_barTent_add (abs_nonneg _) (by linarith [le_abs_self (t - s)])
    (by linarith [neg_abs_le (t - s)])

/-- Tent functions are `1`-Lipschitz in the bar, for the `ℓ^∞` distance of the plane. -/
theorem barTent_le_barTent_add_max (p q : ℝ × ℝ) (t : ℝ) :
    barTent p t ≤ barTent q t + max |p.1 - q.1| |p.2 - q.2| :=
  barTent_le_barTent_add ((abs_nonneg _).trans (le_max_left _ _))
    (by linarith [neg_abs_le (p.1 - q.1), le_max_left |p.1 - q.1| |p.2 - q.2|])
    (by linarith [le_abs_self (p.2 - q.2), le_max_right |p.1 - q.1| |p.2 - q.2|])

end TauCeti
