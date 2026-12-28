/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The root test, quantitatively

If the `s`-th roots `u s ^ (1 / s)` of a nonnegative real sequence are bounded above and their
`limsup` is less than `r`, then `u s` is bounded by a constant multiple of the geometric sequence
`r ^ s`. The boundedness hypothesis is needed because Mathlib's `limsup` of a sequence that is
unbounded above is a junk value.

## Main results

* `TauCeti.exists_le_mul_pow_of_limsup_lt`: if the `s`-th roots of a nonnegative sequence `u` are
  bounded above with `limsup` less than `r`, then `u s ≤ C * r ^ s` for some `C`.
-/

public section

open Filter

namespace TauCeti

/-- **The root test, quantitatively.** If the `s`-th roots of a nonnegative sequence `u` are
bounded above and their `limsup` is less than `r`, then `u s ≤ C * r ^ s` for some `C` and all
`s`. The boundedness hypothesis is needed because `limsup` of a sequence that is unbounded above
is a junk value. -/
theorem exists_le_mul_pow_of_limsup_lt {u : ℕ → ℝ} {r : ℝ} (hu0 : ∀ s, 0 ≤ u s)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun s : ℕ ↦ u s ^ (s : ℝ)⁻¹))
    (hr : limsup (fun s : ℕ ↦ u s ^ (s : ℝ)⁻¹) atTop < r) :
    ∃ C, ∀ s, u s ≤ C * r ^ s := by
  have hr0 : 0 < r := (le_limsup_of_frequently_le (.of_forall fun s ↦
    Real.rpow_nonneg (hu0 s) _) hbdd).trans_lt hr
  have h : ∀ᶠ s : ℕ in atTop, u s / r ^ s ≤ 1 := by
    filter_upwards [eventually_lt_of_limsup_lt hr hbdd, eventually_ne_atTop 0] with s hs hs0
    rw [div_le_one (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_inv_le_iff_of_pos (hu0 s) hr0.le (by positivity)]
    exact hs.le
  obtain ⟨C, hC⟩ := (isBoundedUnder_of_eventually_le h).bddAbove_range
  exact ⟨C, fun s ↦ by rw [← div_le_iff₀ (by positivity)]; exact hC ⟨s, rfl⟩⟩

end TauCeti
