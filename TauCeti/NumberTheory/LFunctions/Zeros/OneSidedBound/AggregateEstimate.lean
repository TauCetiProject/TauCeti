/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegerEstimate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate

/-!
# The short-cutoff bound from the total remainder

The weighted total remainder controls the signed prime sum at the short cutoff. The
errors it leaves at the second cutoff decay faster than any inverse power of the
logarithm, and the scale separation turns this into a power saving at the short cutoff.
This is the argument of `New.eventually_primeRemainder_natCast_le` in
`New/Reduction/OneSidedBound.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`).
-/

public section

open Filter Real

namespace TauCeti.OneSidedBound.Parameters

/-- A bound on the weighted total remainder at each sufficiently large natural cutoff `x`
yields the signed prime remainder bound with exponent `-1/2 + 6ε`. The witnesses may vary
with `x`: `x₁` is the second cutoff, `b` sets the order `x * b`, `m` is the chain length,
and `S` is a set of places of base class `-1`. The analytic decay at `x₁` is a consequence
of the prime number theorem for the signed remainder, not an assumption on the witnesses. -/
theorem eventually_primeRemainder_natCast_le_of_totalRemainder_bound (P : Parameters)
    {ε : ℝ} (hε : 0 < ε)
    (hmain : ∀ᶠ x : ℕ in atTop, ∃ s x₁ b m : ℕ, ∃ S : Finset (ZMod (P.q₁ s))ˣ,
      x₁ ≤ x * b ∧ (x : ℝ) ^ (ε / 6) - 1 ≤ log x₁ ∧ log b ≤ (x : ℝ) ^ ε + 1 ∧
      √(x : ℝ) ≤ m ∧ (towerDeg s : ℝ) ≤ S.card * log b ∧
      (∀ v ∈ S, ZMod.unitsMap (P.q₀_dvd_q₁ s) v = -1) ∧
      (m : ℝ) * P.totalRemainder s S (x * b) (x * b : ℝ) x x₁ ≤
        (Fintype.card (ZMod (P.q₁ s))ˣ : ℝ) * (x * b) * log b ^ 5) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainder P.d P.q₀ x ≤ (64 * (P.q₀.totient : ℝ) + 3) * (x : ℝ) ^ (-(1 / 2) + 6 * ε) := by
  have hd : P.d ≠ 2 := by have := P.sixty_four_lt_d; omega
  have hq := (P.coprime_q₁_d 0).coprime_dvd_left (P.q₀_dvd_q₁ 0)
  let N := ⌈(24 : ℝ) / ε⌉₊
  have hN : (24 : ℝ) ≤ ε * (N : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ hε]
    exact Nat.le_ceil _
  refine eventually_le_rpow_natCast_of_two_cutoffs (Nat.cast_nonneg _) hN
    (eventually_abs_primeRemainder_le_log_rpow P.d P.q₀ hd hq N)
    (eventually_abs_primeRemainder_le_log_rpow P.d 1 hd (Nat.coprime_one_left _) N) ?_
  filter_upwards [hmain, eventually_gt_atTop (1 : ℕ)] with x hx hx_gt_one
  obtain ⟨s, x₁, b, m, S, hcut, hlog₁, hlogb, hm, hcard, hclass, hrem⟩ := hx
  have hx' : 1 < (x : ℝ) := by exact_mod_cast hx_gt_one
  have hxpos : 0 < (x : ℝ) := zero_lt_one.trans hx'
  have hlogpos : 0 < log (x₁ : ℝ) :=
    (sub_pos.mpr (one_lt_rpow hx' (by positivity))).trans_le hlog₁
  have hlong : 0 < (x₁ : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg x₁)).mp hlogpos)
  have hb : 0 < b := Nat.pos_of_mul_pos_left ((Nat.cast_pos.mp hlong).trans_le hcut)
  have hcutoff : max x x₁ ≤ x * b := max_le (Nat.le_mul_of_pos_right _ hb) hcut
  refine ⟨x₁, hlong, log b, log_natCast_nonneg b, m, hlog₁, hlogb, hm, ?_⟩
  apply P.primeRemainder_le_of_totalRemainder_bound hclass (by positivity) hxpos hlong ?_
    ((sqrt_pos.2 hxpos).trans_le hm) ?_ hrem
  · simpa only [← Nat.cast_max, Nat.floor_natCast] using hcutoff
  · simpa only [← Fintype.card_subtype, card_unitsMap_q₁_fiber] using hcard

end TauCeti.OneSidedBound.Parameters
