/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegerEstimate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The signed prime remainder at integer cutoffs

The bound on the total remainder over cyclotomic place labels implies a power bound at integer
cutoffs when the two signed remainders decay as inverse powers of the logarithm. The transfer also
requires witnesses with controlled cutoff scales and enough lifts, with a positive lower exponent.
A sufficient order of decay is chosen from `δ * B > 1/2 - k * ε`.
It uses `Parameters.primeRemainder_le_of_totalRemainder_bound` to isolate
the short cutoff and `eventually_le_rpow_natCast_of_two_cutoffs` to estimate the terms at the long
cutoff.

The bound follows `New.eventually_primeRemainder_natCast_le` in
`grh/src/New/Reduction/OneSidedBound.lean` of grh-lean at revision `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Real

namespace TauCeti.OneSidedBound.Parameters

/-- If the larger cutoff is at most `x * b`, a lower power bound on its
logarithm forces the upper exponent for `log b` to be positive. -/
private theorem pos_of_cutoff_scales {ε δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ x : ℕ in atTop, ∃ b : ℕ,
      (x : ℝ) ^ δ - 1 ≤ log ((x : ℝ) * b) ∧ log b ≤ (x : ℝ) ^ ε + 1) :
    0 < ε := by
  have hcast : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop hδ).bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨x, ⟨b, h₁, h₂⟩, hx, hp, hs⟩ := (h.and ((hcast.eventually (eventually_ge_atTop 1)).and
    (((tendsto_rpow_atTop hδ).comp hcast).eventually (eventually_gt_atTop 6) |>.and
      (hcast.eventually hsmall)))).exists
  have hx₀ := zero_lt_one.trans_le hx
  change 6 < (x : ℝ) ^ δ at hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx),
    abs_of_pos (rpow_pos_of_pos hx₀ δ)] at hs
  have hb : (b : ℝ) ≠ 0 := by
    intro he
    rw [he, mul_zero, log_zero] at h₁
    linarith
  rw [log_mul hx₀.ne' hb] at h₁
  by_contra! he
  linarith [rpow_le_one_of_one_le_of_nonpos hx he]

/-- If the cyclotomic total remainder satisfies its scaled upper bound at sufficiently large integer
cutoffs, and witnesses have the stated cutoff and lift-count bounds, the integer bound
preserves the leading coefficient `φ(q₀) C` up to
any prescribed positive slack `η`. The power `k` in the total remainder
becomes `k + 1` because the place count ratio costs at most `log b`. -/
theorem eventually_primeRemainder_natCast_le_of_totalRemainder_bound (P : Parameters)
    {C ε δ η : ℝ} {k : ℕ} (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η)
    (hmain : ∀ᶠ x : ℕ in atTop, ∃ (s x₁ b m : ℕ) (A : Finset (ZMod (P.q₁ s))ˣ),
      x₁ ≤ x * b ∧
      (x : ℝ) ^ δ - 1 ≤ log x₁ ∧ log b ≤ (x : ℝ) ^ ε + 1 ∧ √(x : ℝ) ≤ m ∧
      (∀ τ ∈ A, ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = -1) ∧
      ((Finset.univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1).card : ℝ) ≤
        A.card * log b ∧
      (m : ℝ) * P.totalRemainder s A (x * b) (x * b : ℕ) x x₁ ≤
        (Fintype.card (ZMod (P.q₁ s))ˣ : ℝ) * (x * b : ℕ) * (C * log b ^ k)) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainder P.d P.q₀ x ≤
        (P.q₀.totient * C + η) * (x : ℝ) ^ (-(1 / 2) + ((k + 1 : ℕ) : ℝ) * ε) := by
  have hε : 0 < ε := by
    apply pos_of_cutoff_scales hδ
    filter_upwards [hmain, eventually_gt_atTop (1 : ℕ)] with x hx hx₁
    obtain ⟨_, y, b, _, _, hy, hl, hb, _⟩ := hx
    have hp := one_lt_rpow (by exact_mod_cast hx₁ : (1 : ℝ) < x) hδ
    have hy₀ : 0 < (y : ℝ) := by
      by_contra! hn
      rw [le_antisymm hn (Nat.cast_nonneg _), log_zero] at hl
      linarith
    exact ⟨b, hl.trans (log_le_log hy₀ (by exact_mod_cast hy)), hb⟩
  obtain ⟨B, hB⟩ := exists_nat_gt ((1 / 2 - k * ε) / δ)
  have hg : ε - δ * B < -(1 / 2) + ((k + 1 : ℕ) : ℝ) * ε := by
    push_cast
    linarith only [(div_lt_iff₀ hδ).mp hB]
  have hd : P.d ≠ 2 := ((by norm_num : 2 < 64).trans P.sixty_four_lt_d).ne'
  have hq : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_dvd_left (P.q₀_dvd_q₁ 0)
  refine eventually_le_rpow_natCast_of_two_cutoffs (mul_nonneg (Nat.cast_nonneg _) hC)
    hε hη hg (eventually_abs_primeRemainder_le_log_rpow P.d P.q₀ hd hq B)
    (eventually_abs_primeRemainder_le_log_rpow P.d 1 hd (Nat.coprime_one_left _) B) ?_
  filter_upwards [hmain, eventually_gt_atTop (1 : ℕ)] with x hx hx_gt_one
  obtain ⟨s, x₁, b, m, A, hcut, hlog₁, hlogb, hm, hclass, hcard, hrem⟩ := hx
  have hx₀ : 0 < x := zero_lt_one.trans hx_gt_one
  have hlog₁pos : 0 < log (x₁ : ℝ) := by
    have hpow := one_lt_rpow (by exact_mod_cast hx_gt_one : (1 : ℝ) < x) hδ
    linarith only [hpow, hlog₁]
  have hx₁ : 0 < x₁ := by
    have hx₁_gt_one : 1 < (x₁ : ℝ) :=
      (Real.log_pos_iff (Nat.cast_nonneg x₁)).mp hlog₁pos
    exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) hx₁_gt_one)
  have ha : 0 < x * b := hx₁.trans_le hcut
  have hxN : x ≤ x * b := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left ha)
  have hN : ⌊max (x : ℝ) x₁⌋₊ ≤ x * b := by
    have hmax : max (x : ℝ) x₁ ≤ ((x * b : ℕ) : ℝ) :=
      max_le (by exact_mod_cast hxN) (by exact_mod_cast hcut)
    exact Nat.floor_le_of_le hmax
  have hm₀ : (0 : ℝ) < m := (sqrt_pos.mpr (Nat.cast_pos.mpr hx₀)).trans_le hm
  refine ⟨x₁, Nat.cast_pos.mpr hx₁, log b, log_natCast_nonneg _, m, hlog₁, hlogb, hm, ?_⟩
  exact (P.primeRemainder_le_of_totalRemainder_bound (Nat.cast_pos.mpr ha) hm₀
      (mul_nonneg hC (pow_nonneg (log_natCast_nonneg _) k)) hcard
      (P.totalRemainder_eq_primeRemainder hclass (Nat.cast_nonneg _) (Nat.cast_pos.mpr hx₀)
        (Nat.cast_pos.mpr hx₁) hN) hrem).trans_eq (by rw [pow_succ]; ring)

end TauCeti.OneSidedBound.Parameters
