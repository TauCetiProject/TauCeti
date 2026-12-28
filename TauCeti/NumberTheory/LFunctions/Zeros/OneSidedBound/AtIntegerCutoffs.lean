/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegerEstimate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics

/-!
# The signed prime remainder at integer cutoffs

The bound on the total remainder over cyclotomic place labels implies a power bound at integer
cutoffs when the two signed remainders decay as inverse powers of the logarithm. The transfer also
requires witnesses with controlled cutoff scales and enough lifts, with a positive lower exponent.
A sufficient order of decay is chosen from `δ * B > 1/2 - k * ε`.
It uses `Parameters.primeRemainder_le_of_totalRemainder_bound` to isolate
the short cutoff and `eventually_le_mul_rpow_natCast_of_two_cutoffs` to estimate the terms
at the long cutoff.

The decay estimates follow `New.eventually_abs_primeRemainder_exp_le` and the
integer bound follows `New.eventually_primeRemainder_natCast_le` in
`grh/src/New/Reduction/OneSidedBound.lean` of grh-lean at revision `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Real Asymptotics

namespace TauCeti.OneSidedBound.Parameters

private theorem isBigO_log_of_eventually_abs_le {R : ℝ → ℝ} {B : ℝ}
    (h : ∀ᶠ y : ℝ in atTop, |R y| ≤ log y ^ (-B)) :
    R =O[atTop] (fun y ↦ log y ^ (-B)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [h] with y hy
  rw [one_mul, norm_eq_abs, norm_eq_abs]
  exact hy.trans (le_abs_self _)

private theorem long_cutoff_pos {x y : ℕ} {δ : ℝ} (hx : 1 < x) (hδ : 0 < δ)
    (hl : (x : ℝ) ^ δ - 1 ≤ log y) : 0 < y := by
  have hp := one_lt_rpow (by exact_mod_cast hx : (1 : ℝ) < x) hδ
  exact Nat.cast_pos.mp <| zero_lt_one.trans <|
    (Real.log_pos_iff (Nat.cast_nonneg y)).mp ((sub_pos.mpr hp).trans_le hl)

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
  have hpos : ∀ᶠ x : ℕ in atTop, ∃ (s y b m : ℕ) (A : Finset (ZMod (P.q₁ s))ˣ),
      0 < y ∧ 1 < x ∧ y ≤ x * b ∧ (x : ℝ) ^ δ - 1 ≤ log y ∧
      log b ≤ (x : ℝ) ^ ε + 1 ∧ √(x : ℝ) ≤ m ∧
      (∀ τ ∈ A, ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = -1) ∧
      ((Finset.univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1).card : ℝ) ≤
        A.card * log b ∧
      (m : ℝ) * P.totalRemainder s A (x * b) (x * b : ℕ) x y ≤
        (Fintype.card (ZMod (P.q₁ s))ˣ : ℝ) * (x * b : ℕ) * (C * log b ^ k) := by
    filter_upwards [hmain, eventually_gt_atTop (1 : ℕ)] with x hw hx
    obtain ⟨s, y, b, m, A, hy, hl, hb, hm, hrest⟩ := hw
    exact ⟨s, y, b, m, A, long_cutoff_pos hx hδ hl, hx, hy, hl, hb, hm, hrest⟩
  have hε : 0 < ε := by
    apply pos_of_log_mul_lower_and_log_upper hδ
    filter_upwards [hpos] with x hx
    obtain ⟨_, y, b, _, _, hy₀, _, hy, hl, hb, _⟩ := hx
    exact ⟨b, hl.trans (log_le_log (Nat.cast_pos.mpr hy₀) (by exact_mod_cast hy)), hb⟩
  let B := (1 / 2 + 1) / δ
  have hg : ε - δ * B < -(1 / 2) + ((k + 1 : ℕ) : ℝ) * ε := by
    have he : δ * B = 1 / 2 + 1 := mul_div_cancel₀ _ hδ.ne'
    push_cast
    linarith only [he, mul_nonneg (Nat.cast_nonneg k) hε.le]
  have hd : P.d ≠ 2 := ((by norm_num : 2 < 64).trans P.sixty_four_lt_d).ne'
  have hq : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_dvd_left (P.q₀_dvd_q₁ 0)
  refine eventually_le_mul_rpow_natCast_of_two_cutoffs (by positivity : 0 ≤ B)
    (mul_nonneg (Nat.cast_nonneg _) hC) hε hη hg
    (isBigO_log_of_eventually_abs_le (eventually_abs_primeRemainder_le_log_rpow P.d P.q₀ hd hq B))
    (isBigO_log_of_eventually_abs_le (eventually_abs_primeRemainder_le_log_rpow P.d 1 hd
      (Nat.coprime_one_left _) B)) ?_
  filter_upwards [hpos] with x hx
  obtain ⟨s, x₁, b, m, A, hx₁, hx_gt_one, hcut, hlog₁, hlogb, hm, hclass, hcard, hrem⟩ := hx
  have hx₀ := zero_lt_one.trans hx_gt_one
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
