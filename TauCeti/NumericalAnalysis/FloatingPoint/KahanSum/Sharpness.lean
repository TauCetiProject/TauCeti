/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.KahanSum.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.List.TakeDrop

/-!
# The first-order constant `3` of Kahan's compensated summation is sharp

For rounding to nearest with unit roundoff `u`, the error of Kahan's compensated summation of `n`
numbers is at most `(3u + 36 n u²) ∑ |xᵢ|`
(`TauCeti.FloatingPointFormat.abs_kahanSum_sub_sum_le`). The coefficient of `u` is often quoted as
`2`. This file shows that, for rounding to nearest with an arbitrary tie rule, no coefficient
`c < 3` is possible, whatever constant multiplies `n u²`, not even in radix two and for
nonnegative terms.

The terms double at every step. In precision `p = q + 1` they are `2 ^ q + 1`, `2 ^ (q + 1) + 2`,
the powers `2 ^ (q + 1) * 2 ^ i` for `1 ≤ i ≤ k`, and `2 ^ q - 2 ^ (k + 1)`. Each running sum `s`
lies just below the next term `x`, so that `s` is a multiple of only half the spacing of the
numbers near `x`, and the correction `e` is one such half. Then three ties occur in one step, and
they can be broken so that all errors add up:

* `x + e` is rounded up, with error `u x` to first order;
* `s + y` is rounded down, with error `u x`, and `s - t` is not a number; rounding it towards zero
  makes the correction twice the error of `t`, so that the corrected sum gains `u x` as well.

The corrected sum thus drifts by `2u x` at each step, and the last addition is rounded up with
error `u ∑ xᵢ`. With `n = k + 3` terms of sum `S` the computed sum is exactly
`S + 3 (2 ^ (k + 1) - 1)`, while `u S < 2 ^ (k + 1)` for `k ≥ 1`.

## Main results

* `TauCeti.FloatingPointFormat.exists_lt_abs_kahanSum_sub_sum`: for every `c < 3` and every `C`
  the bound `(c u + C n u²) ∑ |xᵢ|` is exceeded by some sum.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, (4.8), p. 93, and
  (4.9), p. 94, where the coefficient is `2`.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  (5.14), p. 180.
-/

public section

namespace TauCeti

namespace FloatingPointFormat

/-! ### Ties in a binary format whose numbers are integers -/

/-- The binary format of precision `q + 1` whose numbers are the integers `N * 2 ^ i` with
`|N| < 2 ^ (q + 1)` and `i ≤ J + 1`. -/
private def binaryInt (q J : ℕ) (hq : 1 ≤ q) : FloatingPointFormat where
  radix := 2
  precision := q + 1
  emin := q
  emax := q + J + 1
  two_le_radix := le_rfl
  two_le_precision := by omega
  emin_lt_emax := by omega

variable {q J : ℕ} {hq : 1 ≤ q}

private theorem mem_binaryInt_iff {x : ℝ} : x ∈ (binaryInt q J hq).numbers ↔
    ∃ (N : ℤ) (i : ℕ), |N| < 2 ^ (q + 1) ∧ i ≤ J + 1 ∧ (N : ℝ) * 2 ^ i = x := by
  simp only [mem_numbers_iff, valid_iff, value_def]
  constructor
  · rintro ⟨N, e, ⟨hN, he, he'⟩, rfl⟩
    simp only [binaryInt] at hN he he' ⊢
    lift e - q to ℕ using by omega with i hi
    refine ⟨N, i, by exact_mod_cast hN, by omega, ?_⟩
    rw [← zpow_natCast, hi]
    push_cast
    congr 2
    ring
  · rintro ⟨N, i, hN, hi, rfl⟩
    refine ⟨N, q + i, ⟨by exact_mod_cast hN, ?_, ?_⟩, ?_⟩ <;> simp only [binaryInt]
    · omega
    · omega
    · rw [← zpow_natCast]
      push_cast
      congr 2
      ring

private theorem two_pow_mul_two_pow_le_maxFinite {i : ℕ} (hi : i ≤ J + 1) :
    (2 : ℝ) ^ q * 2 ^ i ≤ (binaryInt q J hq).maxFinite := by
  have : (2 : ℝ) ^ q * 2 ^ i ∈ (binaryInt q J hq).numbers := by
    refine mem_binaryInt_iff.2 ⟨2 ^ q, i, ?_, hi, by push_cast; rfl⟩
    rw [abs_of_pos (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  exact (le_abs_self _).trans ((binaryInt q J hq).abs_le_maxFinite this)

/-- No number is closer to the midpoint `(M + 1 / 2) * 2 ^ j` than `2 ^ j / 2` when
`2 ^ q ≤ M`. -/
private theorem half_le_abs_sub {t : ℝ} (ht : t ∈ (binaryInt q J hq).numbers) {M : ℤ}
    (hM : 2 ^ q ≤ M) (j : ℕ) : (2 : ℝ) ^ j / 2 ≤ |t - (M + 1 / 2) * 2 ^ j| := by
  obtain ⟨N, i, hN, -, rfl⟩ := mem_binaryInt_iff.1 ht
  rcases le_or_gt j i with hij | hij
  · -- both are multiples of `2 ^ j / 2`, and only the midpoint is an odd one
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    have h₁ : (N : ℝ) * 2 ^ (j + d) - (M + 1 / 2) * 2 ^ j =
        ((2 * (N * 2 ^ d - M) - 1 : ℤ) : ℝ) * (2 ^ j / 2) := by
      push_cast
      ring
    have h₂ : (1 : ℝ) ≤ |((2 * (N * 2 ^ d - M) - 1 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (by omega)
    rw [h₁, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j / 2)]
    exact le_mul_of_one_le_left (by positivity) h₂
  · -- numbers of smaller exponent stay below `2 ^ q * 2 ^ j`
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h₁ : (N : ℝ) ≤ 2 ^ (q + 1) := by exact_mod_cast ((le_abs_self N).trans hN.le)
    have h₂ : (2 : ℝ) ^ q ≤ M := by exact_mod_cast hM
    have hM₀ : 0 ≤ M := le_trans (by positivity) hM
    have h₃ : (N : ℝ) * 2 ^ i ≤ M * 2 ^ (i + d + 1) := by
      calc (N : ℝ) * 2 ^ i ≤ 2 ^ (q + 1) * 2 ^ i := by gcongr
        _ = 2 ^ q * 2 ^ (i + 0 + 1) := by ring
        _ ≤ M * 2 ^ (i + d + 1) := by gcongr <;> norm_num
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith

variable {rnd : ℝ → ℝ}

/-- Rounding to nearest at the midpoint of two adjacent numbers returns the larger one when ties
are broken upwards. -/
private theorem rnd_eq_of_tie_up {F : FloatingPointFormat} (h : F.IsRoundToNearest rnd)
    {z a b : ℝ} (hb : b ∈ F.numbers) (hab : a ≤ b) (hz : z = (a + b) / 2)
    (hnear : ∀ t ∈ F.numbers, (b - a) / 2 ≤ |t - z|)
    (hup : ∀ t ∈ F.numbers, |t - z| ≤ |rnd z - z| → t ≤ rnd z) : rnd z = b := by
  have hbz : |b - z| = (b - a) / 2 := by rw [hz, abs_of_nonneg] <;> linarith
  have h₁ := hup b hb (hbz.trans_le (hnear _ (h.mem_numbers z)))
  have h₂ := (le_abs_self _).trans ((h.abs_sub_le z hb).trans_eq hbz)
  linarith

/-- Rounding to nearest at the midpoint of two adjacent numbers returns the smaller one when ties
are broken downwards. -/
private theorem rnd_eq_of_tie_down {F : FloatingPointFormat} (h : F.IsRoundToNearest rnd)
    {z a b : ℝ} (ha : a ∈ F.numbers) (hab : a ≤ b) (hz : z = (a + b) / 2)
    (hnear : ∀ t ∈ F.numbers, (b - a) / 2 ≤ |t - z|)
    (hdown : ∀ t ∈ F.numbers, |t - z| ≤ |rnd z - z| → rnd z ≤ t) : rnd z = a := by
  have haz : |a - z| = (b - a) / 2 := by rw [hz, abs_of_nonpos] <;> linarith
  have h₁ := hdown a ha (haz.trans_le (hnear _ (h.mem_numbers z)))
  have h₂ := (neg_abs_le _).trans' (neg_le_neg ((h.abs_sub_le z ha).trans_eq haz))
  linarith

/-! ### The adversarial data -/

/-- The points at which the adversarial rounding breaks ties downwards: the exact running sums
`s + y` of the steps before the last one. -/
private def downTies (q : ℕ) : Set ℝ :=
  {z | ∃ k : ℕ, k + 2 ≤ q ∧ z = 4 * 2 ^ q * 2 ^ k - 2 ^ q + 3 * 2 ^ k}

/-- Rounding to nearest with ties broken downwards on `downTies q` and upwards elsewhere. -/
private structure IsAdversarial (F : FloatingPointFormat) (q : ℕ) (rnd : ℝ → ℝ) : Prop where
  nearest : F.IsRoundToNearest rnd
  down : ∀ z ∈ downTies q, ∀ t ∈ F.numbers, |t - z| ≤ |rnd z - z| → rnd z ≤ t
  up : ∀ z ∉ downTies q, ∀ t ∈ F.numbers, |t - z| ≤ |rnd z - z| → t ≤ rnd z

private theorem notMem_downTies {j : ℕ} (hj : 1 ≤ j) :
    2 * 2 ^ q * 2 ^ j + 2 ^ j ∉ downTies q := by
  rintro ⟨k, hk, h⟩
  have hH : (0 : ℝ) < 2 ^ q := by positivity
  rcases le_or_gt j k with hjk | hjk
  · have h₁ : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hjk
    have h₂ : (2 : ℝ) ≤ 2 ^ j := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
    nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have h₁ : (2 : ℝ) ^ k ≤ 2 ^ (k + d) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h₂ : (2 : ℝ) ^ k < 2 ^ q := pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at h
    nlinarith

private theorem notMem_downTies_of_nonpos {z : ℝ} (hz : z ≤ 0) : z ∉ downTies q := by
  rintro ⟨k, -, rfl⟩
  have h₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith [(by positivity : (0 : ℝ) < 2 ^ q)]

/-- At `(2 ^ q + 1 / 2) * 2 ^ (j + 1)` the adversarial rounding goes up. -/
private theorem IsAdversarial.rnd_add (h : IsAdversarial (binaryInt q J hq) q rnd) {j : ℕ}
    (hj : 1 ≤ j) (hjJ : j ≤ J) :
    rnd (2 * 2 ^ q * 2 ^ j + 2 ^ j) = 2 * 2 ^ j * (2 ^ q + 1) := by
  refine rnd_eq_of_tie_up h.nearest (a := 2 * 2 ^ j * 2 ^ q) ?_ ?_ (by ring) (fun t ht ↦ ?_)
    (h.up _ (notMem_downTies hj))
  · refine mem_binaryInt_iff.2 ⟨2 ^ q + 1, j + 1, ?_, by omega, by push_cast; ring⟩
    have : (2 : ℤ) ≤ 2 ^ q := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hq
    rw [abs_of_pos (by positivity), pow_succ]
    linarith
  · have : (0 : ℝ) < 2 ^ j := by positivity
    linarith
  · convert half_le_abs_sub ht (le_refl (2 ^ q)) (j + 1) using 2 <;> push_cast <;> ring

/-- At `-(2 ^ q + 1 / 2) * 2 ^ (j + 1)` the adversarial rounding goes up. -/
private theorem IsAdversarial.rnd_neg (h : IsAdversarial (binaryInt q J hq) q rnd) {j : ℕ}
    (hjJ : j ≤ J) : rnd (-(2 * 2 ^ q * 2 ^ j + 2 ^ j)) = -(2 * 2 ^ j * 2 ^ q) := by
  have hj₀ : (0 : ℝ) < 2 ^ j := by positivity
  refine rnd_eq_of_tie_up h.nearest (a := -(2 * 2 ^ j * (2 ^ q + 1))) ?_ (by linarith) (by ring)
    (fun t ht ↦ ?_) (h.up _ (notMem_downTies_of_nonpos (neg_nonpos.2 (by positivity))))
  · refine (neg_mem_numbers_iff _).2 (mem_binaryInt_iff.2
      ⟨2 ^ q, j + 1, ?_, by omega, by push_cast; ring⟩)
    rw [abs_of_pos (by positivity), pow_succ]
    linarith [(by positivity : (0 : ℤ) < 2 ^ q)]
  · rw [← abs_neg (t - _)]
    convert half_le_abs_sub ((neg_mem_numbers_iff _).2 ht) (le_refl (2 ^ q)) (j + 1) using 2 <;>
      push_cast <;> ring

/-- At the exact running sum of a step the adversarial rounding goes down. -/
private theorem IsAdversarial.rnd_down (h : IsAdversarial (binaryInt q J hq) q rnd) {k : ℕ}
    (hk : k + 2 ≤ q) (hkJ : k ≤ J) :
    rnd (4 * 2 ^ q * 2 ^ k - 2 ^ q + 3 * 2 ^ k) = 4 * 2 ^ q * 2 ^ k - 2 ^ q + 2 * 2 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk₀ : (0 : ℝ) < 2 ^ k := by positivity
  have hd : (1 : ℤ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hdq : (2 : ℤ) ^ (d + 1) ≤ 2 ^ (k + 2 + d) := pow_le_pow_right₀ (by norm_num) (by omega)
  -- the integral significand of the rounded value
  have hM : (4 * 2 ^ (k + 2 + d) * 2 ^ k - 2 ^ (k + 2 + d) + 2 * 2 ^ k : ℝ) =
      ((2 ^ (k + 2 + d + 1) - 2 ^ (d + 1) + 1 : ℤ) : ℝ) * 2 ^ (k + 1) := by
    push_cast
    ring
  refine rnd_eq_of_tie_down h.nearest
    (b := 4 * 2 ^ (k + 2 + d) * 2 ^ k - 2 ^ (k + 2 + d) + 4 * 2 ^ k) ?_ (by linarith) (by ring)
    (fun t ht ↦ ?_) (h.down _ ⟨k, hk, rfl⟩)
  · refine mem_binaryInt_iff.2 ⟨_, k + 1, ?_, by omega, hM.symm⟩
    rw [abs_of_nonneg] <;> rw [pow_succ 2 d] at * <;> rw [pow_succ 2 (k + 2 + d)] <;> linarith
  · have hM' : (2 : ℤ) ^ (k + 2 + d) ≤ 2 ^ (k + 2 + d + 1) - 2 ^ (d + 1) + 1 := by
      rw [pow_succ 2 (k + 2 + d)]
      linarith
    convert half_le_abs_sub ht hM' (k + 1) using 2
    · ring
    · rw [add_mul, ← hM]
      ring

/-- One adversarial step: the running sum loses half a unit, and the correction overshoots it by
as much, so both roundings push the corrected sum upwards. -/
private theorem IsAdversarial.kahanStep_eq (h : IsAdversarial (binaryInt q J hq) q rnd) {k : ℕ}
    (hk : k + 2 ≤ q) (hkJ : k ≤ J) {e x : ℝ} (hy : rnd (x + e) = 2 * 2 ^ k * (2 ^ q + 1)) :
    kahanStep rnd (2 * 2 ^ q * 2 ^ k - 2 ^ q + 2 ^ k, e) x =
      (4 * 2 ^ q * 2 ^ k - 2 ^ q + 2 * 2 ^ k, 2 * 2 ^ k) := by
  have ht : rnd (2 * 2 ^ q * 2 ^ k - 2 ^ q + 2 ^ k + 2 * 2 ^ k * (2 ^ q + 1)) =
      4 * 2 ^ q * 2 ^ k - 2 ^ q + 2 * 2 ^ k := by
    rw [← h.rnd_down hk hkJ]
    ring_nf
  have hc : rnd (2 * 2 ^ q * 2 ^ k - 2 ^ q + 2 ^ k - (4 * 2 ^ q * 2 ^ k - 2 ^ q + 2 * 2 ^ k)) =
      -(2 * 2 ^ k * 2 ^ q) := by
    rw [← h.rnd_neg hkJ]
    ring_nf
  have he : rnd (-(2 * 2 ^ k * 2 ^ q) + 2 * 2 ^ k * (2 ^ q + 1)) = 2 * 2 ^ k := by
    rw [show -(2 * 2 ^ k * 2 ^ q) + 2 * 2 ^ k * (2 ^ q + 1) = (2 * 2 ^ k : ℝ) by ring]
    refine h.nearest.eq_of_mem (mem_binaryInt_iff.2 ⟨1, k + 1, ?_, by omega, by push_cast; ring⟩)
    simpa using one_lt_pow₀ (by norm_num : (1 : ℤ) < 2) (by omega : q + 1 ≠ 0)
  ext
  · rw [kahanStep_fst, hy, ht]
  · rw [kahanStep_snd, hy, ht, hc, he]

/-- What the adversarial data `xs` maintain: the state reached by Kahan's summation in the format
`F`, the exact sum, and the hypotheses of the error bound, for terms that are nonnegative. -/
private structure AdversarialSum (F : FloatingPointFormat) (q : ℕ) (rnd : ℝ → ℝ) (k : ℕ)
    (xs : List ℝ) : Prop where
  foldl : xs.foldl (kahanStep rnd) (0, 0) = (4 * 2 ^ q * 2 ^ k - 2 ^ q + 2 * 2 ^ k, 2 * 2 ^ k)
  sum : xs.sum = 4 * 2 ^ q * 2 ^ k - 2 ^ q + 3
  length : xs.length = k + 2
  mem : ∀ x ∈ xs, 0 ≤ x ∧ x ∈ F.numbers
  range : ∀ (i : ℕ) (hi : i < xs.length),
    ∀ z ∈ kahanStepArgs rnd ((xs.take i).foldl (kahanStep rnd) (0, 0)) xs[i], |z| ≤ F.maxFinite

/-- The operations of a step stay in range when its three exact results are at most
`4 * 2 ^ q * 2 ^ j`. -/
private theorem kahanStepArgs_le (h : (binaryInt q J hq).IsRoundToNearest rnd) {p : ℝ × ℝ} {x : ℝ}
    {j : ℕ} (hj : j + 1 ≤ J) (hp : p.1 ∈ (binaryInt q J hq).numbers)
    (h₁ : |x + p.2| ≤ 4 * 2 ^ q * 2 ^ j) (h₂ : |p.1 + rnd (x + p.2)| ≤ 4 * 2 ^ q * 2 ^ j)
    (h₃ : |p.1 - (kahanStep rnd p x).1| ≤ 4 * 2 ^ q * 2 ^ j) :
    ∀ z ∈ kahanStepArgs rnd p x,
        |z| ≤ (binaryInt q J hq).maxFinite := by
  have hmax : (4 * 2 ^ q * 2 ^ j : ℝ) ≤ (binaryInt q J hq).maxFinite := by
    refine le_of_eq_of_le ?_ (two_pow_mul_two_pow_le_maxFinite (show j + 2 ≤ J + 1 by omega))
    ring
  rw [kahanStep_fst] at h₃
  exact (h.kahanStepArgs_bounded_iff hp).2 ⟨h₁.trans hmax, h₂.trans hmax, h₃.trans hmax⟩

/-- The first two terms `2 ^ q + 1` and `2 ^ (q + 1) + 2`. -/
private theorem IsAdversarial.adversarialSum_zero (h : IsAdversarial (binaryInt q J hq) q rnd)
    (hq₂ : 2 ≤ q) (hJ : 1 ≤ J) :
    AdversarialSum (binaryInt q J hq) q rnd 0 [2 ^ q + 1, 2 * 2 ^ q + 2] := by
  have hH : (2 : ℤ) ≤ 2 ^ q := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hq
  have hH' : (2 : ℝ) ^ 2 ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq₂
  have hlt : |(2 ^ q + 1 : ℤ)| < 2 ^ (q + 1) := by
    rw [abs_of_pos (by positivity), pow_succ]
    linarith
  have hx₀ : (2 ^ q + 1 : ℝ) ∈ (binaryInt q J hq).numbers :=
    mem_binaryInt_iff.2 ⟨2 ^ q + 1, 0, hlt, by omega, by push_cast; ring⟩
  have hx₁ : (2 * 2 ^ q + 2 : ℝ) ∈ (binaryInt q J hq).numbers :=
    mem_binaryInt_iff.2 ⟨2 ^ q + 1, 1, hlt, by omega, by push_cast; ring⟩
  have hy : rnd (2 * 2 ^ q + 2 + 0) = 2 * 2 ^ 0 * (2 ^ q + 1) := by
    rw [add_zero, h.nearest.eq_of_mem hx₁]
    ring
  have hstep : kahanStep rnd (2 ^ q + 1, 0) (2 * 2 ^ q + 2) =
      (4 * 2 ^ q * 2 ^ 0 - 2 ^ q + 2 * 2 ^ 0, 2 * 2 ^ 0) := by
    rw [← h.kahanStep_eq hq₂ (Nat.zero_le _) hy]
    congr 2
    ring
  have hzero := h.nearest.kahanStep_zero hx₀
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, hzero, hstep]
  · simp only [List.sum_cons, List.sum_nil]
    ring
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by positivity, hx₀⟩, by positivity, hx₁⟩
  · rw [show [2 ^ q + 1, 2 * 2 ^ q + 2] = ([] ++ [2 ^ q + 1]) ++ [(2 * 2 ^ q + 2 : ℝ)] from rfl]
    rw [List.forall_take_getElem_append_singleton_iff
      (P := fun l x ↦ ∀ z ∈ kahanStepArgs rnd (l.foldl (kahanStep rnd) (0, 0)) x,
        |z| ≤ (binaryInt q J hq).maxFinite),
      List.forall_take_getElem_append_singleton_iff
      (P := fun l x ↦ ∀ z ∈ kahanStepArgs rnd (l.foldl (kahanStep rnd) (0, 0)) x,
        |z| ≤ (binaryInt q J hq).maxFinite)]
    refine ⟨⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_⟩, ?_⟩
    · refine kahanStepArgs_le h.nearest (j := 0) (by omega) (zero_mem_numbers _) ?_ ?_ ?_ <;>
        simp only [List.foldl_nil, hzero, add_zero, h.nearest.eq_of_mem hx₀] <;>
        rw [abs_le] <;> constructor <;> linarith
    · simp only [List.nil_append, List.foldl_cons, List.foldl_nil, hzero]
      refine kahanStepArgs_le h.nearest (j := 0) (by omega) hx₀ ?_ ?_ ?_ <;>
        simp only [hy, hstep] <;> rw [abs_le] <;> constructor <;> linarith

/-- Appending the term `2 ^ (q + 1) * 2 ^ (k + 1)` performs one more adversarial step. -/
private theorem IsAdversarial.adversarialSum_succ (h : IsAdversarial (binaryInt q J hq) q rnd)
    {k : ℕ} {xs : List ℝ} (hxs : AdversarialSum (binaryInt q J hq) q rnd k xs)
    (hk : k + 3 ≤ q) (hkJ : k + 2 ≤ J) :
    AdversarialSum (binaryInt q J hq) q rnd (k + 1) (xs ++ [2 * 2 ^ q * 2 ^ (k + 1)]) := by
  have hy := h.rnd_add (j := k + 1) (by omega) (by omega)
  have hstate : (4 * 2 ^ q * 2 ^ k - 2 ^ q + 2 * 2 ^ k, 2 * 2 ^ k) =
      ((2 * 2 ^ q * 2 ^ (k + 1) - 2 ^ q + 2 ^ (k + 1), 2 ^ (k + 1)) : ℝ × ℝ) := by
    ext <;> ring
  have hstep := h.kahanStep_eq (by omega) (by omega) hy
  have hmem : (2 * 2 ^ q * 2 ^ (k + 1) - 2 ^ q + 2 ^ (k + 1) : ℝ) ∈ (binaryInt q J hq).numbers := by
    have := h.nearest.mem_numbers (4 * 2 ^ q * 2 ^ k - 2 ^ q + 3 * 2 ^ k)
    rw [h.rnd_down (by omega) (by omega)] at this
    have heq := congrArg Prod.fst hstate
    dsimp only at heq
    rwa [heq] at this
  have hK : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hKH : (2 : ℝ) ^ (k + 1) * 2 ^ 2 ≤ 2 ^ q := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hHK₁ : (2 : ℝ) ^ q ≤ 2 ^ q * 2 ^ (k + 1) := le_mul_of_one_le_right (by positivity) hK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.foldl_append, hxs.foldl, List.foldl_cons, List.foldl_nil, hstate, hstep]
  · rw [List.sum_append, List.sum_singleton, hxs.sum]
    ring
  · rw [List.length_append, List.length_singleton, hxs.length]
  · simp only [List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    · exact hxs.mem x hx
    · refine ⟨by positivity, mem_binaryInt_iff.2 ⟨2 ^ q, k + 2, ?_, by omega, ?_⟩⟩
      · rw [abs_of_pos (by positivity)]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
      · push_cast
        ring
  · refine (List.forall_take_getElem_append_singleton_iff
      (P := fun l x ↦ ∀ z ∈ kahanStepArgs rnd (l.foldl (kahanStep rnd) (0, 0)) x,
        |z| ≤ (binaryInt q J hq).maxFinite)).2
      ⟨hxs.range, ?_⟩
    rw [hxs.foldl, hstate]
    refine kahanStepArgs_le h.nearest (j := k + 1) (by omega) hmem ?_ ?_ ?_ <;>
      simp only [hy, hstep] <;> rw [abs_le] <;> constructor <;> linarith

/-- The adversarial data of every length. -/
private theorem IsAdversarial.exists_adversarialSum (h : IsAdversarial (binaryInt q J hq) q rnd)
    (k : ℕ) (hk : k + 2 ≤ q) (hkJ : k + 1 ≤ J) :
    ∃ xs, AdversarialSum (binaryInt q J hq) q rnd k xs := by
  induction k with
  | zero => exact ⟨_, h.adversarialSum_zero hk (by omega)⟩
  | succ k ih =>
    obtain ⟨xs, hxs⟩ := ih (by omega) (by omega)
    exact ⟨_, h.adversarialSum_succ hxs (by omega) (by omega)⟩

/-- **The adversarial family.** In precision `q + 1`, for `k + 2 ≤ q`, there are a round-to-nearest
function and `k + 3` nonnegative terms of sum `S = 4 * 2 ^ q * 2 ^ k + 3 - 2 * 2 ^ k` for which
Kahan's summation returns `S + 3 (2 ^ (k + 1) - 1)`. -/
private theorem exists_kahanSum_eq_add {k : ℕ} (hq : 1 ≤ q) (hk : k + 2 ≤ q) :
    ∃ (rnd : ℝ → ℝ) (xs : List ℝ), (binaryInt q (k + 2) hq).IsRoundToNearest rnd ∧
      (∀ x ∈ xs, 0 ≤ x ∧ x ∈ (binaryInt q (k + 2) hq).numbers) ∧
      (∀ (i : ℕ) (hi : i < xs.length),
        ∀ z ∈ kahanStepArgs rnd ((xs.take i).foldl (kahanStep rnd) (0, 0)) xs[i],
          |z| ≤ (binaryInt q (k + 2) hq).maxFinite) ∧
      xs.length = k + 3 ∧ xs.sum = 4 * 2 ^ q * 2 ^ k + 3 - 2 * 2 ^ k ∧
      kahanSum rnd xs = 4 * 2 ^ q * 2 ^ k + 4 * 2 ^ k := by
  obtain ⟨rnd, hr, hdown, hup⟩ :=
    (binaryInt q (k + 2) hq).exists_isRoundToNearest_of_tie_rule (downTies q)
  have h : IsAdversarial (binaryInt q (k + 2) hq) q rnd := ⟨hr, hdown, hup⟩
  obtain ⟨xs, hxs⟩ := h.exists_adversarialSum k hk (by omega)
  have hK : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hKH : (2 : ℝ) ^ k * 2 ^ 2 ≤ 2 ^ q := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hKHz : (2 : ℤ) ^ k * 2 ^ 2 ≤ 2 ^ q := by exact_mod_cast hKH
  have hHK : (2 : ℝ) ^ q ≤ 2 ^ q * 2 ^ k := le_mul_of_one_le_right (by positivity) hK
  have hH : (2 ^ q : ℝ) ∈ (binaryInt q (k + 2) hq).numbers :=
    mem_binaryInt_iff.2 ⟨2 ^ q, 0, by
      rw [abs_of_pos (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (by omega), by omega, by push_cast; ring⟩
  -- the last term makes the corrected term equal to `2 ^ q` and the running sum a tie
  have hx : (2 ^ q - 2 * 2 ^ k : ℝ) ∈ (binaryInt q (k + 2) hq).numbers := by
    refine mem_binaryInt_iff.2 ⟨2 ^ q - 2 * 2 ^ k, 0, ?_, by omega, by push_cast; ring⟩
    have : (0 : ℤ) < 2 ^ k := by positivity
    rw [pow_succ, abs_lt]
    constructor <;> linarith
  have hy : rnd (2 ^ q - 2 * 2 ^ k + 2 * 2 ^ k) = 2 ^ q := by
    rw [sub_add_cancel, hr.eq_of_mem hH]
  have ht : rnd (4 * 2 ^ q * 2 ^ k - 2 ^ q + 2 * 2 ^ k + 2 ^ q) =
      4 * 2 ^ q * 2 ^ k + 4 * 2 ^ k := by
    rw [show (4 * 2 ^ q * 2 ^ k - 2 ^ q + 2 * 2 ^ k + 2 ^ q : ℝ) =
      2 * 2 ^ q * 2 ^ (k + 1) + 2 ^ (k + 1) by ring, h.rnd_add (by omega) (by omega)]
    ring
  have hs : (4 * 2 ^ q * 2 ^ k - 2 ^ q + 2 * 2 ^ k : ℝ) ∈ (binaryInt q (k + 2) hq).numbers :=
    h.rnd_down hk (by omega) ▸ hr.mem_numbers _
  refine ⟨rnd, xs ++ [2 ^ q - 2 * 2 ^ k], hr, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton]
    rintro x (hx' | rfl)
    · exact hxs.mem x hx'
    · exact ⟨by linarith, hx⟩
  · refine (List.forall_take_getElem_append_singleton_iff
      (P := fun l x ↦ ∀ z ∈ kahanStepArgs rnd (l.foldl (kahanStep rnd) (0, 0)) x,
        |z| ≤ (binaryInt q (k + 2) hq).maxFinite)).2
      ⟨hxs.range, ?_⟩
    rw [hxs.foldl]
    refine kahanStepArgs_le hr (j := k + 1) (by omega) hs ?_ ?_ ?_ <;>
      simp only [hy, ht, kahanStep_fst] <;> rw [pow_succ, abs_le] <;> constructor <;> linarith
  · rw [List.length_append, List.length_singleton, hxs.length]
  · rw [List.sum_append, List.sum_singleton, hxs.sum]
    ring
  · rw [kahanSum_append_singleton, hxs.foldl, kahanStep_fst, hy, ht]

/-- The parameters of the counterexample: `k + 1` doublings bring the ratio of the error to
`u ∑ xᵢ` above `c`, and the precision `q + 1` makes the second-order term negligible. -/
private theorem exists_parameters {c : ℝ} (hc : c < 3) (C : ℝ) : ∃ k q : ℕ, k + 3 ≤ q ∧
    max c 0 + max C 0 * (k + 4) * (1 / 2) ^ (q + 1) < 3 - 3 * (1 / 2) ^ (k + 2) ∧
      (k + 4 : ℝ) * (1 / 2) ^ (q + 1) ≤ 1 / 2 := by
  -- the ratio `3 (1 - 2 ^ (-(k + 2)))` of the family exceeds `c` for large `k`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 3 * (1 / 2 : ℝ) ^ (k + 2) < 3 - max c 0 := by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ 3 * (1 / 2 : ℝ) ^ (k + 2)) Filter.atTop
        (nhds (3 * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 2)).const_mul 3
    rw [mul_zero] at hlim
    exact (hlim.eventually_lt_const (sub_pos.2 (max_lt hc (by norm_num)))).exists
  -- and the second-order term is negligible in large precision
  have hlim (a : ℝ) : Filter.Tendsto (fun q : ℕ ↦ a * (1 / 2 : ℝ) ^ (q + 1)) Filter.atTop
      (nhds 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)).const_mul a
    rwa [mul_zero] at this
  obtain ⟨q, ⟨hq₁, hq₂⟩, hkq⟩ := (((hlim (max C 0 * (k + 4))).eventually_lt_const
    (sub_pos.2 hk)).and ((hlim (k + 4)).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
    |>.and (Filter.eventually_ge_atTop (k + 3))).exists
  exact ⟨k, q, hkq, by linarith, hq₂.le⟩

/-- **The first-order constant `3` of Kahan's compensated summation is sharp.** For every `c < 3`
and every `C`, the error bound `(c u + C n u²) ∑ |xᵢ|` fails: there are a binary format, a
round-to-nearest function and a list of `n` nonnegative numbers of the format, with
`n u ≤ 1 / 2` and no overflow, for which the error of the computed sum is larger. In particular
no bound `(2u + C n u²) ∑ |xᵢ|` with an absolute constant `C` holds. -/
theorem exists_lt_abs_kahanSum_sub_sum {c : ℝ} (hc : c < 3) (C : ℝ) :
    ∃ (F : FloatingPointFormat) (rnd : ℝ → ℝ) (xs : List ℝ), F.radix = 2 ∧
      F.IsRoundToNearest rnd ∧ (∀ x ∈ xs, 0 ≤ x ∧ x ∈ F.numbers) ∧
      (∀ (i : ℕ) (hi : i < xs.length),
        ∀ z ∈ kahanStepArgs rnd ((xs.take i).foldl (kahanStep rnd) (0, 0)) xs[i],
          |z| ≤ F.maxFinite) ∧
      (xs.length : ℝ) * F.unitRoundoff .nearest ≤ 1 / 2 ∧
      (c * F.unitRoundoff .nearest + C * xs.length * F.unitRoundoff .nearest ^ 2) *
        (xs.map abs).sum < |kahanSum rnd xs - xs.sum| := by
  obtain ⟨k, q, hkq, hq₁, hq₂⟩ := exists_parameters hc C
  obtain ⟨rnd, xs, hr, hmem, hΩ, hlen, hsum, hkahan⟩ :=
    exists_kahanSum_eq_add (k := k + 1) (q := q) (by omega) (by omega)
  refine ⟨_, rnd, xs, rfl, hr, hmem, hΩ, ?_, ?_⟩
  all_goals
    have hu : (binaryInt q (k + 1 + 2) (by omega)).unitRoundoff .nearest = (1 / 2) ^ (q + 1) := by
      rw [unitRoundoff_nearest]
      simp only [binaryInt]
      push_cast
      rw [sub_add_cancel_right, zpow_neg, zpow_natCast, one_div, inv_pow, pow_succ]
      ring
    have hn : (xs.length : ℝ) = k + 4 := by rw [hlen]; push_cast; ring
    rw [hu, hn]
  · exact hq₂
  · have habs : xs.map abs = xs :=
      (List.map_congr_left fun x hx ↦ abs_of_nonneg (hmem x hx).1).trans (List.map_id' xs)
    have hK : (2 : ℝ) ≤ 2 ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k + 1)
    have hKv : (1 / 2 : ℝ) ^ (k + 2) * 2 ^ (k + 1) = 1 / 2 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]
      norm_num
    have hqv : (1 / 2 : ℝ) ^ (q + 1) * 2 ^ q = 1 / 2 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]
      norm_num
    have hS₀ : 0 ≤ xs.sum := List.sum_nonneg fun x hx ↦ (hmem x hx).1
    have hv : (0 : ℝ) < (1 / 2) ^ (q + 1) := by positivity
    set K : ℝ := 2 ^ (k + 1)
    set v : ℝ := (1 / 2) ^ (q + 1)
    have hvS : v * xs.sum ≤ 2 * K := by
      calc v * xs.sum ≤ v * (4 * 2 ^ q * K) := by
            gcongr
            linarith
        _ = 2 * K := by linear_combination 4 * K * hqv
    rw [habs, hkahan]
    calc (c * v + C * (k + 4) * v ^ 2) * xs.sum
        ≤ (max c 0 * v + max C 0 * (k + 4) * v ^ 2) * xs.sum := by
          gcongr
          exacts [le_max_left _ _, le_max_left _ _]
      _ = (max c 0 + max C 0 * (k + 4) * v) * (v * xs.sum) := by ring
      _ ≤ (max c 0 + max C 0 * (k + 4) * v) * (2 * K) := by gcongr
      _ < (3 - 3 * (1 / 2) ^ (k + 2)) * (2 * K) := by
        gcongr
      _ = 4 * 2 ^ q * K + 4 * K - xs.sum := by
        rw [hsum]
        linear_combination -6 * hKv
      _ ≤ _ := le_abs_self _

end FloatingPointFormat

end TauCeti
