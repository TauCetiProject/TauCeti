/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Pow.Summable

/-!
# Shifted `p`-series

The weights `(1 + |n|) ^ r` are summable over `n : ℤ` for `r < -1`. This is the form in which the
`p`-series enters weighted sequence spaces. It follows from Mathlib's `Real.summable_abs_int_rpow`
(the unshifted series `∑ |n| ^ (-b)` for `1 < b`) by the general comparison
`Summable.const_add_rpow`: shifting a base that is positive outside a finite set by a constant
keeps a summable family of nonpositive powers summable.

For real translates of the naturals, `Real.summable_one_div_nat_add_pow_iff` gives the exact
convergence criterion for reciprocal natural powers.
`TauCeti.hasSum_one_div_sub_pow_add_one_div_add_pow` uses this criterion to split the paired
series into the nearest term and the remaining paired tail. In `ℝ≥0`,
`NNReal.summable_one_div_nat_add_one_rpow_iff` is the criterion for real powers of `1 / (n + 1)`.

A nonnegative sequence bounded by `E (m + n₀) ^ (e - s)` with `e ≤ 0 < 1 < s` has shifted tails
`∑ᵢ b (i + t)` of order `(t + n₀) ^ e`. In particular the tails `∑ᵢ (i + k)^{-(N + 2)}` of the
`p`-series with a natural exponent `N + 2` are `O(k^{-N})`.

## Main results

* `NNReal.summable_one_div_nat_add_one_rpow_iff` — `∑ n : ℕ, (1 / (n + 1)) ^ r` converges in `ℝ≥0`
  exactly when `1 < r`.
* `TauCeti.summable_one_add_abs_int_rpow` — `∑ n : ℤ, (1 + |n|) ^ r` converges for `r < -1`.
* `TauCeti.tsum_nat_add_le_of_le_rpow` — a nonnegative sequence bounded by `E (m + n₀) ^ (e - s)`
  with `e ≤ 0` and `1 < s` has shifted tails `∑ᵢ b (i + t) ≤ E S (t + n₀) ^ e`.
* `TauCeti.tsum_inv_natCast_add_pow_le` — the tails `∑ᵢ (i + k)^{-(N + 2)}` of the `p`-series with
  natural exponent `N + 2` are at most `(∑ᵢ (i + 1)^{-2}) k^{-N}` for `k ≥ 1`.
-/

public section

open Filter Set

namespace Real

/-- The reciprocal natural-power series of any real translate of the naturals
is summable exactly when its exponent exceeds one. -/
theorem summable_one_div_nat_add_pow_iff (a : ℝ) {k : ℕ} :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + a) ^ k) ↔ 1 < k := by
  have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + a) ^ k) =ᶠ[atTop]
      (fun n : ℕ ↦ 1 / |(n : ℝ) + a| ^ (k : ℝ)) := by
    filter_upwards [eventually_gt_atTop ⌈|a|⌉₊] with n hn
    have hna : |a| < (n : ℝ) := Nat.lt_of_ceil_lt hn
    rw [abs_of_pos (by linarith [neg_abs_le a]), rpow_natCast]
  rw [summable_congr_atTop heq, summable_one_div_nat_add_rpow]
  norm_cast

end Real

namespace NNReal

/-- The `p`-series test for the coefficients `1 / (n + 1)` in `ℝ≥0`: `Σ (1 / (n + 1))^r` converges
exactly when `1 < r`. -/
theorem summable_one_div_nat_add_one_rpow_iff {r : ℝ} :
    Summable (fun n : ℕ ↦ (1 / (n + 1) : ℝ≥0) ^ r) ↔ 1 < r := by
  simpa [NNReal.inv_rpow] using
    (NNReal.summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ≥0) ^ r)⁻¹) 1).trans
      NNReal.summable_rpow_inv

end NNReal

namespace TauCeti

/-- The paired reciprocal-power series converges for every shift when `k > 1`. Its sum
splits into the term at `1 - |t|` and the paired tail with successive starting indices. -/
theorem hasSum_one_div_sub_pow_add_one_div_add_pow {k : ℕ} (hk : 1 < k) (t : ℝ) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 - t) ^ k + 1 / ((n : ℝ) + 1 + t) ^ k)
      (1 / (1 - |t|) ^ k +
        ∑' n : ℕ, (1 / ((n : ℝ) + 1 + |t|) ^ k + 1 / ((n : ℝ) + 2 - |t|) ^ k)) := by
  have heven (n : ℕ) :
      1 / ((n : ℝ) + 1 - t) ^ k + 1 / ((n : ℝ) + 1 + t) ^ k =
        1 / ((n : ℝ) + 1 - |t|) ^ k + 1 / ((n : ℝ) + 1 + |t|) ^ k := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · simp only [abs_of_neg h, sub_eq_add_neg, neg_neg]
      exact add_comm _ _
  have hminus : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 - |t|) ^ k) := by
    simpa only [add_sub_assoc] using (Real.summable_one_div_nat_add_pow_iff (1 - |t|)).mpr hk
  have hplus : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 + |t|) ^ k) := by
    simpa only [add_assoc] using (Real.summable_one_div_nat_add_pow_iff (1 + |t|)).mpr hk
  convert ((hminus.add hplus).hasSum.congr_fun fun n ↦ heven n) using 1
  symm
  rw [hminus.tsum_add hplus, hminus.tsum_eq_zero_add, add_assoc]
  simp only [Nat.cast_zero, zero_add]
  congr 1
  have hshift : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1 - |t|) ^ k) :=
    hminus.comp_injective Nat.succ_injective
  rw [← hshift.tsum_add hplus]
  refine tsum_congr fun n ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  exact add_comm _ _

/-- The weights `(1 + |n|) ^ r` are summable over `ℤ` for `r < -1`. -/
theorem summable_one_add_abs_int_rpow {r : ℝ} (hr : r < -1) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ r := by
  have h := Real.summable_abs_int_rpow (b := -r) (by linarith)
  rw [neg_neg] at h
  exact h.const_add_rpow (by linarith) ((Filter.eventually_cofinite_ne 0).mono fun n hn ↦
    abs_pos.2 (Int.cast_ne_zero.2 hn)) 1

/-- **Shifted tails dominated by shifted powers.** If `0 ≤ b m ≤ E (m + n₀) ^ (e - s)` with
`e ≤ 0` and `1 < s`, then for every `t` with `0 < t + n₀` the shifted tail satisfies
`∑ᵢ b (i + t) ≤ E S (t + n₀) ^ e`, where `S = ∑ₘ (m + n₀) ^ (-s)`. -/
theorem tsum_nat_add_le_of_le_rpow {b : ℕ → ℝ} {E e s : ℝ} {n₀ : ℕ} (hE : 0 ≤ E) (he : e ≤ 0)
    (hs : 1 < s) (hb0 : ∀ m, 0 ≤ b m) (hb : ∀ m, b m ≤ E * ((m + n₀ : ℕ) : ℝ) ^ (e - s))
    {t : ℕ} (ht : 0 < t + n₀) :
    ∑' i : ℕ, b (i + t) ≤
      E * (∑' m : ℕ, ((m + n₀ : ℕ) : ℝ) ^ (-s)) * ((t + n₀ : ℕ) : ℝ) ^ e := by
  have hsumm₂ : Summable fun m : ℕ ↦ ((m + n₀ : ℕ) : ℝ) ^ (-s) :=
    (summable_nat_add_iff n₀).2 (Real.summable_nat_rpow.2 (by linarith))
  have hbs : Summable b := (((summable_nat_add_iff n₀).2
    (Real.summable_nat_rpow.2 (by linarith))).mul_left E).of_nonneg_of_le hb0 hb
  have hshift : Summable fun i : ℕ ↦ ((i + t + n₀ : ℕ) : ℝ) ^ (-s) :=
    (summable_nat_add_iff t).2 hsumm₂
  -- `(i + t + n₀) ^ e ≤ (t + n₀) ^ e` since `e ≤ 0`
  have hbound (i : ℕ) :
      b (i + t) ≤ E * ((t + n₀ : ℕ) : ℝ) ^ e * ((i + t + n₀ : ℕ) : ℝ) ^ (-s) := by
    have hX : (0 : ℝ) < ((i + t + n₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i + t + n₀)
    refine (hb (i + t)).trans ?_
    rw [sub_eq_add_neg, Real.rpow_add hX, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ht) (Nat.cast_le.2 (by omega)) he) hE)
      (by positivity)
  calc _ ≤ ∑' i : ℕ, E * ((t + n₀ : ℕ) : ℝ) ^ e * ((i + t + n₀ : ℕ) : ℝ) ^ (-s) :=
        ((summable_nat_add_iff t).2 hbs).tsum_le_tsum hbound (hshift.mul_left _)
    _ ≤ E * ((t + n₀ : ℕ) : ℝ) ^ e * ∑' m : ℕ, ((m + n₀ : ℕ) : ℝ) ^ (-s) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hshift.tsum_le_tsum_of_inj (· + t) (add_left_injective t)
          (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsumm₂) (by positivity)
    _ = _ := by ring

/-- **Tails of `∑ k^{-(N + 2)}` are `O(k^{-N})`.** For `k ≥ 1`,
`∑ᵢ (i + k)^{-(N + 2)} ≤ (∑ᵢ (i + 1)^{-2}) k^{-N}`. This is
`TauCeti.tsum_nat_add_le_of_le_rpow` for `b m = (m + 1)^{-(N + 2)}` and the shift `k - 1`. -/
theorem tsum_inv_natCast_add_pow_le (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑' i : ℕ, (((i + k : ℕ) : ℝ) ^ (N + 2))⁻¹ ≤
      (∑' i : ℕ, (((i : ℝ) + 1) ^ 2)⁻¹) * ((k : ℝ) ^ N)⁻¹ := by
  have hinv (x : ℝ) (hx : 0 ≤ x) (p : ℕ) : (x ^ p)⁻¹ = x ^ (-(p : ℝ)) := by
    rw [Real.rpow_neg hx, Real.rpow_natCast]
  have h := tsum_nat_add_le_of_le_rpow (b := fun m ↦ (((m + 1 : ℕ) : ℝ) ^ (N + 2))⁻¹) (E := 1)
    (e := -N) (s := 2) (n₀ := 1) zero_le_one (by simp) one_lt_two (fun m ↦ by positivity)
    (fun m ↦ le_of_eq (by rw [one_mul, hinv _ (by positivity)]; congr 1; push_cast; ring))
    (t := k - 1) (by omega)
  have hk' : k - 1 + 1 = k := by omega
  simp only [one_mul, Nat.add_assoc, hk'] at h
  refine h.trans_eq ?_
  rw [hinv _ (by positivity)]
  congr 1
  exact tsum_congr fun i ↦ by rw [hinv _ (by positivity) 2]; push_cast; rfl

end TauCeti
