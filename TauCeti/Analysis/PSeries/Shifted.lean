/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Shifted `p`-series

The weights `(1 + |n|) ^ r` are summable over `n : ℤ` for `r < -1`. This is the form in which the
`p`-series enters weighted sequence spaces. It follows from Mathlib's `Real.summable_abs_int_rpow`
(the unshifted series `∑ |n| ^ (-b)` for `1 < b`) by the general comparison
`Summable.const_add_rpow`: shifting a base that is positive outside a finite set by a constant
keeps a summable family of nonpositive powers summable.

Mathlib's criterion for `∑ n ^ s` holds verbatim for the shifted series `∑ (n + a) ^ s` with a
natural number `a` (`Real.summable_nat_add_rpow_iff`).

For real translates of the naturals, `Real.summable_one_div_nat_add_pow_iff` gives the exact
convergence criterion for reciprocal natural powers.
`TauCeti.hasSum_one_div_sub_pow_add_one_div_add_pow` uses this criterion to split the paired
series into the nearest term and the remaining paired tail. In `ℝ≥0`,
`NNReal.summable_one_div_nat_add_one_rpow_iff` is the criterion for real powers of `1 / (n + 1)`.

A sequence bounded on `m ≥ t` by `E (m + n₀) ^ (e - s)` with `0 ≤ E`, `e ≤ 0`, and `1 < s` has
shifted `tsum` tails `∑' i, b (i + t)` bounded by `E S (t + n₀) ^ e` (where Lean's `tsum` is `0`
for nonsummable tails; the inequality does not establish summability). In particular the tails
`∑ᵢ (i + k)^{-(N + 2)}` of the `p`-series with a natural exponent `N + 2` are `O(k^{-N})`.

In a normed division ring, the shifted `p`-series `∑ k, ‖((k + 1) ^ n)⁻¹‖` converges if and only
if `1 < n` under `[NormSMulClass ℤ 𝕜]`, and along any nontrivial arithmetic progression `w + v n`
the norms `‖(w + v n) ^ (-k)‖` are not summable for any integer `k < 2`.

For complex shifts, the terms `c / (k + w) ^ p` with `‖w‖ ≤ R` are at most `‖c‖ 2ᵖ / kᵖ` once
`k ≥ 2R`, so for `p ≥ 2` the series `∑ₖ c / (k + w) ^ p` converges uniformly on bounded sets.
Its summands use Lean's convention `x / 0 = 0` at the poles `w = -k`.

## Main results

* `Real.summable_nat_add_rpow_iff` — for `a : ℕ`, `∑ n : ℕ, (n + a) ^ s` converges exactly when
  `s < -1`.
* `Real.summable_one_div_nat_add_pow_iff` — `∑ n : ℕ, 1 / (n + a) ^ k` converges exactly when
  `1 < k`; `Real.summable_div_natCast_add_one_pow_three` is the cubic case `∑ c / (n + 1) ^ 3`.
* `Real.not_summable_div_natCast_add` — the shifted harmonic series `∑ n : ℕ, d / (n + a)` diverges
  for `d ≠ 0`.
* `Real.summable_one_div_mul_nat_add_pow_iff` — for `a ≠ 0`, `∑ n : ℕ, 1 / (a n + b) ^ k`
  converges exactly when `1 < k`.
* `Real.tsum_ofReal_div_two_mul_natCast_add_one_sq_le` — the confidences `δ / (2 (k + 1)²)` of
  a countable union bound add up to at most `δ`.
* `NNReal.summable_one_div_nat_add_one_rpow_iff` — `∑ n : ℕ, (1 / (n + 1)) ^ r` converges in `ℝ≥0`
  exactly when `1 < r`.
* `TauCeti.summable_one_add_abs_int_rpow` — `∑ n : ℤ, (1 + |n|) ^ r` converges for `r < -1`.
* `TauCeti.summable_norm_comp_add_int_mul` — a function that is `O(|x| ^ (-b))` at infinity,
  `b > 1`, is absolutely summable along every arithmetic progression `a + n c` with `c ≠ 0`.
* `TauCeti.tsum_nat_add_le_of_le_rpow` — a sequence bounded on `m ≥ t` by `E (m + n₀) ^ (e - s)`
  with `0 ≤ E`, `e ≤ 0`, `1 < s`, and `0 < t + n₀` has shifted `tsum` tail
  `∑' i, b (i + t) ≤ E S (t + n₀) ^ e` (using Lean's `tsum`, which is `0` for nonsummable tails).
* `TauCeti.tsum_Ioi_le_of_le_rpow` — the same `tsum` bound over `Set.Ioi n` for a sequence
  bounded on `m > n` (likewise using Lean's `tsum`, without asserting summability).
* `TauCeti.tsum_inv_natCast_add_pow_le` — the tails `∑ᵢ (i + k)^{-(N + 2)}` of the `p`-series with
  natural exponent `N + 2` are at most `(∑ᵢ (i + 1)^{-2}) k^{-N}` for `k ≥ 1`.
* `TauCeti.summable_norm_inv_natCast_add_one_zpow_iff` — `∑ k : ℕ, ‖((k + 1) ^ n)⁻¹‖` converges
  in a normed division ring with `[NormSMulClass ℤ 𝕜]` if and only if `1 < n`.
* `TauCeti.not_summable_norm_zpow_neg_add_mul` — along a nontrivial arithmetic progression
  `w + v n` in a normed division ring, the norms of `(w + v n) ^ (-k)` are not summable for any
  integer `k < 2`.
* `TauCeti.norm_div_natCast_add_pow_le`, `TauCeti.hasSumUniformlyOn_div_natCast_add_pow`: the
  bound `‖c / (k + w) ^ p‖ ≤ ‖c‖ 2ᵖ / kᵖ` for `‖w‖ ≤ R ≤ k / 2`, and uniform convergence of
  `∑ₖ c / (k + w) ^ p` on bounded sets for `p ≥ 2`.
-/

public section

open Filter Set Topology

namespace Real

/-- The Riemann series `∑ (n + a) ^ s` shifted by a natural number `a` converges exactly when
`s < -1`. -/
theorem summable_nat_add_rpow_iff {a : ℕ} {s : ℝ} :
    Summable (fun n : ℕ ↦ ((n + a : ℕ) : ℝ) ^ s) ↔ s < -1 :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ s) a).trans summable_nat_rpow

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

/-- The harmonic series shifted by a real number `a`, with constant numerator `d ≠ 0`, diverges. -/
theorem not_summable_div_natCast_add {d : ℝ} (hd : d ≠ 0) (a : ℝ) :
    ¬Summable fun n : ℕ ↦ d / ((n : ℝ) + a) := by
  simpa [div_eq_mul_inv, summable_mul_left_iff hd] using
    (summable_one_div_nat_add_pow_iff a (k := 1)).not

/-- The reciprocal natural-power series of a real arithmetic progression `a n + b` with `a ≠ 0`
is summable exactly when its exponent exceeds one. -/
theorem summable_one_div_mul_nat_add_pow_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) {k : ℕ} :
    Summable (fun n : ℕ ↦ 1 / (a * n + b) ^ k) ↔ 1 < k := by
  have h (n : ℕ) : 1 / (a * n + b) ^ k = (a ^ k)⁻¹ * (1 / ((n : ℝ) + b / a) ^ k) := by
    rw [show a * n + b = a * (n + b / a) by field_simp, mul_pow, one_div, one_div, mul_inv]
  simp_rw [h]
  rw [summable_mul_left_iff (inv_ne_zero (pow_ne_zero k ha)), summable_one_div_nat_add_pow_iff]

/-- The shifted cubic series `∑ₙ c / (n + 1)³` converges. -/
theorem summable_div_natCast_add_one_pow_three (c : ℝ) :
    Summable fun n : ℕ ↦ c / ((n : ℝ) + 1) ^ 3 := by
  simpa only [mul_one_div] using
    ((summable_one_div_nat_add_pow_iff 1).2 (by norm_num : 1 < 3)).mul_left c

/-- **A confidence schedule for countable union bounds.** The confidences `δ / (2 (k + 1)²)`,
`k : ℕ`, add up to at most `δ`, since `∑ 1 / (k + 1)² ≤ 2` (Mathlib's `sum_Ioo_inv_sq_le`). -/
theorem tsum_ofReal_div_two_mul_natCast_add_one_sq_le (δ : ℝ) :
    ∑' k : ℕ, ENNReal.ofReal (δ / (2 * ((k : ℝ) + 1) ^ 2)) ≤ ENNReal.ofReal δ := by
  rcases le_total δ 0 with hδ | hδ
  · -- For `δ ≤ 0` every term is `0`.
    have h0 (k : ℕ) : ENNReal.ofReal (δ / (2 * ((k : ℝ) + 1) ^ 2)) = 0 :=
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hδ (by positivity))
    simp [h0]
  refine ENNReal.tsum_le_of_sum_range_le fun m ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ k ∈ Finset.range m, (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1)
    rw [← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_eq_sum_range] at h
    simpa [add_comm] using h
  calc ∑ k ∈ Finset.range m, δ / (2 * ((k : ℝ) + 1) ^ 2)
      = δ / 2 * ∑ k ∈ Finset.range m, (((k : ℝ) + 1) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp
    _ ≤ δ / 2 * 2 := by gcongr
    _ = δ := by ring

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

/-- **Shifted tails dominated by shifted powers.** If `b m ≤ E (m + n₀) ^ (e - s)` for all
`m ≥ t`, with `0 ≤ E`, `e ≤ 0`, `1 < s`, and `0 < t + n₀`, then Lean's `tsum` satisfies
`∑' i, b (i + t) ≤ E S (t + n₀) ^ e`, where `S = ∑' m, (m + n₀) ^ (-s)`. This inequality concerns
Lean's `tsum` (which is `0` for nonsummable tails) and does not establish summability. -/
theorem tsum_nat_add_le_of_le_rpow {b : ℕ → ℝ} {E e s : ℝ} {n₀ : ℕ} (hE : 0 ≤ E) (he : e ≤ 0)
    (hs : 1 < s) {t : ℕ} (ht : 0 < t + n₀)
    (hb : ∀ m, t ≤ m → b m ≤ E * ((m + n₀ : ℕ) : ℝ) ^ (e - s)) :
    ∑' i : ℕ, b (i + t) ≤
      E * (∑' m : ℕ, ((m + n₀ : ℕ) : ℝ) ^ (-s)) * ((t + n₀ : ℕ) : ℝ) ^ e := by
  by_cases hbs : Summable fun i : ℕ ↦ b (i + t)
  · have hsumm₂ : Summable fun m : ℕ ↦ ((m + n₀ : ℕ) : ℝ) ^ (-s) :=
      Real.summable_nat_add_rpow_iff.2 (by linarith)
    have hshift : Summable fun i : ℕ ↦ ((i + t + n₀ : ℕ) : ℝ) ^ (-s) :=
      (summable_nat_add_iff t).2 hsumm₂
    -- `(i + t + n₀) ^ e ≤ (t + n₀) ^ e` since `e ≤ 0`
    have hbound (i : ℕ) :
        b (i + t) ≤ E * ((t + n₀ : ℕ) : ℝ) ^ e * ((i + t + n₀ : ℕ) : ℝ) ^ (-s) := by
      have hX : (0 : ℝ) < ((i + t + n₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i + t + n₀)
      refine (hb (i + t) (by omega)).trans ?_
      rw [sub_eq_add_neg, Real.rpow_add hX, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ht) (Nat.cast_le.2 (by omega)) he) hE)
        (by positivity)
    calc _ ≤ ∑' i : ℕ, E * ((t + n₀ : ℕ) : ℝ) ^ e * ((i + t + n₀ : ℕ) : ℝ) ^ (-s) :=
          hbs.tsum_le_tsum hbound (hshift.mul_left _)
      _ ≤ E * ((t + n₀ : ℕ) : ℝ) ^ e * ∑' m : ℕ, ((m + n₀ : ℕ) : ℝ) ^ (-s) := by
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (hshift.tsum_le_tsum_of_inj (· + t) (add_left_injective t)
            (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsumm₂) (by positivity)
      _ = _ := by ring
  · rw [tsum_eq_zero_of_not_summable hbs]
    exact mul_nonneg (mul_nonneg hE (tsum_nonneg fun _ ↦ by positivity)) (by positivity)

/-- **Tails dominated by shifted powers.** If `b m ≤ E * (m + n₀) ^ (e - s)` for all `m > n`,
with `0 ≤ E`, `e ≤ 0`, and `1 < s`, then Lean's `tsum` satisfies
`∑' m : Set.Ioi n, b m ≤ E * S * (n + 1 + n₀) ^ e`, where `S = ∑' m, (m + n₀) ^ (-s)`. This
inequality concerns Lean's `tsum` (which is `0` for nonsummable tails) and does not establish
summability. -/
theorem tsum_Ioi_le_of_le_rpow {b : ℕ → ℝ} {E e s : ℝ} {n₀ n : ℕ} (hE : 0 ≤ E) (he : e ≤ 0)
    (hs : 1 < s) (hb : ∀ m, n < m → b m ≤ E * ((m + n₀ : ℕ) : ℝ) ^ (e - s)) :
    ∑' m : Set.Ioi n, b m ≤
      E * (∑' m : ℕ, ((m + n₀ : ℕ) : ℝ) ^ (-s)) * ((n + 1 + n₀ : ℕ) : ℝ) ^ e := by
  rw [tsum_Ioi_eq_tsum_nat_add]
  exact tsum_nat_add_le_of_le_rpow hE he hs (t := n + 1) (by omega) fun m hm ↦ hb m (by omega)

/-- **Tails of `∑ k^{-(N + 2)}` are `O(k^{-N})`.** For `k ≥ 1`,
`∑ᵢ (i + k)^{-(N + 2)} ≤ (∑ᵢ (i + 1)^{-2}) k^{-N}`. This is
`TauCeti.tsum_nat_add_le_of_le_rpow` for `b m = (m + 1)^{-(N + 2)}` and the shift `k - 1`. -/
theorem tsum_inv_natCast_add_pow_le (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑' i : ℕ, (((i + k : ℕ) : ℝ) ^ (N + 2))⁻¹ ≤
      (∑' i : ℕ, (((i : ℝ) + 1) ^ 2)⁻¹) * ((k : ℝ) ^ N)⁻¹ := by
  have hinv (x : ℝ) (hx : 0 ≤ x) (p : ℕ) : (x ^ p)⁻¹ = x ^ (-(p : ℝ)) := by
    rw [Real.rpow_neg hx, Real.rpow_natCast]
  have h := tsum_nat_add_le_of_le_rpow (b := fun m ↦ (((m + 1 : ℕ) : ℝ) ^ (N + 2))⁻¹) (E := 1)
    (e := -N) (s := 2) (n₀ := 1) zero_le_one (by simp) one_lt_two (t := k - 1) (by omega)
    fun m _ ↦ le_of_eq (by rw [one_mul, hinv _ (by positivity)]; congr 1; push_cast; ring)
  have hk' : k - 1 + 1 = k := by omega
  simp only [one_mul, Nat.add_assoc, hk'] at h
  refine h.trans_eq ?_
  rw [hinv _ (by positivity)]
  congr 1
  exact tsum_congr fun i ↦ by rw [hinv _ (by positivity) 2]; push_cast; rfl

/-- **The shifted `p`-series in a normed division ring.** For an integer exponent `n` and a normed
division ring `𝕜` satisfying `[NormSMulClass ℤ 𝕜]`, the norms of the reciprocals `((k + 1) ^ n)⁻¹`
are summable over `k : ℕ` if and only if `1 < n`. -/
theorem summable_norm_inv_natCast_add_one_zpow_iff (𝕜 : Type*) [NormedDivisionRing 𝕜]
    [NormSMulClass ℤ 𝕜] {n : ℤ} :
    Summable (fun k : ℕ ↦ ‖((k + 1 : 𝕜) ^ n)⁻¹‖) ↔ 1 < n := by
  have heq (k : ℕ) : ‖((k + 1 : 𝕜) ^ n)⁻¹‖ = ((k + 1 : ℕ) : ℝ) ^ (-(n : ℝ)) := by
    rw [norm_inv, norm_zpow, ← Nat.cast_add_one, norm_natCast, Real.rpow_neg (Nat.cast_nonneg _),
      Real.rpow_intCast]
  simp_rw [heq, Real.summable_nat_add_rpow_iff]
  norm_cast
  omega

/-- Along a nontrivial arithmetic progression `w + v n` (`w ≠ 0 ∨ v ≠ 0`) in a normed division
ring, the norms of the powers `(w + v n) ^ (-k)` are not summable for any integer `k < 2`. -/
theorem not_summable_norm_zpow_neg_add_mul {𝕜 : Type*} [NormedDivisionRing 𝕜]
    {k : ℤ} (hk : k < 2) {w v : 𝕜} (h : w ≠ 0 ∨ v ≠ 0) :
    ¬ Summable fun n : ℕ ↦ ‖(w + v * n) ^ (-k)‖ := by
  intro h1
  have hlim := h1.tendsto_atTop_zero
  have hstep (n : ℕ) : (w + v * ((n + 1 : ℕ) : 𝕜)) - (w + v * n) = v := by
    rw [Nat.cast_add_one, mul_add, mul_one, ← add_assoc, add_sub_cancel_left]
  rcases lt_or_eq_of_le (show k ≤ 1 by omega) with hk0 | rfl
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = m := ⟨(-k).toNat, by omega⟩
    have h0 : Tendsto (fun n : ℕ ↦ w + v * n) atTop (𝓝 0) :=
      tendsto_of_dist_pow_le_of_tendsto_zero (n := m) (.of_forall fun n ↦ by
        simp [dist_zero_right, hm, zpow_natCast, norm_pow]) hlim
    have hv : v = 0 := tendsto_nhds_unique tendsto_const_nhds <| by
      simpa only [hstep, sub_self] using ((tendsto_add_atTop_iff_nat 1).2 h0).sub h0
    have hw : w = 0 := tendsto_nhds_unique tendsto_const_nhds <| by
      simpa only [hv, zero_mul, add_zero] using h0
    exact h.elim (· hw) (· hv)
  · rcases eq_or_ne v 0 with rfl | hv
    · simp only [zero_mul, add_zero, zpow_neg_one, norm_inv] at hlim
      exact inv_ne_zero (norm_ne_zero_iff.mpr (h.resolve_right (not_not.mpr rfl)))
        (tendsto_nhds_unique tendsto_const_nhds hlim)
    set C : ℝ := ‖w‖ + ‖v‖ + 1
    have hC : 0 < C := by positivity
    have hpair (m : ℕ) : (1 / (2 * C)) / ((m : ℝ) + 1) ≤
        ‖(w + v * (2 * m : ℕ)) ^ (-1 : ℤ)‖ + ‖(w + v * (2 * m + 1 : ℕ)) ^ (-1 : ℤ)‖ := by
      have hle_j (j : ℕ) (hj : j ≤ 2 * m + 1) (hj0 : w + v * j ≠ 0) :
          (1 / (2 * C)) / ((m : ℝ) + 1) ≤ ‖(w + v * j) ^ (-1 : ℤ)‖ := by
        have hnj : ‖(j : 𝕜)‖ ≤ j := by
          simpa only [nsmul_one, norm_one, mul_one] using
            (norm_nsmul_le : ‖j • (1 : 𝕜)‖ ≤ j * ‖(1 : 𝕜)‖)
        have htri : ‖w + v * j‖ ≤ ‖w‖ + ‖v‖ * j :=
          (norm_add_le w (v * j)).trans (add_le_add_right (by rw [norm_mul]; gcongr) _)
        rw [div_div, zpow_neg_one, norm_inv, one_div]
        refine inv_anti₀ (norm_pos_iff.mpr hj0) ?_
        nlinarith [norm_nonneg w, norm_nonneg v, (j.cast_nonneg : (0 : ℝ) ≤ j),
          show (j : ℝ) ≤ 2 * m + 1 by exact_mod_cast hj]
      by_cases h0 : w + v * (2 * m : ℕ) = 0
      · refine le_add_of_nonneg_of_le (norm_nonneg _) (hle_j _ le_rfl fun h1' ↦ hv ?_)
        simpa only [h0, h1', sub_self] using (hstep (2 * m)).symm
      · exact le_add_of_le_of_nonneg (hle_j _ (by omega) h0) (norm_nonneg _)
    exact Real.not_summable_div_natCast_add (d := 1 / (2 * C)) (by positivity) 1 <|
      ((h1.comp_injective (mul_right_injective₀ two_ne_zero)).add
        (h1.comp_injective (fun _ _ hab ↦ by dsimp at hab; omega :
          Function.Injective fun m ↦ 2 * m + 1))).of_nonneg_of_le
        (fun _ ↦ by positivity) hpair

/-- **Terms of a shifted complex `p`-series.** For `‖w‖ ≤ R` and `2R ≤ k`, the term
`c / (k + w) ^ p` has norm at most `‖c‖ 2ᵖ / kᵖ`. For `k = 0` the hypotheses force `w = 0`, and
both sides are `‖c‖` for `p = 0` and `0` otherwise, by the conventions `0 ^ 0 = 1` and
`x / 0 = 0`. -/
theorem norm_div_natCast_add_pow_le (c : ℂ) (p : ℕ) {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) {k : ℕ}
    (hk : 2 * R ≤ k) : ‖c / ((k : ℂ) + w) ^ p‖ ≤ ‖c‖ * 2 ^ p * (1 / (k : ℝ) ^ p) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hw0 : w = 0 := norm_le_zero_iff.1 (by simp at hk; linarith)
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · simp [hw0, zero_pow hp.ne']
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hnorm : (k : ℝ) / 2 ≤ ‖(k : ℂ) + w‖ := by
    linarith [Complex.sub_norm_le_norm_natCast_add k w]
  have hpow : ((k : ℝ) / 2) ^ p ≤ ‖(k : ℂ) + w‖ ^ p := pow_le_pow_left₀ (by positivity) hnorm p
  rw [norm_div, norm_pow, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  calc (‖(k : ℂ) + w‖ ^ p)⁻¹ ≤ (((k : ℝ) / 2) ^ p)⁻¹ := inv_anti₀ (pow_pos (half_pos hk0) p) hpow
    _ = 2 ^ p * (1 / (k : ℝ) ^ p) := by rw [div_pow, inv_div, one_div, div_eq_mul_inv]

/-- **Uniform convergence of a shifted complex `p`-series.** For `p ≥ 2`, the series
`∑ₖ c / (k + w) ^ p` converges uniformly on every bounded set `K`, with Lean's summands, which are
`0` at the poles `w = -k`. -/
theorem hasSumUniformlyOn_div_natCast_add_pow (c : ℂ) {p : ℕ} (hp : 2 ≤ p) {K : Set ℂ} {R : ℝ}
    (hK : ∀ w ∈ K, ‖w‖ ≤ R) :
    HasSumUniformlyOn (fun (k : ℕ) w ↦ c / ((k : ℂ) + w) ^ p)
      (fun w ↦ ∑' k : ℕ, c / ((k : ℂ) + w) ^ p) K := by
  apply HasSumUniformlyOn.of_norm_le_summable_eventually
    (((Real.summable_one_div_nat_pow (p := p)).2 (by omega)).mul_left (‖c‖ * 2 ^ p))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop ⌈2 * R⌉₊] with k hk w hw
  exact norm_div_natCast_add_pow_le c p (hK w hw) (Nat.ceil_le.1 hk)

open Asymptotics in
/-- A function on `ℝ` that is `O(|x| ^ (-b))` at infinity, with `1 < b`, is absolutely summable
along every arithmetic progression `a + n c` with nonzero step `c`. -/
theorem summable_norm_comp_add_int_mul {E : Type*} [SeminormedAddGroup E] {g : ℝ → E}
    {b : ℝ} (hb : 1 < b) (hg : g =O[cocompact ℝ] (|·| ^ (-b))) (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Summable fun n : ℤ ↦ ‖g (a + n * c)‖ :=
  -- Norms are nonnegative, so `‖‖y‖‖ = ‖y‖` and the norms inherit the decay of `g`.
  summable_of_isBigO (Real.summable_abs_int_rpow hb) <| isBigO_iff.2 <| by
    simpa only [Real.norm_of_nonneg (norm_nonneg _), Function.comp_apply] using
      isBigO_iff.1 ((hg.comp_add_mul_rpow_cocompact a hc).comp_tendsto Int.tendsto_coe_cofinite)

end TauCeti
