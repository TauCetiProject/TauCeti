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

For complex shifts, the terms `c / (k + w) ^ p` with `‖w‖ ≤ R` are at most `‖c‖ 2ᵖ / kᵖ` once
`k ≥ 2R`, so for `p ≥ 2` the series `∑ₖ c / (k + w) ^ p` converges uniformly on bounded sets.
Its summands use Lean's convention `x / 0 = 0` at the poles `w = -k`.

## Main results

* `Real.summable_one_div_nat_add_pow_iff` — `∑ n : ℕ, 1 / (n + a) ^ k` converges exactly when
  `1 < k`; `Real.summable_div_natCast_add_one_pow_three` is the cubic case `∑ c / (n + 1) ^ 3`.
* `Real.summable_one_div_mul_nat_add_pow_iff` — for `a ≠ 0`, `∑ n : ℕ, 1 / (a n + b) ^ k`
  converges exactly when `1 < k`.
* `NNReal.summable_one_div_nat_add_one_rpow_iff` — `∑ n : ℕ, (1 / (n + 1)) ^ r` converges in `ℝ≥0`
  exactly when `1 < r`.
* `TauCeti.summable_one_add_abs_int_rpow` — `∑ n : ℤ, (1 + |n|) ^ r` converges for `r < -1`.
* `TauCeti.isBigO_comp_add_mul_rpow_cocompact` — an affine change of variable `x ↦ a + x c`,
  `c ≠ 0`, preserves growth or decay of order `|x| ^ s` at infinity.
* `TauCeti.summable_norm_comp_add_int_mul` — a function that is `O(|x| ^ (-b))` at infinity,
  `b > 1`, is absolutely summable along every arithmetic progression `a + n c` with `c ≠ 0`.
* `TauCeti.tsum_nat_add_le_of_le_rpow` — a nonnegative sequence bounded by `E (m + n₀) ^ (e - s)`
  with `e ≤ 0` and `1 < s` has shifted tails `∑ᵢ b (i + t) ≤ E S (t + n₀) ^ e`.
* `TauCeti.tsum_inv_natCast_add_pow_le` — the tails `∑ᵢ (i + k)^{-(N + 2)}` of the `p`-series with
  natural exponent `N + 2` are at most `(∑ᵢ (i + 1)^{-2}) k^{-N}` for `k ≥ 1`.
* `TauCeti.norm_div_natCast_add_pow_le`, `TauCeti.hasSumUniformlyOn_div_natCast_add_pow`: the
  bound `‖c / (k + w) ^ p‖ ≤ ‖c‖ 2ᵖ / kᵖ` for `‖w‖ ≤ R ≤ k / 2`, and uniform convergence of
  `∑ₖ c / (k + w) ^ p` on bounded sets for `p ≥ 2`.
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

open Asymptotics Bornology in
/-- An affine change of variable `x ↦ a + x c` with `c ≠ 0` preserves growth or decay of order
`|x| ^ s` at infinity, for every real exponent `s`. -/
theorem isBigO_comp_add_mul_rpow_cocompact {E : Type*} [Norm E] {g : ℝ → E} {s : ℝ}
    (hg : g =O[cocompact ℝ] (|·| ^ s)) (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (fun x ↦ g (a + x * c)) =O[cocompact ℝ] (|·| ^ s) := by
  -- The affine map `x ↦ a + x c` goes off to infinity linearly: `x = O(a + x c)` and
  -- `a + x c = O(x)`.
  have hmul : (fun x : ℝ ↦ x) =O[cobounded ℝ] fun x ↦ x * c :=
    (isBigO_refl (fun x : ℝ ↦ x * c) _).const_mul_left c⁻¹ |>.congr_left
      fun x ↦ by rw [mul_comm x, inv_mul_cancel_left₀ hc]
  have hψ : (fun x : ℝ ↦ x) =O[cobounded ℝ] fun x ↦ a + x * c :=
    hmul.trans ((isLittleO_const_id_cobounded a).trans_isBigO hmul).right_isBigO_add
  have hψ' : (fun x : ℝ ↦ a + x * c) =O[cobounded ℝ] fun x ↦ x :=
    (isLittleO_const_id_cobounded a).isBigO.add
      ((isBigO_const_mul_self c _ _).congr_left fun x ↦ mul_comm c x)
  -- Hence `|a + x c| ^ s = O(|x| ^ s)`, whatever the sign of `s`.
  have hcomp : (fun x ↦ |a + x * c| ^ s) =O[cocompact ℝ] (|·| ^ s) := by
    rw [← Metric.cobounded_eq_cocompact]
    rcases le_total s 0 with hs | hs
    · simpa only [Real.norm_eq_abs] using isBigO_norm_comp_rpow_norm_rpow_cobounded hψ hs
    · exact hψ'.abs_abs.rpow hs (.of_forall fun x ↦ abs_nonneg x)
  exact (hg.comp_tendsto (Metric.cobounded_eq_cocompact (α := ℝ) ▸
    tendsto_cobounded_of_isBigO_id hψ)).trans hcomp

open Asymptotics in
/-- A function on `ℝ` that is `O(|x| ^ (-b))` at infinity, with `1 < b`, is absolutely summable
along every arithmetic progression `a + n c` with nonzero step `c`. -/
theorem summable_norm_comp_add_int_mul {E : Type*} [SeminormedAddCommGroup E] {g : ℝ → E}
    {b : ℝ} (hb : 1 < b) (hg : g =O[cocompact ℝ] (|·| ^ (-b))) (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Summable fun n : ℤ ↦ ‖g (a + n * c)‖ :=
  summable_of_isBigO (Real.summable_abs_int_rpow hb)
    ((isBigO_comp_add_mul_rpow_cocompact hg a hc).comp_tendsto Int.tendsto_coe_cofinite).norm_left

end TauCeti
