/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Basic
import TauCeti.Topology.Instances.EReal

/-!
# Exponential growth: products with an exactly growing factor, and growth along `k * n`

Mathlib's `ExpGrowth.expGrowthSup_mul_le` and `ExpGrowth.le_expGrowthSup_mul'` bound the upper
exponential growth of a product `u * v` above by `expGrowthSup u + expGrowthSup v` and below by
`expGrowthInf u + expGrowthSup v`. When `u` has an exact, finite exponential growth rate `a`, the
two bounds agree, so multiplying by `u` shifts the upper exponential growth by `a`.

Along the times `k * n`, the upper exponential growth is at most `k` times the original one, with
equality when `exp (c * n) * u n` is monotone for some real `c`. This extends Mathlib's
`Monotone.expGrowthSup_comp_mul`, the case `c = 0`.

Along the shifted times `n + k`, the upper exponential growth does not change, for every sequence.

For a function `f` on real horizons with `f a ≤ exp (K * (b - a)) * f b` whenever `0 ≤ a ≤ b`,
every `t ≥ 0` satisfies the one-sided rounding bounds `f t ≤ exp |K| * f ⌈t⌉₊` and
`f ⌊t⌋₊ ≤ exp |K| * f t`. Its growth rates over real horizons therefore equal those of its
restriction to natural horizons.

## Main results

* `ExpGrowth.expGrowthSup_mul_of_expGrowthInf_eq` — if `expGrowthInf u = expGrowthSup u = a` with
  `a` real, then `expGrowthSup (u * v) = a + expGrowthSup v`.
* `ExpGrowth.expGrowthSup_exp_mul` — `expGrowthSup (fun n ↦ exp (a * n) * v n) = a +
  expGrowthSup v` for real `a`.
* `ExpGrowth.expGrowthSup_const_mul` — `expGrowthSup (fun n ↦ b * v n) = expGrowthSup v` for a
  constant `b ≠ 0, ∞`.
* `ExpGrowth.expGrowthSup_comp_mul_le` — `expGrowthSup (fun n ↦ u (k * n)) ≤ k * expGrowthSup u`
  for `k ≠ 0`.
* `ExpGrowth.le_mul_exp_expGrowthSup` — if `a ^ k ≤ c ^ k * u (m * k)` for all `k`, then
  `a ≤ c * exp (m * expGrowthSup u)`.
* `ExpGrowth.le_ofReal_mul_exp_of_pow_le` — if `a ^ k ≤ (ofReal c) ^ k * u (m * k)` for all `k`,
  `m ≠ 0`, and `expGrowthSup u ≤ P`, then `a ≤ ofReal (c * exp (m * P))`.
* `ExpGrowth.expGrowthSup_comp_mul_of_monotone_exp_mul` — if `exp (c * n) * u n` is monotone
  for some real `c`, then `expGrowthSup (fun n ↦ u (k * n)) = k * expGrowthSup u` for `k ≠ 0`.
* `ExpGrowth.expGrowthSup_comp_add`: every sequence has
  the same upper exponential growth along the shifted times `n + k`.
* `ExpGrowth.expGrowthSup_rpow` — `expGrowthSup (fun n ↦ u n ^ t) = t * expGrowthSup u` for
  real `t ≥ 0`.
* `ExpGrowth.expGrowthSup_eq_log_of_tendsto_rpow` — if `u n ^ (1 / n) → a`, then
  `expGrowthSup u = log a`.
* `ExpGrowth.le_exp_abs_mul_natCeil`, `ExpGrowth.natFloor_le_exp_abs_mul` — the one-sided
  rounding bounds `f t ≤ exp |K| * f ⌈t⌉₊` and `f ⌊t⌋₊ ≤ exp |K| * f t` for every `t ≥ 0`.
* `ExpGrowth.limsup_log_div_eq_expGrowthSup_of_le_exp_mul`,
  `ExpGrowth.liminf_log_div_eq_expGrowthInf_of_le_exp_mul` — if `f : ℝ → ℝ≥0∞` satisfies
  `f a ≤ exp (K * (b - a)) * f b` for `0 ≤ a ≤ b`, its upper and lower growth rates over real
  horizons equal those of its restriction to natural horizons.
* `ExpGrowth.expGrowthSup_ofReal_lt_log_iff` — for a real sequence `u` (with negative values
  clamped to `0` by `ENNReal.ofReal`) and `b > 0`, `expGrowthSup (ofReal ∘ u) < log b` holds
  exactly when `u n ≤ C * ρ ^ n` for some `C` and `0 ≤ ρ < b`.
* `ExpGrowth.liminf_neg_logb_div_eq`, `ExpGrowth.lt_liminf_neg_logb_div_iff` — for an eventually
  nonnegative real sequence `u` and base `b > 1`, the lower exponential decay rate
  `liminf (-log_b (u n) / n)` in `EReal` (taking the value `⊤` when `u n = 0`) equals
  `-expGrowthSup (ofReal ∘ u) / log b`, and strictly exceeds `c` exactly when
  `u n ≤ C * ρ ^ n` for some `C` and `0 ≤ ρ < b ^ (-c)`.
-/

public section

namespace ExpGrowth

open ENNReal EReal Filter

variable {u v : ℕ → ℝ≥0∞}

/-- Multiplying by a sequence of exact, finite exponential growth rate `a` adds `a` to the upper
exponential growth. -/
theorem expGrowthSup_mul_of_expGrowthInf_eq {a : ℝ} (hinf : expGrowthInf u = a)
    (hsup : expGrowthSup u = a) :
    expGrowthSup (u * v) = a + expGrowthSup v := by
  refine le_antisymm ?_ ?_
  · rw [← hsup]
    exact expGrowthSup_mul_le (.inl (by simp [hsup])) (.inl (by simp [hsup]))
  · rw [← hinf]
    exact le_expGrowthSup_mul'

/-- Multiplying by `exp (a * n)` with `a` real adds `a` to the upper exponential growth. -/
theorem expGrowthSup_exp_mul (a : ℝ) (v : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ exp (a * n) * v n) = a + expGrowthSup v :=
  expGrowthSup_mul_of_expGrowthInf_eq (u := fun n ↦ exp (a * n)) expGrowthInf_exp expGrowthSup_exp

/-- Multiplying by `exp (a * n)` with `a` real adds `a` to the lower exponential growth. -/
theorem expGrowthInf_exp_mul (a : ℝ) (v : ℕ → ℝ≥0∞) :
    expGrowthInf (fun n ↦ exp (a * n) * v n) = a + expGrowthInf v := by
  let u : ℕ → ℝ≥0∞ := fun n ↦ exp (a * n)
  have hsup : expGrowthSup u = a := expGrowthSup_exp
  have hinf : expGrowthInf u = a := expGrowthInf_exp
  refine le_antisymm ?_ ?_
  · exact (expGrowthInf_mul_le (u := u) (v := v) (.inl (by simp [hsup]))
      (.inl (by simp [hsup]))).trans_eq (congrArg (· + expGrowthInf v) hsup)
  · exact (congrArg (· + expGrowthInf v) hinf).symm.le.trans
      (le_expGrowthInf_mul (u := u) (v := v))

/-- Multiplying by a constant `b ≠ 0, ∞` does not change the upper exponential growth. -/
theorem expGrowthSup_const_mul {b : ℝ≥0∞} (h : b ≠ 0) (h' : b ≠ ∞) (v : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ b * v n) = expGrowthSup v := by
  rw [← Pi.mul_def (fun _ ↦ b) v, expGrowthSup_mul_of_expGrowthInf_eq (a := 0)
    (by rw [expGrowthInf_const h h', EReal.coe_zero])
    (by rw [expGrowthSup_const h h', EReal.coe_zero]), EReal.coe_zero, zero_add]

/-- The upper exponential growth rate of `u` along the times `k * n` is at most `k` times that of
`u`, for `k ≠ 0`. -/
theorem expGrowthSup_comp_mul_le {k : ℕ} (hk : k ≠ 0) (u : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ u (k * n)) ≤ k * expGrowthSup u := by
  have hk₀ : (0 : EReal) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  refine expGrowthSup_le_iff.2 fun b hb ↦ ?_
  have hb' : expGrowthSup u < b / k := by
    rwa [EReal.lt_div_iff hk₀ (natCast_ne_top k), mul_comm]
  have hbk (n : ℕ) : b / k * (k * n : ℕ) = b * n := by
    rw [EReal.natCast_mul, ← mul_assoc,
      EReal.div_mul_cancel (natCast_ne_bot k) (natCast_ne_top k) hk₀.ne']
  have hkn : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hk)
  filter_upwards [hkn.eventually (eventually_le_exp hb')] with n hn
  rwa [hbk] at hn

/-- If `a ^ k ≤ c ^ k * u (m * k)` for all `k`, with `c ≠ 0, ∞` and `m ≠ 0`, then
`a ≤ c * exp (m * expGrowthSup u)`. -/
theorem le_mul_exp_expGrowthSup {u : ℕ → ℝ≥0∞} {a c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    {m : ℕ} (hm : m ≠ 0) (h : ∀ k, a ^ k ≤ c ^ k * u (m * k)) :
    a ≤ c * EReal.exp (m * expGrowthSup u) := by
  have hle : ENNReal.log (c⁻¹ * a) ≤ m * expGrowthSup u := by
    rw [← expGrowthSup_pow]
    refine (expGrowthSup_monotone fun k ↦ ?_).trans (expGrowthSup_comp_mul_le hm u)
    rw [mul_pow, ← ENNReal.inv_pow]
    exact (ENNReal.inv_mul_le_iff (pow_ne_zero k hc) (ENNReal.pow_ne_top hc')).2 (h k)
  rw [← ENNReal.inv_mul_le_iff hc hc', ← ENNReal.exp_log (c⁻¹ * a)]
  exact EReal.exp_monotone hle

/-- If `a ^ k ≤ (ofReal c) ^ k * u (m * k)` for all `k`, with `m ≠ 0` and `expGrowthSup u ≤ P`,
then `a ≤ ofReal (c * exp (m * P))`. -/
theorem le_ofReal_mul_exp_of_pow_le {u : ℕ → ℝ≥0∞} {a : ℝ≥0∞} {c P : ℝ} {m : ℕ}
    (hm : m ≠ 0) (hpow : ∀ k : ℕ, a ^ k ≤ ENNReal.ofReal c ^ k * u (m * k))
    (hgrowth : expGrowthSup u ≤ (P : EReal)) :
    a ≤ ENNReal.ofReal (c * Real.exp (m * P)) := by
  rcases le_or_gt c 0 with hc | hc
  · have h1 := hpow 1
    simp only [pow_one, ENNReal.ofReal_of_nonpos hc, zero_mul, nonpos_iff_eq_zero] at h1
    simp [h1]
  refine (le_mul_exp_expGrowthSup (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top hm
    hpow).trans ?_
  calc ENNReal.ofReal c * EReal.exp (m * expGrowthSup u)
      ≤ ENNReal.ofReal c * EReal.exp (m * (P : EReal)) := by gcongr
    _ = ENNReal.ofReal (c * Real.exp (m * P)) := by
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_mul hc.le]

/-- If the sequence `exp (c * n) * u n` is monotone, then the upper exponential growth rate of `u`
along the times `k * n` is `k` times that of `u`, for `k ≠ 0`. -/
theorem expGrowthSup_comp_mul_of_monotone_exp_mul {u : ℕ → ℝ≥0∞} {c : ℝ} {k : ℕ} (hk : k ≠ 0)
    (h : Monotone fun n : ℕ ↦ EReal.exp (c * n) * u n) :
    expGrowthSup (fun n ↦ u (k * n)) = k * expGrowthSup u := by
  have hck (n : ℕ) : (c : EReal) * ((k * n : ℕ) : EReal) = ((c * k : ℝ) : EReal) * n := by
    push_cast
    exact (mul_assoc _ _ _).symm
  have h₁ := h.expGrowthSup_comp_mul hk
  simp only [hck, expGrowthSup_exp_mul] at h₁
  refine (EReal.addLECancellable_coe (c * k)).inj_right.1 ?_
  rw [h₁, EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (natCast_ne_top k)]
  push_cast
  rw [mul_comm]

/-- Raising a sequence to a nonnegative real power `t` multiplies its upper exponential growth
by `t`. -/
theorem expGrowthSup_rpow {t : ℝ} (ht : 0 ≤ t) (u : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ u n ^ t) = t * expGrowthSup u := by
  simp only [expGrowthSup, ENNReal.log_rpow, ← EReal.mul_div]
  exact limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ht) (EReal.coe_ne_top t)

open Topology in
/-- A sequence `u` with `u n ^ (1 / n) → a` has upper exponential growth `log a`. -/
theorem expGrowthSup_eq_log_of_tendsto_rpow {a : ℝ≥0∞}
    (h : Tendsto (fun n : ℕ ↦ u n ^ (1 / n : ℝ)) atTop (𝓝 a)) :
    expGrowthSup u = log a := by
  refine (limsup_congr (Eventually.of_forall fun n ↦ ?_)).trans
    ((continuous_log.tendsto a).comp h).limsup_eq
  rw [Function.comp_apply, log_rpow, EReal.div_eq_inv_mul, one_div, EReal.coe_inv,
    EReal.coe_natCast]

section RealHorizon

variable {f : ℝ → ℝ≥0∞} {K : ℝ}

private theorem mul_le_abs_of_nonneg_of_le_one {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) :
    K * δ ≤ |K| :=
  (mul_le_mul_of_nonneg_right (le_abs_self K) h₀).trans
    (mul_le_of_le_one_right (abs_nonneg K) h₁)

/-- If `f a ≤ exp (K * (b - a)) * f b` whenever `0 ≤ a ≤ b`, then `f t ≤ exp |K| * f ⌈t⌉₊` for
every `t ≥ 0`. -/
theorem le_exp_abs_mul_natCeil
    (hf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ ENNReal.ofReal (Real.exp (K * (b - a))) * f b)
    {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ ENNReal.ofReal (Real.exp |K|) * f ⌈t⌉₊ := by
  refine (hf t _ ht (Nat.le_ceil t)).trans ?_
  gcongr
  exact mul_le_abs_of_nonneg_of_le_one (sub_nonneg.2 (Nat.le_ceil t))
    (sub_le_iff_le_add'.2 (Nat.ceil_lt_add_one ht).le)

/-- If `f a ≤ exp (K * (b - a)) * f b` whenever `0 ≤ a ≤ b`, then `f ⌊t⌋₊ ≤ exp |K| * f t` for
every `t ≥ 0`. -/
theorem natFloor_le_exp_abs_mul
    (hf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ ENNReal.ofReal (Real.exp (K * (b - a))) * f b)
    {t : ℝ} (ht : 0 ≤ t) :
    f ⌊t⌋₊ ≤ ENNReal.ofReal (Real.exp |K|) * f t := by
  refine (hf _ t (Nat.cast_nonneg _) (Nat.floor_le ht)).trans ?_
  gcongr
  exact mul_le_abs_of_nonneg_of_le_one (sub_nonneg.2 (Nat.floor_le ht))
    (sub_le_iff_le_add'.2 (Nat.lt_floor_add_one t).le)

-- A strict margin between the discrete growth bound and the real growth bound absorbs the
-- factor `exp |K|` and the rounding of the comparison horizon.
private theorem log_div_le_eventually_of_le_exp_mul
    (hf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ ENNReal.ofReal (Real.exp (K * (b - a))) * f b)
    {b c : ℝ} (hbc : b < c) (hb : expGrowthSup (fun n : ℕ ↦ f n) < (b : EReal)) :
    ∀ᶠ t : ℝ in atTop, ENNReal.log (f t) / (t : EReal) ≤ (c : EReal) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, f n ≤ ENNReal.ofReal (Real.exp (b * n)) := by
    filter_upwards [eventually_le_exp hb] with n hn
    simpa only [← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, EReal.exp_coe] using hn
  have hgap : ∀ᶠ t : ℝ in atTop, |K| + |b| ≤ (c - b) * t := by
    filter_upwards [eventually_ge_atTop ((|K| + |b|) / (c - b))] with t ht
    exact (div_le_iff₀ (sub_pos.2 hbc)).1 ht |>.trans_eq (mul_comm _ _)
  filter_upwards [tendsto_nat_ceil_atTop.eventually hsmall, eventually_gt_atTop (0 : ℝ), hgap] with
    t hnet ht hgap
  have hcoef : b * ((⌈t⌉₊ : ℝ) - t) ≤ |b| := mul_le_abs_of_nonneg_of_le_one
    (sub_nonneg.2 (Nat.le_ceil t)) (sub_le_iff_le_add'.2 (Nat.ceil_lt_add_one ht.le).le)
  have hexp : f t ≤ ENNReal.ofReal (Real.exp (t * c)) := by
    refine (le_exp_abs_mul_natCeil hf ht.le).trans ?_
    grw [hnet]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hgap, hcoef]))
  apply (EReal.div_le_iff_le_mul (EReal.coe_pos.2 ht) (EReal.coe_ne_top t)).2
  simpa only [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_mul] using
    ENNReal.log_monotone hexp

-- A strict margin between the discrete growth bound and the real growth bound absorbs the
-- factor `exp |K|` and the rounding of the comparison horizon.
private theorem le_log_div_eventually_of_le_exp_mul
    (hf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ ENNReal.ofReal (Real.exp (K * (b - a))) * f b)
    {b c : ℝ} (hcb : c < b) (hb : (b : EReal) < expGrowthInf (fun n : ℕ ↦ f n)) :
    ∀ᶠ t : ℝ in atTop, (c : EReal) ≤ ENNReal.log (f t) / (t : EReal) := by
  have hlarge : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (b * n)) ≤ f n := by
    filter_upwards [eventually_exp_le hb] with n hn
    simpa only [← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, EReal.exp_coe] using hn
  have hgap : ∀ᶠ t : ℝ in atTop, |K| + |b| ≤ (b - c) * t := by
    filter_upwards [eventually_ge_atTop ((|K| + |b|) / (b - c))] with t ht
    exact (div_le_iff₀ (sub_pos.2 hcb)).1 ht |>.trans_eq (mul_comm _ _)
  filter_upwards [tendsto_nat_floor_atTop.eventually hlarge, eventually_gt_atTop (0 : ℝ), hgap]
    with t hnet ht hgap
  have hcoef : b * (t - (⌊t⌋₊ : ℝ)) ≤ |b| := mul_le_abs_of_nonneg_of_le_one
    (sub_nonneg.2 (Nat.floor_le ht.le)) (sub_le_iff_le_add'.2 (Nat.lt_floor_add_one t).le)
  have hexp : ENNReal.ofReal (Real.exp (t * c)) ≤ f t := by
    calc ENNReal.ofReal (Real.exp (t * c))
        ≤ ENNReal.ofReal (Real.exp (-|K|)) * ENNReal.ofReal (Real.exp (b * ⌊t⌋₊)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hgap, hcoef]))
      _ ≤ ENNReal.ofReal (Real.exp (-|K|)) * (ENNReal.ofReal (Real.exp |K|) * f t) := by
          grw [hnet, natFloor_le_exp_abs_mul hf ht.le]
      _ = f t := ENNReal.ofReal_exp_neg_mul_ofReal_exp_mul _ _
  apply (EReal.le_div_iff_mul_le (EReal.coe_pos.2 ht) (EReal.coe_ne_top t)).2
  simpa only [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_mul,
    mul_comm (c : EReal)] using ENNReal.log_monotone hexp

/-- If `f a ≤ exp (K * (b - a)) * f b` whenever `0 ≤ a ≤ b`, then the upper growth rate of `f`
over real horizons, `limsup (log (f t) / t)`, equals its upper exponential growth at natural
horizons. -/
theorem limsup_log_div_eq_expGrowthSup_of_le_exp_mul
    (hf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ ENNReal.ofReal (Real.exp (K * (b - a))) * f b) :
    limsup (fun t : ℝ ↦ ENNReal.log (f t) / (t : EReal)) atTop =
      expGrowthSup (fun n : ℕ ↦ f n) := by
  refine le_antisymm ?_ ?_
  · by_contra! h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    obtain ⟨b, hb, hbc⟩ := EReal.exists_between_coe_real hc
    exact hc'.not_ge (limsup_le_of_le (h := log_div_le_eventually_of_le_exp_mul hf
      (EReal.coe_lt_coe_iff.1 hbc) hb))
  · rw [expGrowthSup_le_iff]
    intro b hb
    have hev := eventually_lt_of_limsup_lt hb
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_gt_atTop (0 : ℕ)] with
      n hn hpos
    rw [← ENNReal.log_le_log_iff, EReal.log_exp, mul_comm]
    apply (EReal.div_le_iff_le_mul (by exact_mod_cast hpos) (EReal.natCast_ne_top n)).1
    simpa only [EReal.coe_coe_eq_natCast] using hn.le

/-- If `f a ≤ exp (K * (b - a)) * f b` whenever `0 ≤ a ≤ b`, then the lower growth rate of `f`
over real horizons, `liminf (log (f t) / t)`, equals its lower exponential growth at natural
horizons. -/
theorem liminf_log_div_eq_expGrowthInf_of_le_exp_mul
    (hf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ ENNReal.ofReal (Real.exp (K * (b - a))) * f b) :
    liminf (fun t : ℝ ↦ ENNReal.log (f t) / (t : EReal)) atTop =
      expGrowthInf (fun n : ℕ ↦ f n) := by
  refine le_antisymm ?_ ?_
  · rw [le_expGrowthInf_iff]
    intro b hb
    have hev := eventually_lt_of_lt_liminf hb
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_gt_atTop (0 : ℕ)] with
      n hn hpos
    rw [← ENNReal.log_le_log_iff, EReal.log_exp]
    apply (EReal.le_div_iff_mul_le (by exact_mod_cast hpos) (EReal.natCast_ne_top n)).1
    simpa only [EReal.coe_coe_eq_natCast] using hn.le
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
    obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real hb
    exact hc.not_ge (le_liminf_of_le (h := le_log_div_eventually_of_le_exp_mul hf
      (EReal.coe_lt_coe_iff.1 hcb) hb'))

end RealHorizon

/-- Shifting a sequence by `k` steps does not change its upper exponential growth. -/
theorem expGrowthSup_comp_add (u : ℕ → ℝ≥0∞) (k : ℕ) :
    expGrowthSup (fun n ↦ u (n + k)) = expGrowthSup u := by
  have h : Tendsto (fun n : ℕ ↦ (n : EReal) / ((n + k : ℕ) : EReal)) atTop (nhds 1) := by
    simpa only [EReal.coe_div, EReal.coe_add, EReal.coe_natCast, EReal.coe_one, Nat.cast_add]
      using EReal.tendsto_coe.2 (tendsto_natCast_div_add_atTop (k : ℝ))
  rw [expGrowthSup, expGrowthSup, ← limsup_nat_add (fun n ↦ log (u n) / n) k,
    ← EReal.limsup_mul_eq_of_tendsto_one h]
  apply limsup_congr
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact EReal.div_mul_div_cancel (natCast_ne_bot n) (natCast_ne_top n) (by exact_mod_cast hn)

section RealDecay

/-- For a real sequence `u` (whose negative values are sent to `0` by `ENNReal.ofReal`) and
`b > 0`, the upper exponential growth of `ofReal ∘ u` is strictly below `log b` exactly when
`u n ≤ C * ρ ^ n` for some `C` and `0 ≤ ρ < b`. -/
theorem expGrowthSup_ofReal_lt_log_iff {u : ℕ → ℝ} {b : ℝ} (hb : 0 < b) :
    expGrowthSup (fun n ↦ ENNReal.ofReal (u n)) < Real.log b ↔
      ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < b ∧ ∀ n, u n ≤ C * ρ ^ n := by
  constructor
  · intro h
    obtain ⟨a, ha, hab⟩ := EReal.exists_between_coe_real h
    let ρ := Real.exp a
    have hρ₀ : 0 < ρ := Real.exp_pos a
    have hρb : ρ < b := by
      simpa only [ρ, Real.exp_log hb] using Real.exp_lt_exp.2 (EReal.coe_lt_coe_iff.1 hab)
    have hev : ∀ᶠ n : ℕ in atTop, u n / ρ ^ n ≤ 1 := by
      filter_upwards [eventually_le_exp ha] with n hn
      have hn' : ENNReal.ofReal (u n) ≤ ENNReal.ofReal (ρ ^ n) := by
        simpa only [ρ, ← Real.exp_natCast_mul, ← EReal.coe_coe_eq_natCast, ← EReal.coe_mul,
          EReal.exp_coe, mul_comm (n : ℝ) a] using hn
      exact (div_le_one (pow_pos hρ₀ n)).2 ((ENNReal.ofReal_le_ofReal_iff (pow_pos hρ₀ n).le).1 hn')
    obtain ⟨C, hC⟩ := (isBoundedUnder_of_eventually_le hev).bddAbove_range
    exact ⟨C, ρ, hρ₀.le, hρb, fun n ↦ (div_le_iff₀ (pow_pos hρ₀ n)).1 (hC ⟨n, rfl⟩)⟩
  · rintro ⟨C, ρ, hρ₀, hρb, hC⟩
    have hle : ∀ᶠ n in atTop,
        ENNReal.ofReal (u n) ≤ ENNReal.ofReal C * ENNReal.ofReal ρ ^ n :=
      Eventually.of_forall fun n ↦ by
        rw [← ENNReal.ofReal_pow hρ₀, ← ENNReal.ofReal_mul' (pow_nonneg hρ₀ n)]
        exact ENNReal.ofReal_le_ofReal (hC n)
    calc expGrowthSup (fun n ↦ ENNReal.ofReal (u n))
        ≤ expGrowthSup (fun n ↦ ENNReal.ofReal ρ ^ n) :=
          expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top hle
      _ = ENNReal.log (ENNReal.ofReal ρ) := expGrowthSup_pow
      _ < ENNReal.log (ENNReal.ofReal b) :=
          ENNReal.log_lt_log ((ENNReal.ofReal_lt_ofReal_iff hb).2 hρb)
      _ = (Real.log b : EReal) := ENNReal.log_ofReal_of_pos hb

/-- For an eventually nonnegative real sequence `u` and base `b > 1`, the lower exponential decay
rate `liminf (-log_b (u n) / n)` in `EReal` (with value `⊤` when `u n = 0`, ignoring `n = 0`)
equals `-expGrowthSup (ofReal ∘ u) / log b`. -/
theorem liminf_neg_logb_div_eq {b : ℝ} (hb : 1 < b) {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    liminf (fun n : ℕ ↦
        if u n = 0 then (⊤ : EReal) else ((-Real.logb b (u n) / n : ℝ) : EReal)) atTop =
      -expGrowthSup (fun n ↦ ENNReal.ofReal (u n)) / (Real.log b : EReal) := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hc_coe : (-(Real.log b : EReal)⁻¹) = ((-(Real.log b)⁻¹ : ℝ) : EReal) := by
    simp only [EReal.coe_neg, EReal.coe_inv]
  have hc_neg : (-(Real.log b : EReal)⁻¹) < 0 := by
    rw [hc_coe, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact neg_neg_of_pos (inv_pos.2 hlog)
  have hc_ne_bot : (-(Real.log b : EReal)⁻¹) ≠ ⊥ := hc_coe ▸ EReal.coe_ne_bot _
  rw [EReal.div_eq_inv_mul, mul_neg, ← neg_mul, expGrowthSup,
    ← EReal.liminf_const_mul_of_nonpos_of_ne_bot hc_neg.le hc_ne_bot]
  refine liminf_congr ?_
  filter_upwards [eventually_ge_atTop 1, hu] with n hn hun
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases eq_or_lt_of_le hun with hzero | hpos
  · simp only [← hzero, ↓reduceIte, ENNReal.ofReal_zero, ENNReal.log_zero]
    rw [EReal.bot_div_of_pos_ne_top (by exact_mod_cast hn) (EReal.natCast_ne_top n),
      EReal.mul_bot_of_neg hc_neg]
  · simp only [hpos.ne', ↓reduceIte, ENNReal.log_ofReal_of_pos hpos, hc_coe]
    simp only [← EReal.coe_natCast, ← EReal.coe_div, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
      Real.logb]
    field_simp [hn_pos.ne', hlog.ne']

/-- For an eventually nonnegative real sequence `u`, base `b > 1` and real `c`, the lower
exponential decay rate `liminf (-log_b (u n) / n)` in `EReal` (with value `⊤` when `u n = 0`,
ignoring `n = 0`) strictly exceeds `c` exactly when `u n ≤ C * ρ ^ n` for some `C` and
`0 ≤ ρ < b ^ (-c)`. -/
theorem lt_liminf_neg_logb_div_iff {b c : ℝ} (hb : 1 < b) {u : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    (c : EReal) < liminf (fun n : ℕ ↦
        if u n = 0 then (⊤ : EReal) else ((-Real.logb b (u n) / n : ℝ) : EReal)) atTop ↔
      ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < b ^ (-c) ∧ ∀ n, u n ≤ C * ρ ^ n := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hlog_eq : -(c * Real.log b) = Real.log (b ^ (-c)) := by
    rw [Real.log_rpow hb₀ (-c), neg_mul]
  rw [liminf_neg_logb_div_eq hb hu,
    EReal.lt_div_iff (EReal.coe_pos.2 hlog) (EReal.coe_ne_top _),
    EReal.lt_neg_comm]
  simp only [← EReal.coe_mul, ← EReal.coe_neg, hlog_eq]
  exact expGrowthSup_ofReal_lt_log_iff (Real.rpow_pos_of_pos hb₀ _)

end RealDecay

end ExpGrowth
