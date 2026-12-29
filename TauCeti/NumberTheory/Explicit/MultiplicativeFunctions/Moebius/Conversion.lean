/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.MacLeod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.NumberTheory.AbelSummation

/-!
# From bounds for `M(x)` to bounds for `m(x)`: Balazard's and El Marraki's inequalities

Explicit bounds for the logarithmic Möbius sum `m(x) = ∑_{n ≤ x} μ(n) / n` are obtained from
explicit bounds for the Mertens function `M(x) = ∑_{n ≤ x} μ(n)` through integral inequalities.
This file proves the two classical ones.

**Balazard's inequality.** For every real `x ≥ 0` (below `1` it is trivial),

  `|m(x)| ≤ |M(x)| / x + x⁻² ∫_1^x |M(t)| dt + 8 / (3x)`.

It follows from Balazard's identity for `m(x)`
(`TauCeti.moebiusDivSum_eq_add_integral_balazardEpsilonDeriv`) and `0 ≤ ε₁'(t) ≤ 1 / t²`: the
substitution `u = x / t` turns `∫_1^x |M(x / t)| dt / t²` into `x⁻¹ ∫_1^x |M(u)| du`. Balazard
states it for `m(x) - M(x) / x`, which is the form proved first.

**El Marraki's identities and inequality.** Integrating Meissel's identity
`∑_{n ≤ D} μ(n) ⌊D / n⌋ = 1` against `dt / t` gives `∫_1^D ⌊D / t⌋ M(t) dt / t = log D` for
`D ≥ 1`. Together with `m(D) = M(D) / D + ∫_1^D M(t) dt / t²` this writes
`m(D) = M(D) / D + D⁻¹ ∫_1^D {D / t} M(t) dt / t + (log D) / D`, and since `0 ≤ {D / t} < 1`,

  `|m(D)| ≤ |M(D)| / D + D⁻¹ ∫_1^D |M(t)| dt / t + (log D) / D`.

The two inequalities weight the initial range of `M` differently, by `x⁻²` against `D⁻¹`. Each is
then specialised to a bound `|M(t)| ≤ ε(t) t` on a final range `[t₀, x]`; for Balazard's
inequality also to a bound `|M(t)| ≤ c √t` on an intermediate range `[t₁, t₀]`, the shape of a
bound read off a table of values of `M`. With `ε` constant equal to `α`, Balazard's route gives
`|m(x)| ≤ 3α / 2 + O(1 / x)` and El Marraki's `|m(x)| ≤ 2α + O((log x) / x)`.

## Main declarations

* `TauCeti.abs_integral_moebiusSum_div_mul_le`: the substitution `u = x / t`,
  `|∫_1^x M(x / t) w(t) dt| ≤ (C / x) ∫_1^x |M(u)| du` when `|w(t)| ≤ C / t²`.
* `TauCeti.abs_moebiusDivSum_sub_div_le_balazard`: Balazard's Proposition 7,
  `|m(x) - M(x) / x| ≤ x⁻² ∫_1^x |M(t)| dt + 8 / (3x)` for `x ≥ 0`.
* `TauCeti.abs_moebiusDivSum_le_balazard`: Balazard's inequality.
* `TauCeti.integral_natFloor_div_mul_moebiusSum_div`: El Marraki's identity
  `∫_1^D ⌊D / t⌋ M(t) dt / t = log D` for `D ≥ 1`.
* `TauCeti.moebiusDivSum_eq_add_integral_fract`:
  `m(D) = M(D) / D + D⁻¹ ∫_1^D {D / t} M(t) dt / t + (log D) / D` for `D ≥ 1`.
* `TauCeti.abs_moebiusDivSum_le_elMarraki`: El Marraki's inequality.
* `TauCeti.abs_moebiusDivSum_le_balazard_of_abs_moebiusSum_le`,
  `TauCeti.abs_moebiusDivSum_le_elMarraki_of_abs_moebiusSum_le`: the two inequalities under
  bounds for `M` on ranges.

## References

* M. Balazard, *Elementary remarks on Möbius' function*, Proc. Steklov Inst. Math. 276 (2012),
  33–39: Proposition 7 and its consequence `limsup |m(x)| ≤ (3/2) limsup |M(x)| / x`.
* O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. 84 (2015), 1359–1387, Theorem 1.1.
* O. Ramaré, *From explicit estimates for primes to explicit estimates for the Moebius function*,
  Acta Arith. 157 (2013), 365–379, Lemma 9.1 and the proof of Corollary 1.2, after M. El Marraki.
-/

public section

open Finset Set MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace TauCeti

variable {x D : ℝ}

/-! ### Balazard's inequality -/

/-- The polynomial terms of Balazard's identity: for `x ≥ 1`,
`|4 (1 - 1/x)² / x - 4 (1 - 1/x)³ / (3x)| ≤ 8 / (3x)`. -/
private theorem abs_balazard_poly_le (hx : 1 ≤ x) :
    |4 * (1 - 1 / x) ^ 2 / x - 4 * (1 - 1 / x) ^ 3 / (3 * x)| ≤ 8 / (3 * x) := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hu₀ : 0 ≤ 1 - 1 / x := sub_nonneg.mpr ((div_le_one hx₀).mpr hx)
  have hu₁ : 1 - 1 / x ≤ 1 := sub_le_self _ (by positivity)
  have heq : 4 * (1 - 1 / x) ^ 2 / x - 4 * (1 - 1 / x) ^ 3 / (3 * x) =
      (4 * (1 - 1 / x) ^ 2 - 4 * (1 - 1 / x) ^ 3 / 3) / x := by ring
  rw [heq, abs_div, abs_of_pos hx₀, show 8 / (3 * x) = 8 / 3 / x by ring,
    div_le_div_iff_of_pos_right hx₀, abs_le]
  set u := 1 - 1 / x
  constructor <;>
    nlinarith [mul_nonneg hu₀ hu₀, mul_nonneg (mul_nonneg hu₀ hu₀) (sub_nonneg.mpr hu₁)]

/-- **The substitution `u = x / t`** against the Mertens function: for every real `x ≥ 0` and every
weight `w` with `|w(t)| ≤ C / t²` on `[1, x]`,
`|∫_1^x M(x / t) w(t) dt| ≤ (C / x) ∫_1^x |M(u)| du`. This converts the integral terms of
Balazard's identity for `m(x)` and of Ramaré's identity for `ℓ(x)` into the integral of `|M|`.
Below `1` both sides vanish. -/
theorem abs_integral_moebiusSum_div_mul_le {w : ℝ → ℝ} {C : ℝ} (hx₀ : 0 ≤ x)
    (hw : ∀ t ∈ Icc 1 x, |w t| ≤ C / t ^ 2) :
    |∫ t in (1 : ℝ)..x, moebiusSum (x / t) * w t| ≤
      C / x * ∫ t in (1 : ℝ)..x, |moebiusSum t| := by
  rcases lt_or_ge x 1 with hx₁ | hx
  · -- For `t` between `x` and `1`, `x / t < 1`, so both integrands vanish.
    have h₀ : ∫ t in (1 : ℝ)..x, |moebiusSum t| = 0 :=
      intervalIntegral.integral_eq_zero_of_forall_lt
        (fun t ht ↦ by rw [moebiusSum_of_lt_one ht, abs_zero]) hx₁.le
    have h₁ : ∫ t in (1 : ℝ)..x, moebiusSum (x / t) * w t = 0 := by
      refine intervalIntegral.integral_zero_ae (.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_ge hx₁.le] at ht
      rw [moebiusSum_of_lt_one ((div_lt_one (hx₀.trans_lt ht.1)).mpr ht.1), zero_mul]
    rw [h₀, h₁, abs_zero, mul_zero]
  replace hx₀ : 0 < x := one_pos.trans_le hx
  -- `|M(x / t)| / t²` is integrable on `[1, x]`, being measurable and bounded by `x`, and the
  -- substitution `u = x / t` turns its integral into `x⁻¹ ∫_1^x |M|`.
  have hmeas : Measurable fun t ↦ |moebiusSum (x / t)| / t ^ 2 := by fun_prop
  have hint : IntervalIntegrable (fun t ↦ |moebiusSum (x / t)| / t ^ 2) volume 1 x := by
    refine (intervalIntegrable_const (c := x)).mono_fun hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun t ht ↦ ?_))
    rw [uIoc_of_le hx] at ht
    have ht₀ : 0 < t := one_pos.trans ht.1
    have hM := abs_moebiusSum_le (div_pos hx₀ ht₀).le
    dsimp only
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx₀.le,
      div_le_iff₀ (by positivity)]
    calc |moebiusSum (x / t)| ≤ x / t := hM
      _ ≤ x := div_le_self hx₀.le ht.1.le
      _ ≤ x * t ^ 2 := le_mul_of_one_le_right hx₀.le (one_le_pow₀ ht.1.le)
  have hsub : ∫ t in (1 : ℝ)..x, |moebiusSum (x / t)| / t ^ 2 =
      (∫ t in (1 : ℝ)..x, |moebiusSum t|) / x := by
    have h := intervalIntegral.integral_div_sq_smul_comp_const_div x
      (notMem_uIcc_of_lt one_pos hx₀) (fun u ↦ |moebiusSum u|)
    rw [div_self hx₀.ne', div_one] at h
    rw [← h, eq_div_iff hx₀.ne', ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [smul_eq_mul]; ring
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in (1 : ℝ)..x, moebiusSum (x / t) * w t‖
      ≤ ∫ t in (1 : ℝ)..x, C * (|moebiusSum (x / t)| / t ^ 2) :=
        intervalIntegral.norm_integral_le_of_norm_le hx (.of_forall fun t ht ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_div_assoc', mul_comm C,
            mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (hw t ⟨ht.1.le, ht.2⟩) (abs_nonneg _))
          (hint.const_mul C)
    _ = C / x * ∫ t in (1 : ℝ)..x, |moebiusSum t| := by
        rw [intervalIntegral.integral_const_mul, hsub]
        ring

/-- **Balazard's Proposition 7**: for every real `x ≥ 0`,
`|m(x) - M(x) / x| ≤ x⁻² ∫_1^x |M(t)| dt + 8 / (3x)`. Below `1` the left side vanishes. -/
theorem abs_moebiusDivSum_sub_div_le_balazard (hx₀ : 0 ≤ x) :
    |moebiusDivSum x - moebiusSum x / x| ≤
      (∫ t in (1 : ℝ)..x, |moebiusSum t|) / x ^ 2 + 8 / (3 * x) := by
  rcases lt_or_ge x 1 with hx₁ | hx
  · rw [moebiusDivSum_of_lt_one hx₁, moebiusSum_of_lt_one hx₁,
      intervalIntegral.integral_eq_zero_of_forall_lt
        (fun t ht ↦ by rw [moebiusSum_of_lt_one ht, abs_zero]) hx₁.le]
    simp only [zero_div, sub_zero, abs_zero, zero_add]
    exact div_nonneg (by norm_num) (by linarith)
  replace hx₀ : 0 < x := one_pos.trans_le hx
  have hI : |∫ t in (1 : ℝ)..x, moebiusSum (x / t) * balazardEpsilonDeriv t| ≤
      (∫ t in (1 : ℝ)..x, |moebiusSum t|) / x := by
    refine (abs_integral_moebiusSum_div_mul_le (C := 1) hx₀.le fun t _ ↦ ?_).trans_eq (by ring)
    rw [abs_of_nonneg (balazardEpsilonDeriv_nonneg t)]
    exact balazardEpsilonDeriv_le t
  -- Balazard's identity leaves the polynomial terms and the integral term.
  rw [moebiusDivSum_eq_add_integral_balazardEpsilonDeriv hx,
    show ∀ a b c d : ℝ, a + b - c + d - a = b - c + d from fun a b c d ↦ by ring,
    add_comm ((∫ t in (1 : ℝ)..x, |moebiusSum t|) / x ^ 2)]
  refine (abs_add_le _ _).trans (add_le_add (abs_balazard_poly_le hx) ?_)
  rw [abs_div, abs_of_pos hx₀, sq, ← div_div]
  exact div_le_div_of_nonneg_right hI hx₀.le

/-- **Balazard's inequality**: for every real `x ≥ 0`,
`|m(x)| ≤ |M(x)| / x + x⁻² ∫_1^x |M(t)| dt + 8 / (3x)`. -/
theorem abs_moebiusDivSum_le_balazard (hx₀ : 0 ≤ x) :
    |moebiusDivSum x| ≤
      |moebiusSum x| / x + (∫ t in (1 : ℝ)..x, |moebiusSum t|) / x ^ 2 + 8 / (3 * x) := by
  calc |moebiusDivSum x| = |moebiusSum x / x + (moebiusDivSum x - moebiusSum x / x)| := by
        rw [add_sub_cancel]
    _ ≤ |moebiusSum x / x| + |moebiusDivSum x - moebiusSum x / x| := abs_add_le _ _
    _ ≤ _ := by
        rw [abs_div, abs_of_nonneg hx₀, add_assoc]
        gcongr
        exact abs_moebiusDivSum_sub_div_le_balazard hx₀

/-! ### El Marraki's identities and inequality -/

/-- **El Marraki's identity**: for every real `D ≥ 1`, `∫_1^D ⌊D / t⌋ M(t) dt / t = log D`. It is
Meissel's identity `∑_{n ≤ D} μ(n) ⌊D / n⌋ = 1` integrated against `dt / t`. -/
theorem integral_natFloor_div_mul_moebiusSum_div (hD : 1 ≤ D) :
    ∫ t in (1 : ℝ)..D, ⌊D / t⌋₊ * moebiusSum t / t = Real.log D := by
  have hD₀ : 0 < D := one_pos.trans_le hD
  -- Substitute `t = D / u`.
  have hsub : ∫ t in (1 : ℝ)..D, ⌊D / t⌋₊ * moebiusSum t / t =
      ∫ u in (1 : ℝ)..D, moebiusSum (D / u) * ((⌊u⌋₊ : ℝ) / u) := by
    have h := intervalIntegral.integral_div_sq_smul_comp_const_div D
      (notMem_uIcc_of_lt one_pos hD₀) (fun t ↦ ⌊D / t⌋₊ * moebiusSum t / t)
    rw [div_self hD₀.ne', div_one] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu₀ : 0 < u := one_pos.trans_le (uIcc_of_le hD ▸ hu).1
    simp only [smul_eq_mul, div_div_cancel₀ hD₀.ne']
    field_simp
  -- `⌊u⌋₊ / u` is interval integrable: it is measurable and bounded by `1` on `[1, D]`.
  have hint : IntervalIntegrable (fun u : ℝ ↦ (⌊u⌋₊ : ℝ) / u) volume 1 D := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (by fun_prop : Measurable fun u : ℝ ↦ (⌊u⌋₊ : ℝ) / u).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun u hu ↦ ?_))
    rw [uIoc_of_le hD] at hu
    have hu₀ : 0 < u := one_pos.trans hu.1
    dsimp only
    rw [Real.norm_of_nonneg (by positivity), norm_one, div_le_one hu₀]
    exact Nat.floor_le hu₀.le
  rw [hsub, ← sum_moebius_mul_integral_div_eq_integral hD₀.le hint]
  have hlog : ∀ n ∈ Finset.Icc 1 ⌊D⌋₊, (μ n : ℝ) * ∫ t in (1 : ℝ)..D / n, (⌊t⌋₊ : ℝ) / t =
      (μ n : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊D / n⌋₊, Real.log (D / ↑(n * k)) := by
    intro n _
    rw [← sum_Icc_log_div_eq_integral_natFloor_div]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, div_div]
  rw [sum_congr rfl hlog, sum_moebius_mul_sum_Icc_natFloor_div (fun m ↦ Real.log (D / m)) hD,
    Nat.cast_one, div_one]

/-- For every real `D ≥ 1`, `m(D) = M(D) / D + D⁻¹ ∫_1^D {D / t} M(t) dt / t + (log D) / D`,
where `{y} = Int.fract y = y - ⌊y⌋`. -/
theorem moebiusDivSum_eq_add_integral_fract (hD : 1 ≤ D) :
    moebiusDivSum D = moebiusSum D / D +
      (∫ t in (1 : ℝ)..D, Int.fract (D / t) * moebiusSum t / t) / D + Real.log D / D := by
  have hD₀ : 0 < D := one_pos.trans_le hD
  have hcont : ContinuousOn (fun t : ℝ ↦ D / t ^ 2) (Ici 1) :=
    continuousOn_const.div (continuousOn_pow 2) fun t ht ↦
      pow_ne_zero 2 (zero_lt_one.trans_le ht).ne'
  have h₁ : IntervalIntegrable (fun t ↦ moebiusSum t * (D / t ^ 2)) volume 1 D :=
    intervalIntegrable_moebiusSum_mul (hcont.locallyIntegrableOn measurableSet_Ici) 1 D
  have hfl : Measurable fun t : ℝ ↦ (⌊D / t⌋₊ : ℝ) * moebiusSum t / t := by fun_prop
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ (⌊D / t⌋₊ : ℝ) * moebiusSum t / t) volume 1 D := by
    refine (intervalIntegrable_const (c := D)).mono_fun hfl.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun t ht ↦ ?_))
    rw [uIoc_of_le hD] at ht
    have ht₀ : 0 < t := one_pos.trans ht.1
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hD₀.le, abs_div, abs_mul, Nat.abs_cast,
      abs_of_pos ht₀, div_le_iff₀ ht₀]
    calc (⌊D / t⌋₊ : ℝ) * |moebiusSum t| ≤ D / t * t := by
          gcongr
          · exact Nat.floor_le (div_pos hD₀ ht₀).le
          · exact abs_moebiusSum_le ht₀.le
      _ = D := div_mul_cancel₀ D ht₀.ne'
      _ ≤ D * t := le_mul_of_one_le_right hD₀.le ht.1.le
  have hsplit : ∫ t in (1 : ℝ)..D, Int.fract (D / t) * moebiusSum t / t =
      (∫ t in (1 : ℝ)..D, moebiusSum t * (D / t ^ 2)) -
        ∫ t in (1 : ℝ)..D, (⌊D / t⌋₊ : ℝ) * moebiusSum t / t := by
    rw [← intervalIntegral.integral_sub h₁ h₂]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht₀ : 0 < t := one_pos.trans_le (uIcc_of_le hD ▸ ht).1
    rw [← Int.self_sub_floor, ← natCast_floor_eq_intCast_floor (div_pos hD₀ ht₀).le]
    field_simp
  have hD2 : ∫ t in (1 : ℝ)..D, moebiusSum t * (D / t ^ 2) =
      D * ∫ t in (1 : ℝ)..D, moebiusSum t / t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hsplit, integral_natFloor_div_mul_moebiusSum_div hD, hD2, moebiusDivSum_eq_div_add_integral]
  field_simp
  ring

/-- **El Marraki's inequality**: for every real `D ≥ 1`,
`|m(D)| ≤ |M(D)| / D + D⁻¹ ∫_1^D |M(t)| dt / t + (log D) / D`. -/
theorem abs_moebiusDivSum_le_elMarraki (hD : 1 ≤ D) :
    |moebiusDivSum D| ≤
      |moebiusSum D| / D + (∫ t in (1 : ℝ)..D, |moebiusSum t| / t) / D + Real.log D / D := by
  have hD₀ : 0 < D := one_pos.trans_le hD
  have hI : |∫ t in (1 : ℝ)..D, Int.fract (D / t) * moebiusSum t / t| ≤
      ∫ t in (1 : ℝ)..D, |moebiusSum t| / t := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hD (.of_forall fun t ht ↦ ?_)
      (intervalIntegrable_abs_moebiusSum_div 1 D)
    have ht₀ : 0 < t := one_pos.trans ht.1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht₀,
      abs_of_nonneg (Int.fract_nonneg _)]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
  rw [moebiusDivSum_eq_add_integral_fract hD]
  have hlog : 0 ≤ Real.log D / D := div_nonneg (Real.log_nonneg hD) hD₀.le
  calc |moebiusSum D / D + (∫ t in (1 : ℝ)..D, Int.fract (D / t) * moebiusSum t / t) / D +
        Real.log D / D|
      ≤ |moebiusSum D / D| + |(∫ t in (1 : ℝ)..D, Int.fract (D / t) * moebiusSum t / t) / D| +
          |Real.log D / D| := abs_add_three _ _ _
    _ ≤ _ := by
        rw [abs_div, abs_div, abs_of_pos hD₀, abs_of_nonneg hlog]
        gcongr

/-! ### The inequalities under bounds for `M` on ranges -/

/-- **Balazard's inequality under range bounds.** Let `t₁ ≤ t₀ ≤ x` with `x > 0`. If
`|M(t)| ≤ c √t` on `[t₁, t₀]` and `|M(t)| ≤ ε(t) t` on `[t₀, x]`, with `t ↦ ε(t) t` integrable
there (for instance `ε` monotone), then
`|m(x)| ≤ ε(x) + x⁻² (∫_1^{t₁} |M(t)| dt + (2c / 3) (t₀^{3/2} - t₁^{3/2}) + ∫_{t₀}^x ε(t) t dt)
  + 8 / (3x)`. -/
theorem abs_moebiusDivSum_le_balazard_of_abs_moebiusSum_le {ε : ℝ → ℝ} {c t₀ t₁ : ℝ}
    (hx₀ : 0 < x) (ht₁₀ : t₁ ≤ t₀) (hx : t₀ ≤ x)
    (hc : ∀ t ∈ Icc t₁ t₀, |moebiusSum t| ≤ c * √t)
    (hε : ∀ t ∈ Icc t₀ x, |moebiusSum t| ≤ ε t * t)
    (hεi : IntervalIntegrable (fun t ↦ ε t * t) volume t₀ x) :
    |moebiusDivSum x| ≤ ε x + ((∫ t in (1 : ℝ)..t₁, |moebiusSum t|) +
        2 * c / 3 * (t₀ ^ (3 / 2 : ℝ) - t₁ ^ (3 / 2 : ℝ)) + ∫ t in t₀..x, ε t * t) / x ^ 2 +
      8 / (3 * x) := by
  have hMx : |moebiusSum x| / x ≤ ε x := by
    rw [div_le_iff₀ hx₀]
    exact hε x ⟨hx, le_rfl⟩
  have hsqrt : ∫ t in t₁..t₀, c * √t = 2 * c / 3 * (t₀ ^ (3 / 2 : ℝ) - t₁ ^ (3 / 2 : ℝ)) := by
    simp only [Real.sqrt_eq_rpow, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
    norm_num
    ring
  have hmid : ∫ t in t₁..t₀, |moebiusSum t| ≤
      2 * c / 3 * (t₀ ^ (3 / 2 : ℝ) - t₁ ^ (3 / 2 : ℝ)) :=
    hsqrt ▸ intervalIntegral.integral_mono_on ht₁₀ (intervalIntegrable_abs_moebiusSum _ _)
      ((continuous_const.mul Real.continuous_sqrt).intervalIntegrable _ _) hc
  have hlast : ∫ t in t₀..x, |moebiusSum t| ≤ ∫ t in t₀..x, ε t * t :=
    intervalIntegral.integral_mono_on hx (intervalIntegrable_abs_moebiusSum _ _) hεi hε
  have hsplit : ∫ t in (1 : ℝ)..x, |moebiusSum t| = (∫ t in (1 : ℝ)..t₁, |moebiusSum t|) +
      (∫ t in t₁..t₀, |moebiusSum t|) + ∫ t in t₀..x, |moebiusSum t| := by
    rw [intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_abs_moebiusSum _ _)
        (intervalIntegrable_abs_moebiusSum _ _),
      intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_abs_moebiusSum _ _)
        (intervalIntegrable_abs_moebiusSum _ _)]
  refine (abs_moebiusDivSum_le_balazard hx₀.le).trans ?_
  rw [hsplit]
  gcongr

/-- **El Marraki's inequality under a range bound.** Let `0 < t₀ ≤ D` with `D ≥ 1`. If
`|M(t)| ≤ ε(t) t` on `[t₀, D]`, with `ε` integrable there (for instance monotone), then
`|m(D)| ≤ ε(D) + D⁻¹ (∫_1^{t₀} |M(t)| dt / t + ∫_{t₀}^D ε(t) dt) + (log D) / D`. -/
theorem abs_moebiusDivSum_le_elMarraki_of_abs_moebiusSum_le {ε : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hD : t₀ ≤ D) (hD₁ : 1 ≤ D)
    (hε : ∀ t ∈ Icc t₀ D, |moebiusSum t| ≤ ε t * t)
    (hεi : IntervalIntegrable ε volume t₀ D) :
    |moebiusDivSum D| ≤ ε D + ((∫ t in (1 : ℝ)..t₀, |moebiusSum t| / t) + ∫ t in t₀..D, ε t) / D +
      Real.log D / D := by
  have hD₀ : 0 < D := one_pos.trans_le hD₁
  have hMD : |moebiusSum D| / D ≤ ε D := by
    rw [div_le_iff₀ hD₀]
    exact hε D ⟨hD, le_rfl⟩
  have hlast : ∫ t in t₀..D, |moebiusSum t| / t ≤ ∫ t in t₀..D, ε t :=
    intervalIntegral.integral_mono_on hD (intervalIntegrable_abs_moebiusSum_div _ _) hεi
      fun t ht ↦ (div_le_iff₀ (ht₀.trans_le ht.1)).mpr (hε t ht)
  refine (abs_moebiusDivSum_le_elMarraki hD₁).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t₀)
    (intervalIntegrable_abs_moebiusSum_div _ _) (intervalIntegrable_abs_moebiusSum_div _ _)]
  gcongr

end TauCeti
