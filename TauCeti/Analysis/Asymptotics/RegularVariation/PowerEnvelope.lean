/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Power envelopes of regularly varying functions

Potter's bounds control `f(y) / f(x)` when both arguments are large. Integral transforms such as
the Mellin convolution `∫_{(0,∞)} k(u) f(x/u) du/u` also evaluate `f` near `0`. This file adds a
power bound near `0` and extends Potter's bounds to all of `(0, ∞)`, as needed for dominated
convergence in Abelian and Tauberian theorems for such transforms.

A function `f` has a *left power bound* of order `p` if it is measurable and `|f x| ≤ C_b x ^ p`
on every interval `(0, b]`. If moreover `f` is regularly varying with index `p`, then for every
`ε > 0`:

* `|f y| ≤ C (y ^ p + y ^ (p + ε))` for all `y > 0`;
* `|f (x u)| ≤ C f(x) u ^ p max (u ^ ε) (u ^ (-ε))` for all large `x` and all `u > 0`. Where `x u`
  is large this is Potter's bound, and where `x u` is small the left power bound is compensated by
  the lower bound `f(x) ≥ x ^ (p - ε)`.

## Main definitions

* `TauCeti.HasLeftPowerBound f p`: `f` is measurable and `|f x| ≤ C_b x ^ p` on every `(0, b]`.

## Main statements

* `TauCeti.hasLeftPowerBound_rpow`, `TauCeti.hasLeftPowerBound_of_eqOn_zero`: powers, and
  measurable functions vanishing near `0` and bounded on each `(0, b]`, have left power bounds.
* `TauCeti.HasLeftPowerBound.indicator`: restriction to a measurable set keeps a left power bound.
* `TauCeti.IsRegularlyVarying.exists_abs_le_rpow_add_rpow`: the global bound
  `|f y| ≤ C (y ^ p + y ^ (p + ε))`.
* `TauCeti.IsRegularlyVarying.exists_abs_comp_mul_le`: the two-sided power envelope
  `|f (x u)| ≤ C f(x) u ^ p max (u ^ ε) (u ^ (-ε))`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1987, Theorem 1.5.6 (Potter's bounds) and the proof of Theorem 4.1.6.
-/

public section

open Set Filter Real

namespace TauCeti

variable {f : ℝ → ℝ} {p : ℝ}

/-! ### The power bound near zero -/

/-- `f` has a **left power bound** of order `p` if `f` is measurable and, on every interval
`(0, b]`, `|f x| ≤ C x ^ p` for some `C > 0`. Exact powers `x ^ p` have this property, and so does
every measurable function which vanishes near `0` and is bounded on each `(0, b]`. -/
def HasLeftPowerBound (f : ℝ → ℝ) (p : ℝ) : Prop :=
  Measurable f ∧ ∀ b > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 b, |f x| ≤ C * x ^ p

/-- `f` has a left power bound of order `p` exactly when it is measurable and bounded by a
multiple of `x ^ p` on every interval `(0, b]`. -/
theorem hasLeftPowerBound_iff :
    HasLeftPowerBound f p ↔
      Measurable f ∧ ∀ b > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 b, |f x| ≤ C * x ^ p :=
  (Iff.rfl) -- Definitional unfolding.

/-- A function with a left power bound is measurable. -/
theorem HasLeftPowerBound.measurable (hf : HasLeftPowerBound f p) : Measurable f :=
  (hasLeftPowerBound_iff.1 hf).1

/-- A function with a left power bound of order `p` is bounded by a multiple of `x ^ p` on each
interval `(0, b]`. For `b ≤ 0` the interval is empty. -/
theorem HasLeftPowerBound.exists_abs_le (hf : HasLeftPowerBound f p) (b : ℝ) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 b, |f x| ≤ C * x ^ p := by
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨1, one_pos, fun x hx ↦ absurd (hx.1.trans_le hx.2) hb.not_gt⟩
  · exact (hasLeftPowerBound_iff.1 hf).2 b hb

/-- The power `x ↦ x ^ p` has a left power bound of order `p`. -/
theorem hasLeftPowerBound_rpow (p : ℝ) : HasLeftPowerBound (fun x ↦ x ^ p) p :=
  hasLeftPowerBound_iff.2 ⟨by fun_prop, fun _ _ ↦ ⟨1, one_pos, fun x hx ↦ by
    rw [one_mul, abs_of_nonneg (rpow_nonneg hx.1.le p)]⟩⟩

/-- Restricting `f` to a measurable set keeps its left power bound, since
`|s.indicator f x| ≤ |f x|`. -/
theorem HasLeftPowerBound.indicator (hf : HasLeftPowerBound f p) {s : Set ℝ}
    (hs : MeasurableSet s) : HasLeftPowerBound (s.indicator f) p :=
  hasLeftPowerBound_iff.2 ⟨hf.measurable.indicator hs, fun b _ ↦
    (hf.exists_abs_le b).imp fun _ ⟨hC, h⟩ ↦ ⟨hC, fun x hx ↦
      (norm_indicator_le_norm_self (s := s) (f := f) (a := x)).trans (h x hx)⟩⟩

/-- A measurable function which vanishes on some `(0, a)` and is bounded on every `(0, b]` has a
left power bound of every order. -/
theorem hasLeftPowerBound_of_eqOn_zero (hf : Measurable f) {a : ℝ} (ha : 0 < a)
    (h0 : EqOn f 0 (Ioo 0 a)) (hbdd : ∀ b > (0 : ℝ), ∃ M, ∀ x ∈ Ioc 0 b, |f x| ≤ M) (p : ℝ) :
    HasLeftPowerBound f p := by
  refine hasLeftPowerBound_iff.2 ⟨hf, fun b hb ↦ ?_⟩
  obtain ⟨M, hM⟩ := hbdd b hb
  have hm : 0 < min (a ^ p) (b ^ p) := lt_min (rpow_pos_of_pos ha p) (rpow_pos_of_pos hb p)
  refine ⟨(|M| + 1) / min (a ^ p) (b ^ p), by positivity, fun x hx ↦ ?_⟩
  rcases lt_or_ge x a with hxa | hxa
  · rw [h0 ⟨hx.1, hxa⟩, Pi.zero_apply, abs_zero]
    exact mul_nonneg (by positivity) (rpow_nonneg hx.1.le p)
  calc |f x| ≤ |M| + 1 :=
        (hM x hx).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    _ = (|M| + 1) / min (a ^ p) (b ^ p) * min (a ^ p) (b ^ p) := (div_mul_cancel₀ _ hm.ne').symm
    _ ≤ (|M| + 1) / min (a ^ p) (b ^ p) * x ^ p :=
      mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- On `[a, b]` the power `x ^ p` is at least `a ^ p` or at least `b ^ p`, by the sign of `p`.
  rcases le_total 0 p with hp | hp
  · exact (min_le_left _ _).trans (rpow_le_rpow ha.le hxa hp)
  · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos (ha.trans_le hxa) hx.2 hp)

/-! ### Power bounds for regularly varying functions -/

/-- A measurable function, regularly varying with index `p` and with a left power bound of
order `p`, is bounded on all of `(0, ∞)` by `C (y ^ p + y ^ (p + ε))`, for every `ε > 0`. -/
theorem IsRegularlyVarying.exists_abs_le_rpow_add_rpow (hr : IsRegularlyVarying p f)
    (hf : HasLeftPowerBound f p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ y > (0 : ℝ), |f y| ≤ C * (y ^ p + y ^ (p + ε)) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hr.eventually_rpow_le_and_le_rpow hf.measurable hε)
  obtain ⟨C, hC, hCb⟩ := hf.exists_abs_le (max X 1)
  refine ⟨max C 1, by positivity, fun y hy ↦ ?_⟩
  have h1 : 0 ≤ y ^ p := rpow_nonneg hy.le p
  have h2 : 0 ≤ y ^ (p + ε) := rpow_nonneg hy.le _
  rcases le_or_gt y (max X 1) with hyX | hyX
  · calc |f y| ≤ C * y ^ p := hCb y ⟨hy, hyX⟩
      _ ≤ max C 1 * y ^ p := mul_le_mul_of_nonneg_right (le_max_left C 1) h1
      _ ≤ max C 1 * (y ^ p + y ^ (p + ε)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h2) (by positivity)
  · have hy' := hX y ((le_max_left _ _).trans hyX.le)
    rw [abs_of_nonneg ((rpow_nonneg hy.le _).trans hy'.1)]
    calc f y ≤ y ^ (p + ε) := hy'.2
      _ ≤ 1 * (y ^ p + y ^ (p + ε)) := by rw [one_mul]; exact le_add_of_nonneg_left h1
      _ ≤ max C 1 * (y ^ p + y ^ (p + ε)) :=
        mul_le_mul_of_nonneg_right (le_max_right C 1) (add_nonneg h1 h2)

/-- **Two-sided power envelope.** Let `f` be measurable, regularly varying with index `p`, and
with a left power bound of order `p`. For every `ε > 0` there are `C > 0` and `X > 0` such that
`|f (x u)| ≤ C f(x) u ^ p max (u ^ ε) (u ^ (-ε))` for all `x ≥ X` and all `u > 0`. -/
theorem IsRegularlyVarying.exists_abs_comp_mul_le (hr : IsRegularlyVarying p f)
    (hf : HasLeftPowerBound f p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ X > (0 : ℝ), ∀ x ≥ X, ∀ u > (0 : ℝ),
      |f (x * u)| ≤ C * f x * u ^ p * max (u ^ ε) (u ^ (-ε)) := by
  obtain ⟨x₀, hx₀, hpos, hpot⟩ := hr.potter_bound hf.measurable hε one_lt_two
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 (hr.eventually_rpow_le_and_le_rpow hf.measurable hε)
  obtain ⟨C₀, hC₀, hC₀b⟩ := hf.exists_abs_le x₀
  refine ⟨max 2 (C₀ * x₀ ^ ε), by positivity, max x₀ X₁, lt_max_of_lt_left hx₀,
    fun x hx u hu ↦ ?_⟩
  have hxx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := hx₀.trans_le hxx₀
  have hfx : 0 < f x := hpos x hxx₀
  have hup : 0 < u ^ p := rpow_pos_of_pos hu p
  rcases le_or_gt x₀ (x * u) with hxu | hxu
  · -- Where `x u` is large, this is Potter's bound.
    have h := hpot x (x * u) hxx₀ hxu
    rw [mul_div_cancel_left₀ u hx0.ne', rpow_add hu, sub_eq_add_neg, rpow_add hu,
      ← mul_max_of_nonneg _ _ hup.le, div_le_iff₀ hfx] at h
    rw [abs_of_pos (hpos _ hxu)]
    calc f (x * u) ≤ 2 * (u ^ p * max (u ^ ε) (u ^ (-ε))) * f x := h
      _ = 2 * f x * u ^ p * max (u ^ ε) (u ^ (-ε)) := by ring
      _ ≤ max 2 (C₀ * x₀ ^ ε) * f x * u ^ p * max (u ^ ε) (u ^ (-ε)) := by
        gcongr
        exact le_max_left _ _
  · -- Where `x u` is small, the left power bound and `x ^ (p - ε) ≤ f x` give the bound.
    have hlow : x ^ (p - ε) ≤ f x := (hX₁ x ((le_max_right _ _).trans hx)).1
    have hxe : x ^ ε ≤ x₀ ^ ε * u ^ (-ε) := by
      rw [rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hu ε),
        ← mul_rpow hx0.le hu.le]
      exact rpow_le_rpow (by positivity) hxu.le hε.le
    have hxp : x ^ p ≤ f x * (x₀ ^ ε * u ^ (-ε)) := by
      calc x ^ p = x ^ (p - ε) * x ^ ε := by rw [← rpow_add hx0, sub_add_cancel]
        _ ≤ f x * (x₀ ^ ε * u ^ (-ε)) :=
          mul_le_mul hlow hxe (rpow_nonneg hx0.le ε) hfx.le
    calc |f (x * u)| ≤ C₀ * (x * u) ^ p := hC₀b _ ⟨mul_pos hx0 hu, hxu.le⟩
      _ = C₀ * x ^ p * u ^ p := by rw [mul_rpow hx0.le hu.le, mul_assoc]
      _ ≤ C₀ * (f x * (x₀ ^ ε * u ^ (-ε))) * u ^ p := by gcongr
      _ = C₀ * x₀ ^ ε * f x * u ^ p * u ^ (-ε) := by ring
      _ ≤ max 2 (C₀ * x₀ ^ ε) * f x * u ^ p * max (u ^ ε) (u ^ (-ε)) := by
        gcongr
        · exact le_max_right _ _
        · exact le_max_right _ _

end TauCeti
