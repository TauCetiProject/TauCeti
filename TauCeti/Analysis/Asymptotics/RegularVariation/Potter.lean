/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Potter's bounds

For a measurable regularly varying function, ratios at two large arguments are controlled
by powers of the argument ratio, even when that ratio leaves every compact subset of the
positive half-line. This gives polynomial control of norming sequences in local limit theorems.

We prove Potter's bounds (Bingham, Goldie and Teugels, *Regular Variation*, Theorem 1.5.6(iii))
by chaining the additive uniform convergence theorem over unit intervals in logarithmic
coordinates.
-/

public section

open Filter Real Topology

namespace TauCeti

/-- Additive Potter bound. If every fixed increment of a measurable function tends to zero,
then on a sufficiently late half-line its oscillation between any two points is bounded by
an affine function of their distance with arbitrarily small positive slope and intercept. -/
theorem exists_abs_sub_le_of_tendsto_add_sub {f : ℝ → ℝ} (hf : Measurable f)
    (hlim : ∀ u, Tendsto (fun y ↦ f (y + u) - f y) atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ x y : ℝ, T ≤ x → T ≤ y → |f y - f x| ≤ δ + ε * |y - x| := by
  have hu := tendstoUniformlyOn_add_sub_of_tendsto hf hlim 0 1
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp hu _ (lt_min hε hδ))
  have step (x u : ℝ) (hx : T ≤ x) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      |f (x + u) - f x| < min ε δ := by
    simpa only [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] using hT x hx u hu
  refine ⟨T, ?_⟩
  intro x y hx hy
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm y x]
    exact this y x hy hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  obtain ⟨n, hn⟩ := exists_nat_gt (y - x)
  induction n generalizing x with
  | zero => simp at hn; linarith
  | succ n ih =>
    by_cases h : y ≤ x + 1
    · have hs := step x (y - x) hx ⟨sub_nonneg.mpr hxy, by linarith⟩
      rw [add_sub_cancel] at hs
      exact (lt_min_iff.mp hs).2.le.trans (le_add_of_nonneg_right
        (mul_nonneg hε.le (sub_nonneg.mpr hxy)))
    push_cast at hn
    have hi := ih (x + 1) (by linarith) (by linarith) (by linarith)
    refine (abs_sub_le _ (f (x + 1)) _).trans ?_
    linarith [(lt_min_iff.mp (step x 1 hx ⟨zero_le_one, le_rfl⟩)).1]

variable {ρ : ℝ} {U : ℝ → ℝ}

/-- Potter's bound in logarithmic coordinates controls both signs of the error after
subtracting the linear term of slope `ρ`. -/
theorem IsRegularlyVarying.exists_abs_log_exp_sub_le (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ x y : ℝ, T ≤ x → T ≤ y →
      |(log (U (exp y)) - ρ * y) - (log (U (exp x)) - ρ * x)| ≤ δ + ε * |y - x| :=
  exists_abs_sub_le_of_tendsto_add_sub
    (f := fun t ↦ log (U (exp t)) - ρ * t)
    ((measurable_log.comp (hU.comp measurable_exp)).sub (measurable_const_mul ρ))
    h.tendsto_log_exp_add_sub hε hδ

/-- **Potter's bounds** for measurable regularly varying functions, with any prescribed
constant greater than one. The threshold is common to both arguments and both powers. -/
theorem IsRegularlyVarying.potter_bound (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    {ε C : ℝ} (hε : 0 < ε) (hC : 1 < C) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ (∀ x ≥ x₀, 0 < U x) ∧ ∀ x y : ℝ, x₀ ≤ x → x₀ ≤ y →
      U y / U x ≤ C * max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε)) := by
  have hC' : 0 < C := zero_lt_one.trans hC
  obtain ⟨T, hT⟩ := h.exists_abs_log_exp_sub_le hU hε (log_pos hC)
  obtain ⟨A, hA⟩ := eventually_atTop.1 h.eventually_pos
  refine ⟨max A (exp T), lt_max_of_lt_right (exp_pos _),
    fun x hx ↦ hA x ((le_max_left _ _).trans hx), ?_⟩
  intro x y hx hy
  obtain ⟨hxA, hxT⟩ := max_le_iff.mp hx
  obtain ⟨hyA, hyT⟩ := max_le_iff.mp hy
  have hx' := (exp_pos _).trans_le hxT
  have hy' := (exp_pos _).trans_le hyT
  have hUx := hA x hxA
  have hUy := hA y hyA
  have hs := (le_abs_self _).trans (hT (log x) (log y)
    ((le_log_iff_exp_le hx').mpr hxT) ((le_log_iff_exp_le hy').mpr hyT))
  simp only [exp_log hx', exp_log hy'] at hs
  have hlog : log (U y) - log (U x) ≤ log C +
      max ((log y - log x) * (ρ + ε)) ((log y - log x) * (ρ - ε)) := by
    rcases le_total (log x) (log y) with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hs
      linarith [le_max_left ((log y - log x) * (ρ + ε)) ((log y - log x) * (ρ - ε))]
    · rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hs
      linarith [le_max_right ((log y - log x) * (ρ + ε)) ((log y - log x) * (ρ - ε))]
  calc
    U y / U x = exp (log (U y) - log (U x)) := by rw [exp_sub, exp_log hUy, exp_log hUx]
    _ ≤ exp (log C + max ((log y - log x) * (ρ + ε)) ((log y - log x) * (ρ - ε))) :=
      exp_le_exp.mpr hlog
    _ = C * max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε)) := by
      simp only [exp_add, exp_log hC', exp_monotone.map_max, rpow_def_of_pos (div_pos hy' hx'),
        log_div hy'.ne' hx'.ne']

/-- A measurable regularly varying function eventually lies between the powers of index
`ρ - ε` and `ρ + ε`. At index zero this gives subpolynomial growth and decay. -/
theorem IsRegularlyVarying.eventually_rpow_le_and_le_rpow (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, x ^ (ρ - ε) ≤ U x ∧ U x ≤ x ^ (ρ + ε) := by
  obtain ⟨T, hT⟩ := h.exists_abs_log_exp_sub_le hU (half_pos hε) one_pos
  -- Absorb the fixed error at T into the remaining half of the exponent.
  let B := |log (U (exp T)) - ρ * T| + 1 - ε / 2 * T
  filter_upwards [h.eventually_pos, eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop T),
    tendsto_log_atTop.eventually (eventually_ge_atTop (B / (ε / 2)))] with x hUx hx hxT hxB
  have hb : B ≤ log x * (ε / 2) := (div_le_iff₀ (half_pos hε)).mp hxB
  have hs := hT T (log x) le_rfl hxT
  rw [exp_log hx, abs_of_nonneg (sub_nonneg.mpr hxT)] at hs
  have hbound : |log (U x) - ρ * log x| ≤ ε * log x := by
    unfold B at hb
    linarith [abs_sub_abs_le_abs_sub (log (U x) - ρ * log x) (log (U (exp T)) - ρ * T)]
  rw [← log_le_log_iff (by positivity) hUx, ← log_le_log_iff hUx (by positivity),
    log_rpow hx, log_rpow hx]
  constructor <;> linarith [abs_le.mp hbound]

/-- A measurable function regularly varying with positive index tends to `∞`. -/
theorem IsRegularlyVarying.tendsto_atTop (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (hρ : 0 < ρ) : Tendsto U atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (half_pos hρ))
  filter_upwards [h.eventually_rpow_le_and_le_rpow hU (half_pos hρ)] with x hx
  simpa only [sub_half] using hx.1

/-- A measurable function regularly varying with negative index tends to `0`. -/
theorem IsRegularlyVarying.tendsto_nhds_zero (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (hρ : ρ < 0) : Tendsto U atTop (𝓝 0) := by
  simpa [Pi.inv_def] using (h.inv.tendsto_atTop hU.inv (neg_pos.2 hρ)).inv_tendsto_atTop

end TauCeti
