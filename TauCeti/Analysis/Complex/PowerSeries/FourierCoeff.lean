/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Analytic.Basic
import TauCeti.Analysis.Complex.Laurent.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Cauchy coefficients as Fourier coefficients of boundary values

For a function `f : ℂ → E` and a circle `C(c, R)` with `R ≠ 0`, write
`bₘ = ∫ θ in 0..2π, (R e^{iθ}) ^ m • f (c + R e^{iθ})`. In the standard convention
`f̂(n) = (2π)⁻¹ ∫ e^{-inθ} f`, `bₘ` is `2π Rᵐ` times the `(-m)`-th Fourier coefficient of
`θ ↦ f (c + R e^{iθ})`. This file records:

* the circle integral of `(z - c) ^ (m - 1) • f z` is `I • bₘ`
  (`TauCeti.circleIntegral_sub_zpow_sub_one_smul`);
* the coefficients of the Cauchy power series `cauchyPowerSeries f c R` are
  `(2π)⁻¹ • b₋ₙ` (`TauCeti.coeff_cauchyPowerSeries`);
* for `f` continuous on the closed disc and complex differentiable off a countable set in the
  open disc, the integrals `bₘ` with `m > 0`, that is the negative-degree Fourier coefficients,
  vanish by Cauchy's theorem
  (`TauCeti.intervalIntegral_circleMap_zpow_smul_eq_zero_of_differentiable_on_off_countable`,
  and `DiffContOnCl.intervalIntegral_circleMap_zpow_smul_eq_zero` for `f` holomorphic on the open
  disc and continuous on its closure); on the unit circle, read as a
  function on `AddCircle (2 * π)`, its negative Fourier coefficients vanish
  (`DiffContOnCl.fourierCoeff_comp_toCircle_eq_zero`);
* on the unit circle, the angle integral of `w ^ m * F w` and the circle integral of `z ^ j * F z`
  are `2π` and `2π i` times Fourier coefficients of `θ ↦ F(e^{iθ})` on `[0, 2π]`
  (`TauCeti.intervalIntegral_circleMap_zpow_mul`, `TauCeti.circleIntegral_pow_mul`);
* the Fourier coefficients of the boundary defect `θ ↦ e^{ikθ} conj (T(e^{iθ})) - T(e^{iθ})` are
  `conj (a (k - n)) - a n` in terms of those `a` of `θ ↦ T(e^{iθ})`
  (`TauCeti.fourierCoeffOn_circleMap_zpow_mul_conj_sub`);
* on the unit circle, the coefficients of `cauchyPowerSeries F 0 1` are the Fourier coefficients
  of `θ ↦ F(e^{iθ})` (`TauCeti.coeff_cauchyPowerSeries_zero_one`), so the Cauchy integral
  `(2 π i)⁻¹ ∮_{|w| = 1} φ(w) / (w - z) dw` is the power series `∑ zⁿ cₙ` on the open disc, with
  `cₙ` the Fourier coefficients of `θ ↦ φ(e^{iθ})`
  (`TauCeti.hasSum_pow_smul_fourierCoeffOn_two_pi_I_inv_smul_circleIntegral_sub_inv_smul`);
* conversely, a function holomorphic on the open unit disc, continuous on the closed disc and
  equal on the open disc to a power series `∑ zⁿ aₙ` has `aₙ` as the `n`-th Fourier coefficient of
  its boundary values for every `n ≥ 0`, whether or not the series converges on the circle
  (`DiffContOnCl.fourierCoeffOn_circleMap_eq_of_hasSum`): both are its Taylor coefficients;
* rescaling to the unit disc, for `g` complex differentiable on `ball c ρ` and `|r| < ρ`, the
  Fourier coefficients of `θ ↦ g (c + r e^{iθ})` are `rⁿ (n!)⁻¹ g⁽ⁿ⁾(c)` for `n ≥ 0`
  (`DifferentiableOn.fourierCoeffOn_circleMap_natCast`) and vanish for `n < 0`
  (`DifferentiableOn.fourierCoeffOn_circleMap_eq_zero_of_neg`);
* hence the `L¹` form of Cauchy's estimate: `‖aₙ‖ |r|ⁿ` is at most the mean of `‖∑ zⁿ aₙ‖` over the
  circle of radius `|r|` inside the disc of convergence
  (`TauCeti.norm_mul_abs_pow_le_integral_norm_circleMap`).
-/

public section

open Complex Metric Set
open scoped ComplexConjugate NNReal ENNReal Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti

/-- A circle integral against `(z - c) ^ (m - 1)`, written in the angle variable. -/
theorem circleIntegral_sub_zpow_sub_one_smul (f : ℂ → E) (c : ℂ) {R : ℝ} (hR : R ≠ 0) (m : ℤ) :
    (∮ z in C(c, R), (z - c) ^ (m - 1) • f z) =
      I • ∫ θ in 0..2 * π, circleMap 0 R θ ^ m • f (circleMap c R θ) := by
  rw [circleIntegral, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hz : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR
  simp only [deriv_circleMap, circleMap_sub_center, smul_smul, zpow_sub_one₀ hz]
  congr 1
  field_simp

/-- The coefficients of the Cauchy power series of `f` on the circle `C(c, R)` are the Fourier
coefficients of `θ ↦ f (c + R e^{iθ})`, weighted by `R⁻ⁿ`. -/
theorem coeff_cauchyPowerSeries (f : ℂ → E) (c : ℂ) {R : ℝ} (hR : R ≠ 0) (n : ℕ) :
    (cauchyPowerSeries f c R).coeff n =
      (2 * π : ℂ)⁻¹ • ∫ θ in 0..2 * π, circleMap 0 R θ ^ (-(n : ℤ)) • f (circleMap c R θ) := by
  have h := (cauchyPowerSeries f c R).apply_eq_pow_smul_coeff (n := n) (z := 1)
  rw [one_pow, one_smul] at h
  have hint : (∮ z in C(c, R), (1 / (z - c)) ^ n • (z - c)⁻¹ • f z) =
      ∮ z in C(c, R), (z - c) ^ (-(n : ℤ) - 1) • f z := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hz0 : circleMap c R θ - c ≠ 0 := sub_ne_zero.mpr (circleMap_ne_center hR)
    simp only [smul_smul, zpow_sub_one₀ hz0, zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [← h, cauchyPowerSeries_apply, hint, circleIntegral_sub_zpow_sub_one_smul f c hR, smul_smul]
  congr 1
  field_simp

/-- For a function continuous on a closed disc and complex differentiable off a countable set in
the open disc, the integrals `∫ θ in 0..2π, (R e^{iθ}) ^ m • f (c + R e^{iθ})` with `m > 0`
vanish: these are the negative-degree Fourier coefficients of the boundary values. This is
`TauCeti.circleLaurentCoeff_eq_zero_of_differentiable_on_off_countable_of_neg`, a form of Cauchy's
theorem, written in the angle variable. -/
theorem intervalIntegral_circleMap_zpow_smul_eq_zero_of_differentiable_on_off_countable
    {f : ℂ → E} {c : ℂ} {R : ℝ} {s : Set ℂ} (hR : 0 ≤ R) (hs : s.Countable)
    (hc : ContinuousOn f (closedBall c R)) (hd : ∀ z ∈ ball c R \ s, DifferentiableAt ℂ f z)
    {m : ℤ} (hm : 0 < m) :
    ∫ θ in 0..2 * π, circleMap 0 R θ ^ m • f (circleMap c R θ) = 0 := by
  rcases hR.eq_or_lt with rfl | hR
  · simp [zero_zpow _ hm.ne']
  have h := circleLaurentCoeff_eq_zero_of_differentiable_on_off_countable_of_neg hR.le hs hc hd
    (neg_neg_iff_pos.2 hm)
  rw [circleLaurentCoeff_def, neg_neg, circleIntegral_sub_zpow_sub_one_smul f c hR.ne',
    smul_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero (by simp [Real.pi_ne_zero]) I_ne_zero)

end TauCeti

/-- For a function holomorphic on an open disc and continuous on its closure, the integrals
`∫ θ in 0..2π, (R e^{iθ}) ^ m • f (c + R e^{iθ})` with `m > 0` vanish, by Cauchy's theorem: these
are the negative-degree Fourier coefficients of the boundary values. See
`TauCeti.intervalIntegral_circleMap_zpow_smul_eq_zero_of_differentiable_on_off_countable` for a
countable exceptional set. -/
theorem DiffContOnCl.intervalIntegral_circleMap_zpow_smul_eq_zero {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hR : 0 ≤ R) {m : ℤ} (hm : 0 < m) :
    ∫ θ in 0..2 * π, circleMap 0 R θ ^ m • f (circleMap c R θ) = 0 :=
  TauCeti.intervalIntegral_circleMap_zpow_smul_eq_zero_of_differentiable_on_off_countable hR
    Set.countable_empty hf.continuousOn_ball (fun _ hz ↦ hf.differentiableAt isOpen_ball hz.1) hm

local instance diffContOnClFourierCoeffTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- A function holomorphic on the open unit disc and continuous on its closure has vanishing
negative Fourier coefficients on the unit circle, read as a function on `AddCircle (2 * π)`. -/
theorem DiffContOnCl.fourierCoeff_comp_toCircle_eq_zero {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (ball 0 1)) {n : ℤ} (hn : n < 0) :
    AddCircle.fourierCoeff (fun x : AddCircle (2 * π) ↦ f (AddCircle.toCircle x)) n = 0 := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral (T := 2 * π) _ n 0, zero_add]
  have := hf.intervalIntegral_circleMap_zpow_smul_eq_zero zero_le_one (m := -n) (by omega)
  simp only [TauCeti.fourier_apply_eq_coe_toCircle_zpow, TauCeti.coe_toCircle_coe_eq_circleMap]
  simpa [zpow_neg] using this

namespace TauCeti

/-- The angle integral of `w ^ m * F w` over the unit circle is `2π` times the `-m`-th Fourier
coefficient of `θ ↦ F(e^{iθ})` on `[0, 2π]`. -/
theorem intervalIntegral_circleMap_zpow_mul (F : ℂ → ℂ) (m : ℤ) :
    ∫ θ in 0..2 * π, circleMap 0 1 θ ^ m * F (circleMap 0 1 θ) =
      2 * π * AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ F (circleMap 0 1 θ)) (-m) := by
  rw [← fourierCoeff_comp_toCircle,
      AddCircle.fourierCoeff_eq_intervalIntegral (T := 2 * π) _ (-m) 0,
    zero_add]
  simp only [fourier_apply_eq_coe_toCircle_zpow, coe_toCircle_coe_eq_circleMap, neg_neg,
    smul_eq_mul, real_smul]
  push_cast
  field_simp

/-- The circle integral of `z ^ j * F z` over the unit circle is `2π i` times the `-(j + 1)`-th
Fourier coefficient of `θ ↦ F(e^{iθ})` on `[0, 2π]`. -/
theorem circleIntegral_pow_mul (F : ℂ → ℂ) (j : ℕ) :
    (∮ z in C(0, 1), z ^ j * F z) =
      I * (2 * π * AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ F (circleMap 0 1 θ))
        (-((j : ℤ) + 1))) := by
  have h := circleIntegral_sub_zpow_sub_one_smul F 0 one_ne_zero ((j : ℤ) + 1)
  simp only [sub_zero, add_sub_cancel_right, zpow_natCast, smul_eq_mul] at h
  rw [h, intervalIntegral_circleMap_zpow_mul]

/-- The coefficients of the Cauchy power series of `F` on the unit circle are the Fourier
coefficients of `θ ↦ F(e^{iθ})` on `[0, 2π]`. -/
theorem coeff_cauchyPowerSeries_zero_one (F : ℂ → E) (n : ℕ) :
    (cauchyPowerSeries F 0 1).coeff n =
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ F (circleMap 0 1 θ)) n := by
  rw [coeff_cauchyPowerSeries F 0 one_ne_zero, ← fourierCoeff_comp_toCircle,
    AddCircle.fourierCoeff_eq_intervalIntegral (T := 2 * π) _ n 0, zero_add]
  simp only [fourier_apply_eq_coe_toCircle_zpow, coe_toCircle_coe_eq_circleMap, one_div,
    ← ofReal_ofNat, ← ofReal_mul, ← ofReal_inv]
  exact Complex.coe_smul _ _

/-- **The Taylor series of the Cauchy integral.** For a function `φ` integrable on the unit circle,
the Cauchy integral `(2 π i)⁻¹ ∮_{|w| = 1} φ(w) / (w - z) dw` is the power series `∑ zⁿ cₙ` on the
open unit disc, where `cₙ` is the `n`-th Fourier coefficient of `θ ↦ φ(e^{iθ})` on `[0, 2π]`. -/
theorem hasSum_pow_smul_fourierCoeffOn_two_pi_I_inv_smul_circleIntegral_sub_inv_smul
    {φ : ℂ → E} (hφ : CircleIntegrable φ 0 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ φ (circleMap 0 1
        θ)) n)
      ((2 * π * I)⁻¹ • ∮ w in C(0, 1), (w - z)⁻¹ • φ w) := by
  have h := (hasFPowerSeriesOn_cauchy_integral (R := 1) (by simpa using hφ) one_pos).hasSum
    (y := z) (by rw [Metric.eball_coe, NNReal.coe_one]; exact hz)
  simpa only [zero_add, NNReal.coe_one, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    coeff_cauchyPowerSeries_zero_one] using h

end TauCeti

/-- **The boundary Fourier coefficients of a power series.** If `H` is holomorphic on the open unit
disc, continuous on the closed disc, and equal on the open disc to a power series `∑ zⁿ aₙ`, then
for every `n ≥ 0` the `n`-th Fourier coefficient of `θ ↦ H(e^{iθ})` on `[0, 2π]` is `aₙ`. The
negative coefficients vanish (`DiffContOnCl.fourierCoeff_comp_toCircle_eq_zero`). -/
theorem DiffContOnCl.fourierCoeffOn_circleMap_eq_of_hasSum [CompleteSpace E] {H : ℂ → E}
    {a : ℕ → E}
    (hH : DiffContOnCl ℂ H (ball 0 1))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (H z)) (n : ℕ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ H (circleMap 0 1 θ)) n = a n := by
  have h₂ : HasFPowerSeriesOnBall H (TauCeti.mkPiRingSeries ℂ a) 0 1 :=
    TauCeti.hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum one_pos fun z hz ↦ by
      simpa only [zero_add] using ha z (by rwa [← eball_ofReal, ENNReal.ofReal_one])
  have hH' : DiffContOnCl ℂ H (ball 0 ((1 : ℝ≥0) : ℝ)) := by simpa using hH
  have h₁ := hH'.hasFPowerSeriesOnBall one_pos
  have hc := congrArg (fun q ↦ q.coeff n)
    (h₁.hasFPowerSeriesAt.eq_formalMultilinearSeries h₂.hasFPowerSeriesAt)
  simp only [NNReal.coe_one, TauCeti.coeff_cauchyPowerSeries_zero_one,
    TauCeti.coeff_mkPiRingSeries] at hc
  exact hc

/-- For `|r| < ρ`, the dilation `w ↦ c + r w` maps the closed unit disc into `ball c ρ`. -/
private theorem mapsTo_add_mul_closedBall_ball {c : ℂ} {ρ r : ℝ} (hr : |r| < ρ) :
    MapsTo (fun w : ℂ ↦ c + r * w) (closedBall 0 1) (ball c ρ) := fun w hw ↦ by
  rw [mem_closedBall_zero_iff] at hw
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg r) hw).trans_lt hr

/-- If `g` is complex differentiable on `ball c ρ` and `|r| < ρ`, the dilate `w ↦ g (c + r w)` is
complex differentiable on the closed unit disc. -/
private theorem DifferentiableOn.differentiableOn_closedBall_add_mul {g : ℂ → E} {c : ℂ}
    {ρ r : ℝ} (hg : DifferentiableOn ℂ g (ball c ρ)) (hr : |r| < ρ) :
    DifferentiableOn ℂ (fun w ↦ g (c + r * w)) (closedBall 0 1) :=
  hg.comp (by fun_prop) (mapsTo_add_mul_closedBall_ball hr)

/-- **The boundary Fourier coefficients on a smaller circle.** If `g` is complex differentiable on
the disc `ball c ρ` and `|r| < ρ`, then for every `n ≥ 0` the `n`-th Fourier coefficient on
`[0, 2π]` of `θ ↦ g (c + r e^{iθ})` is `rⁿ aₙ`, where `aₙ = (n!)⁻¹ • g⁽ⁿ⁾(c)` is the `n`-th Taylor
coefficient of `g` at `c`. The negative coefficients vanish
(`DifferentiableOn.fourierCoeffOn_circleMap_eq_zero_of_neg`). -/
theorem DifferentiableOn.fourierCoeffOn_circleMap_natCast [CompleteSpace E] {g : ℂ → E} {c : ℂ}
    {ρ r : ℝ} (hg : DifferentiableOn ℂ g (ball c ρ)) (hr : |r| < ρ) (n : ℕ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ g (circleMap c r θ)) n =
      (r : ℂ) ^ n • (n.factorial : ℂ)⁻¹ • iteratedDeriv n g c := by
  have hd := hg.differentiableOn_closedBall_add_mul hr
  -- The dilate `w ↦ g (c + r w)` has the power series `∑ wⁿ rⁿ aₙ` on the open unit disc.
  have h := DiffContOnCl.fourierCoeffOn_circleMap_eq_of_hasSum
    (a := fun n ↦ (r : ℂ) ^ n • (n.factorial : ℂ)⁻¹ • iteratedDeriv n g c)
    (hd.diffContOnCl_ball Subset.rfl) (fun w hw ↦ by
      refine (Complex.hasSum_taylorSeries_on_ball hg
        (mapsTo_add_mul_closedBall_ball hr (ball_subset_closedBall hw))).congr_fun fun n ↦ ?_
      simp only [add_sub_cancel_left, smul_smul]
      ring_nf) n
  simpa only [circleMap, zero_add, ofReal_one, one_mul] using h

/-- If `g` is complex differentiable on the disc `ball c ρ` and `|r| < ρ`, then the negative
Fourier coefficients on `[0, 2π]` of `θ ↦ g (c + r e^{iθ})` vanish. -/
theorem DifferentiableOn.fourierCoeffOn_circleMap_eq_zero_of_neg {g : ℂ → E} {c : ℂ} {ρ r : ℝ}
    (hg : DifferentiableOn ℂ g (ball c ρ)) (hr : |r| < ρ) {n : ℤ} (hn : n < 0) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ g (circleMap c r θ)) n = 0 := by
  have h := (TauCeti.fourierCoeff_comp_toCircle (fun w ↦ g (c + r * w)) n).symm.trans
    (((hg.differentiableOn_closedBall_add_mul hr).diffContOnCl_ball Subset.rfl)
      |>.fourierCoeff_comp_toCircle_eq_zero hn)
  simpa only [circleMap, zero_add, ofReal_one, one_mul] using h

namespace TauCeti

/-- **The `L¹` Cauchy estimate.** If `∑ zⁿ • aₙ` converges to `f z` on the disc `‖z‖ < R`, then for
every `r` with `|r| < R` the norm `‖aₙ‖ |r|ⁿ` is at most the mean of `‖f‖` over the circle of radius
`|r|` about `0`. The values lie in any complex seminormed space, complete or not. -/
theorem norm_mul_abs_pow_le_integral_norm_circleMap {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {a : ℕ → E} {R r : ℝ} (hr : |r| < R)
    (ha : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n ↦ z ^ n • a n) (f z)) (n : ℕ) :
    ‖a n‖ * |r| ^ n ≤ (2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖f (circleMap 0 r θ)‖ := by
  -- Pass to the completion of `E`, where the series represents the holomorphic function `ι ∘ f`.
  let ι := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)
  have hι (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : HasSum (fun n ↦ z ^ n • ι (a n)) (ι (f z)) := by
    simpa only [Function.comp_def, map_smul] using (ha z hz).map ι ι.continuous
  have hR : 0 < R := (abs_nonneg r).trans_lt hr
  have hF : HasFPowerSeriesOnBall (ι ∘ f) (mkPiRingSeries ℂ (ι ∘ a)) 0 (ENNReal.ofReal R) :=
    hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum (ENNReal.ofReal_pos.2 hR) fun z hz ↦ by
      simpa only [zero_add, Function.comp_apply] using hι z (by rwa [← eball_ofReal])
  have hdiff : DifferentiableOn ℂ (ι ∘ f) (ball 0 R) := by
    simpa only [eball_ofReal] using hF.differentiableOn
  have hmaps : MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (closedBall 0 1) (ball 0 R) := fun w hw ↦ by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg r) hw).trans_lt hr
  -- The coefficients of the dilate `w ↦ ι (f (r w))` are Fourier coefficients on the unit circle.
  have hH : DifferentiableOn ℂ (fun w ↦ ι (f (r * w))) (closedBall 0 1) :=
    hdiff.comp (by fun_prop) hmaps
  have hcoeff := DiffContOnCl.fourierCoeffOn_circleMap_eq_of_hasSum (a := fun n ↦
    (r : ℂ) ^ n • ι (a n)) (hH.diffContOnCl_ball Subset.rfl) (fun w hw ↦ by
      simpa only [mul_pow, mul_comm ((r : ℂ) ^ _), mul_smul] using
        hι _ (hmaps (ball_subset_closedBall hw))) n
  have hcircle (θ : ℝ) : (r : ℂ) * circleMap 0 1 θ = circleMap 0 r θ := by
    simp only [circleMap_zero, ofReal_one, one_mul]
  have h := norm_fourierCoeffOn_le_integral_norm Real.two_pi_pos
    (fun θ ↦ ι (f (r * circleMap 0 1 θ))) n
  rw [hcoeff, norm_smul, norm_pow, norm_real, Real.norm_eq_abs, sub_zero] at h
  simpa only [ι.norm_map, hcircle, mul_comm (‖a n‖)] using h

/-- The Fourier coefficients of the boundary defect `θ ↦ e^{ikθ} conj (T(e^{iθ})) - T(e^{iθ})` of a
function `T` continuous on the unit circle are `conj (a (k - n)) - a n`, where `a` are the Fourier
coefficients of `θ ↦ T(e^{iθ})` on `[0, 2π]`. -/
theorem fourierCoeffOn_circleMap_zpow_mul_conj_sub {T : ℂ → ℂ}
    (hT : ContinuousOn T (sphere (0 : ℂ) 1)) (k n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ circleMap 0 1 θ ^ k * conj (T (circleMap 0 1 θ)) - T (circleMap 0 1 θ)) n =
      conj (AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ T (circleMap 0 1 θ)) (k - n)) -
        AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ T (circleMap 0 1 θ)) n := by
  have hTc : Continuous fun x : AddCircle (2 * π) ↦ T (AddCircle.toCircle x) :=
    continuous_comp_toCircle
      (hT.comp_continuous (continuous_circleMap 0 1) (circleMap_mem_sphere 0 zero_le_one))
  have hTc' : Continuous fun x : AddCircle (2 * π) ↦
      AddCircle.fourier k x * conj (T (AddCircle.toCircle x)) :=
    (map_continuous (AddCircle.fourier k)).mul (continuous_conj.comp hTc)
  have hi {g : AddCircle (2 * π) → ℂ} (hg : Continuous g) :
      MeasureTheory.Integrable g AddCircle.haarAddCircle :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfun : (fun x : AddCircle (2 * π) ↦ (AddCircle.toCircle x : ℂ) ^ k *
      conj (T (AddCircle.toCircle x)) - T (AddCircle.toCircle x)) =
      fun x ↦ AddCircle.fourier k x * conj (T (AddCircle.toCircle x)) - T (AddCircle.toCircle x) :=
    funext fun x ↦ by rw [fourier_apply_eq_coe_toCircle_zpow]
  rw [← fourierCoeff_comp_toCircle (fun w ↦ w ^ k * conj (T w) - T w), hfun,
    fourierCoeff_sub (hi hTc') (hi hTc), fourierCoeff_fourier_mul_conj, fourierCoeff_comp_toCircle,
    fourierCoeff_comp_toCircle]

end TauCeti
