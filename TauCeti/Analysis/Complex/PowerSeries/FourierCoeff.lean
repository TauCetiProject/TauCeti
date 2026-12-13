/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Analytic.Uniqueness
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
  (`DiffContOnCl.fourierCoeffOn_circleMap_eq_of_hasSum`): both are its Taylor coefficients.
-/

public section

open Complex Metric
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
  let p : FormalMultilinearSeries ℂ ℂ E := fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)
  have hp (n : ℕ) (y : ℂ) : p n (fun _ ↦ y) = y ^ n • a n := by
    simp only [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hhalf : ((2⁻¹ : ℝ≥0) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
    norm_num
  -- The series converges at `z = 1 / 2`, so its radius of convergence is at least `1 / 2`.
  have hr : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    have hn (n : ℕ) : ‖p n‖ * ((2⁻¹ : ℝ≥0) : ℝ) ^ n = ‖((2⁻¹ : ℝ≥0) : ℂ) ^ n • a n‖ := by
      rw [ContinuousMultilinearMap.norm_mkPiRing, norm_smul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, NNReal.abs_eq, mul_comm]
    have := (ha _ hhalf).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at this
    exact p.le_radius_of_tendsto (l := 0) (this.congr fun n ↦ (hn n).symm)
  have h₂ : HasFPowerSeriesOnBall H p 0 ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    { r_le := hr
      r_pos := by simp
      hasSum := fun {y} hy ↦ by
        have hy' : y ∈ ball (0 : ℂ) 1 := by
          rw [Metric.eball_coe] at hy
          exact ball_subset_ball (by norm_num) hy
        simpa [hp] using ha y hy' }
  have hH' : DiffContOnCl ℂ H (ball 0 ((1 : ℝ≥0) : ℝ)) := by simpa using hH
  have h₁ := hH'.hasFPowerSeriesOnBall one_pos
  have hc := congrArg (fun q ↦ q.coeff n)
    (h₁.hasFPowerSeriesAt.eq_formalMultilinearSeries h₂.hasFPowerSeriesAt)
  have hpc : p.coeff n = a n := by
    simp only [p, FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply,
      Pi.one_apply, Finset.prod_const_one, one_smul]
  simp only [NNReal.coe_one, TauCeti.coeff_cauchyPowerSeries_zero_one, hpc] at hc
  exact hc

namespace TauCeti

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
