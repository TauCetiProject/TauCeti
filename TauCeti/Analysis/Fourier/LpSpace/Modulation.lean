/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Modulation in L²

Multiplying a square-integrable function by the character `x ↦ exp(2πi ⟪v, x⟫)` translates its
`L²` Fourier transform by `v`. This is the dual of
`MeasureTheory.Lp.coeFn_fourier_translateLp`, which turns translation into modulation, and it
follows from it because the inverse Fourier transform on `L²` is the reflected Fourier transform
(`MeasureTheory.Lp.coeFn_fourierInv`).

The modulations `ζ ↦ 𝐞 ⟪ζ, y⟫ • g ζ` of a function `g` by the plane waves of frequency `y` form a
family of elements of `L²` that is as smooth in `y` as `g` has square-integrable moments: if
`ζ ↦ ‖ζ‖ ^ k • g ζ` is square integrable for every `k ≤ j`, the family is `C^j`, its derivative in
the direction `h` being the modulation of `ζ ↦ 2πi ⟪ζ, h⟫ g ζ`. On the Fourier side these are the
translates of the inverse Fourier transform of `g`; for `g = ⟨ζ⟩ ^ (-s)` they represent the point
masses `δ_{-y}` in the Sobolev space `H^{-s}`, whose smoothness in `y` this expresses.

## Main declarations

* `MeasureTheory.Lp.fourier_eq_translateLp_of_ae_eq_fourierChar_smul`: if `g` is almost
  everywhere `x ↦ exp(2πi ⟪v, x⟫) • f x`, then `𝓕 g = 𝓕 f (· - v)` in `L²`.
* `MeasureTheory.Lp.continuous_of_ae_eq_fourierChar_inner_smul`,
  `MeasureTheory.Lp.hasFDerivAt_of_ae_eq_fourierChar_inner_smul`: the modulations of `g` are
  continuous in the frequency, and differentiable when `‖ζ‖ • g ζ` is square integrable.
* `MeasureTheory.Lp.fderivModulation`,
  `MeasureTheory.Lp.hasFDerivAt_fderivModulation_of_ae_eq_fourierChar_inner_smul`: the derivative
  of the modulations, sending a direction `h` to the modulation of `ζ ↦ 2πi ⟪ζ, h⟫ g ζ`.
* `MeasureTheory.Lp.contDiff_of_ae_eq_fourierChar_inner_smul`: the modulations of `g` are `C^j` in
  the frequency when the first `j` moments of `g` are square integrable.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter I.
-/

public section

open Filter Real
open scoped FourierTransform Topology ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.Lp

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Modulation is translation on the Fourier side.** For `f ∈ L²`, if `g` is almost everywhere
the modulation `x ↦ exp(2πi ⟪v, x⟫) • f x`, then the `L²` Fourier transform of `g` is the
translate `ξ ↦ 𝓕 f (ξ - v)`. -/
theorem fourier_eq_translateLp_of_ae_eq_fourierChar_smul {f g : Lp F 2 (volume : Measure E)}
    {v : E} (hg : g =ᵐ[volume] fun x ↦ (𝐞 (inner ℝ v x) : ℂ) • f x) :
    (𝓕 g : Lp F 2 (volume : Measure E)) = volume.translateLp 2 (-v) (𝓕 f) := by
  set w := volume.translateLp 2 (-v) (𝓕 f : Lp F 2 (volume : Measure E))
  suffices g = 𝓕⁻ w by rw [this, FourierTransform.fourier_fourierInv_eq]
  -- `𝓕⁻ w x = 𝓕 w (-x) = exp(2πi ⟪v, x⟫) • 𝓕 (𝓕 f) (-x) = exp(2πi ⟪v, x⟫) • 𝓕⁻ (𝓕 f) x`.
  have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [hg, coeFn_fourierInv w, hneg.ae (coeFn_fourier_translateLp (-v) (𝓕 f)),
    coeFn_fourierInv (𝓕 f : Lp F 2 (volume : Measure E))] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, inner_neg_neg, ← h₄, FourierTransform.fourierInv_fourier_eq]

end Translation

section Smooth

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] {μ : Measure E}

/-- The modulations `ζ ↦ 𝐞 ⟪ζ, y⟫ • g ζ` of a square-integrable function `g` depend continuously
on the frequency `y` in `L²`. -/
theorem continuous_of_ae_eq_fourierChar_inner_smul {g : E → F} (hg : MemLp g 2 μ)
    {u : E → Lp F 2 μ} (hu : ∀ y, u y =ᵐ[μ] fun ζ ↦ (𝐞 ⟪ζ, y⟫ : ℂ) • g ζ) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := 𝓝 y) (C := 2) (by simp)
    (f := fun y' ζ ↦ (𝐞 ⟪ζ, y'⟫ : ℂ) • g ζ) (g := fun ζ ↦ (𝐞 ⟪ζ, y⟫ : ℂ) • g ζ)
    (.of_forall fun y' ↦ ((memLp_top_fourierChar_inner y').smul (r := 2) hg).aestronglyMeasurable)
    hg
    (.of_forall fun y' ↦ .of_forall fun ζ ↦ ?_) (.of_forall fun ζ ↦ ?_)).congr fun y' ↦
      eLpNorm_congr_ae ?_
  · calc ‖(𝐞 ⟪ζ, y'⟫ : ℂ) • g ζ - (𝐞 ⟪ζ, y⟫ : ℂ) • g ζ‖ₑ
        ≤ ‖(𝐞 ⟪ζ, y'⟫ : ℂ) • g ζ‖ₑ + ‖(𝐞 ⟪ζ, y⟫ : ℂ) • g ζ‖ₑ := eNorm_sub_le
      _ = (2 : ℝ≥0) * ‖g ζ‖ₑ := by simp [eNorm_smul, two_mul]
  · exact ((continuous_fourierChar_inner.comp (continuous_const.prodMk continuous_id)).smul
      continuous_const).tendsto y
  · filter_upwards [hu y', hu y] with ζ h1 h2
    simp [h1, h2]

/-- **The derivative of the modulations.** If `g` and `ζ ↦ ‖ζ‖ • g ζ` are square integrable, the
modulations `ζ ↦ 𝐞 ⟪ζ, y⟫ • g ζ` are differentiable in `L²`, with derivative in the direction `h`
the modulation of `ζ ↦ 2πi ⟪ζ, h⟫ g ζ`. -/
theorem hasFDerivAt_of_ae_eq_fourierChar_inner_smul {g : E → F} (hg : MemLp g 2 μ)
    (hg₁ : MemLp (fun ζ ↦ ‖ζ‖ • g ζ) 2 μ)
    {u : E → Lp F 2 μ} (hu : ∀ y, u y =ᵐ[μ] fun ζ ↦ (𝐞 ⟪ζ, y⟫ : ℂ) • g ζ)
    {y : E} {L : E →L[ℝ] Lp F 2 μ}
    (hL : ∀ h, L h =ᵐ[μ] fun ζ ↦ (𝐞 ⟪ζ, y⟫ : ℂ) • ((⟪ζ, h⟫ * (2 * π * Complex.I) : ℂ) • g ζ)) :
    HasFDerivAt u L y := by
  rw [hasFDerivAt_iff_tendsto]
  -- The first-order Taylor remainder of the plane wave at `y`.
  obtain ⟨r, hr⟩ : ∃ r : E → E → ℂ, ∀ y' ζ, r y' ζ =
      (𝐞 ⟪ζ, y'⟫ : ℂ) - 𝐞 ⟪ζ, y⟫ - ⟪ζ, y' - y⟫ * (2 * π * Complex.I * 𝐞 ⟪ζ, y⟫) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hc (z : E) : Continuous fun ζ : E ↦ (𝐞 ⟪ζ, z⟫ : ℂ) :=
    continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)
  have hrc (y' : E) : Continuous (r y') := by
    simp_rw [funext (hr y')]
    exact ((hc y').sub (hc y)).sub ((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).mul (continuous_const.mul (hc y)))
  have hlim := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := 𝓝 y) (m := μ) (q := 2)
    (C := ⟨4 * π, by positivity⟩) (by simp)
    (f := fun y' ζ ↦ (‖y' - y‖⁻¹ : ℝ) • (r y' ζ • g ζ)) (g := 0)
    (.of_forall fun y' ↦ (((hrc y').aestronglyMeasurable.smul hg.aestronglyMeasurable).const_smul
      _)) hg₁ (.of_forall fun y' ↦ .of_forall fun ζ ↦ ?_) (.of_forall fun ζ ↦ ?_)
  · -- The quotient in the definition of the derivative is the `L²` norm of `f y'`.
    refine (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).congr fun y' ↦ ?_)
    have hae : ⇑(u y' - u y - L (y' - y)) =ᵐ[μ] fun ζ ↦ r y' ζ • g ζ := by
      filter_upwards [Lp.coeFn_sub (u y' - u y) (L (y' - y)), Lp.coeFn_sub (u y') (u y), hu y',
        hu y, hL (y' - y)] with ζ h₁ h₂ h₃ h₄ h₅
      rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₄, h₅, hr]
      simp only [sub_smul, smul_smul]
      congr 2
      ring
    simp only [Function.comp_apply, sub_zero]
    rw [← Pi.smul_def, eLpNorm_const_smul, ENNReal.toReal_mul, Lp.norm_def, eLpNorm_congr_ae hae]
    simp
  · -- Domination by `4π ‖ζ‖ ‖g ζ‖`.
    have h := norm_fourierChar_inner_sub_sub_le ζ y (y' - y)
    rw [add_sub_cancel, ← hr] at h
    have hle : ‖(‖y' - y‖⁻¹ : ℝ) • (r y' ζ • g ζ)‖ ≤ 4 * π * ‖‖ζ‖ • g ζ‖ := by
      rw [norm_smul, norm_smul, norm_smul, norm_inv, norm_norm, norm_norm, ← mul_assoc,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    rw [Pi.zero_apply, sub_zero, ← ofReal_norm, ← ofReal_norm]
    calc ENNReal.ofReal ‖(‖y' - y‖⁻¹ : ℝ) • (r y' ζ • g ζ)‖
        ≤ ENNReal.ofReal (4 * π) * ENNReal.ofReal ‖‖ζ‖ • g ζ‖ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hle
      _ = _ := congrArg (· * _) (ENNReal.ofReal_eq_coe_nnreal _)
  · -- Pointwise convergence, from the differentiability of the plane wave.
    have hd := (((innerSL ℝ ζ).hasFDerivAt (x := y)).fourierChar)
    rw [hasFDerivAt_iff_tendsto] at hd
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    convert hd.mul_const ‖g ζ‖ using 2 with y'
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), ← mul_assoc]
      simp [hr, Complex.real_smul]
    · simp

/-- The derivative at `y` of the modulations of `g`: the continuous linear map sending a direction
`h` to the modulation `ζ ↦ 𝐞 ⟪ζ, y⟫ • (2πi ⟪ζ, h⟫ g ζ)` in `L²`, as in
`hasFDerivAt_of_ae_eq_fourierChar_inner_smul`. Its values are described almost everywhere by
`MeasureTheory.Lp.coeFn_fderivModulation`. -/
noncomputable def fderivModulation [FiniteDimensional ℝ E] {g : E → F}
    (hg : ∀ h, MemLp (fun ζ ↦ (⟪ζ, h⟫ * (2 * π * Complex.I) : ℂ) • g ζ) 2 μ) (y : E) :
    E →L[ℝ] Lp F 2 μ :=
  LinearMap.toContinuousLinearMap
    { toFun h := MemLp.toLp (fun ζ ↦ (𝐞 ⟪ζ, y⟫ : ℂ) • ((⟪ζ, h⟫ * (2 * π * Complex.I) : ℂ) • g ζ))
        ((memLp_top_fourierChar_inner y).smul (hg h))
      map_add' h₁ h₂ := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_forall fun ζ ↦ ?_)
        simp only [Pi.add_apply, inner_add_right, Complex.ofReal_add, add_mul, add_smul,
          smul_add]
      map_smul' c h := by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun ζ ↦ ?_)
        simp only [Pi.smul_apply, inner_smul_right, Complex.ofReal_mul, RingHom.id_apply]
        rw [← Complex.coe_smul]
        simp only [smul_smul]
        congr 1
        ring }

/-- The derivative `fderivModulation hg y` sends a direction `h` to the class of the modulation
`ζ ↦ 𝐞 ⟪ζ, y⟫ • (2πi ⟪ζ, h⟫ g ζ)`. -/
theorem coeFn_fderivModulation [FiniteDimensional ℝ E] {g : E → F}
    (hg : ∀ h, MemLp (fun ζ ↦ (⟪ζ, h⟫ * (2 * π * Complex.I) : ℂ) • g ζ) 2 μ) (y h : E) :
    fderivModulation hg y h =ᵐ[μ] fun ζ ↦
      (𝐞 ⟪ζ, y⟫ : ℂ) • ((⟪ζ, h⟫ * (2 * π * Complex.I) : ℂ) • g ζ) :=
  ((memLp_top_fourierChar_inner y).smul (hg h)).coeFn_toLp

/-- **The derivative of the modulations**, in terms of `fderivModulation`. If `g` and
`ζ ↦ ‖ζ‖ • g ζ` are square integrable, the modulations `ζ ↦ 𝐞 ⟪ζ, y⟫ • g ζ` have derivative
`fderivModulation hgh y` at `y` in `L²`. -/
theorem hasFDerivAt_fderivModulation_of_ae_eq_fourierChar_inner_smul [FiniteDimensional ℝ E]
    {g : E → F} (hg : MemLp g 2 μ) (hg₁ : MemLp (fun ζ ↦ ‖ζ‖ • g ζ) 2 μ)
    (hgh : ∀ h, MemLp (fun ζ ↦ (⟪ζ, h⟫ * (2 * π * Complex.I) : ℂ) • g ζ) 2 μ)
    {u : E → Lp F 2 μ} (hu : ∀ y, u y =ᵐ[μ] fun ζ ↦ (𝐞 ⟪ζ, y⟫ : ℂ) • g ζ) (y : E) :
    HasFDerivAt u (fderivModulation hgh y) y :=
  hasFDerivAt_of_ae_eq_fourierChar_inner_smul hg hg₁ hu (coeFn_fderivModulation hgh y)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Multiplying by `2πi ⟪ζ, h⟫` costs one power of `‖ζ‖`, with constant `2π ‖h‖`. -/
private theorem norm_pow_smul_inner_mul_smul_le (ζ h : E) (v : F) (k : ℕ) :
    ‖‖ζ‖ ^ k • ((⟪ζ, h⟫ * (2 * π * Complex.I) : ℂ) • v)‖ ≤
      2 * π * ‖h‖ * ‖‖ζ‖ ^ (k + 1) • v‖ := by
  simp only [norm_smul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    Complex.norm_ofNat, Complex.norm_I, abs_of_pos pi_pos, mul_one]
  calc ‖ζ‖ ^ k * (|⟪ζ, h⟫| * (2 * π) * ‖v‖) ≤ ‖ζ‖ ^ k * (‖ζ‖ * ‖h‖ * (2 * π) * ‖v‖) := by
        gcongr
        exact abs_real_inner_le_norm ζ h
    _ = 2 * π * ‖h‖ * (‖ζ‖ ^ (k + 1) * ‖v‖) := by ring

/-- **Plane-wave modulations are smooth in `L²`.** Let `g` be a function whose moments
`ζ ↦ ‖ζ‖ ^ k • g ζ`, `k ≤ j`, are square integrable. Then a family `u` of elements of `L²` that is
almost everywhere the modulation `ζ ↦ 𝐞 ⟪ζ, y⟫ • g ζ` of `g` by the plane wave of frequency `y`
is `C^j` in `y`. Its derivative is `MeasureTheory.Lp.fderivModulation`, by
`MeasureTheory.Lp.hasFDerivAt_fderivModulation_of_ae_eq_fourierChar_inner_smul`. -/
theorem contDiff_of_ae_eq_fourierChar_inner_smul [FiniteDimensional ℝ E] {j : ℕ} {g : E → F}
    (hg : ∀ k ≤ j, MemLp (fun ζ ↦ ‖ζ‖ ^ k • g ζ) 2 μ) {u : E → Lp F 2 μ}
    (hu : ∀ y, u y =ᵐ[μ] fun ζ ↦ (𝐞 ⟪ζ, y⟫ : ℂ) • g ζ) : ContDiff ℝ j u := by
  have hg0 : MemLp g 2 μ := by simpa using hg 0 (Nat.zero_le _)
  induction j generalizing g u with
  | zero => exact contDiff_zero.2 (continuous_of_ae_eq_fourierChar_inner_smul hg0 hu)
  | succ j ih =>
    -- The derivative in the direction `h` modulates `ζ ↦ 2πi ⟪ζ, h⟫ g ζ`, which has one moment
    -- fewer.
    have hgh (h : E) : ∀ k ≤ j,
        MemLp (fun ζ ↦ ‖ζ‖ ^ k • ((⟪ζ, h⟫ * (2 * π * Complex.I) : ℂ) • g ζ)) 2 μ := by
      intro k hk
      refine (hg (k + 1) (by omega)).of_le_mul (c := 2 * π * ‖h‖) ?_ (.of_forall fun ζ ↦ ?_)
      · exact (continuous_norm.pow k).aestronglyMeasurable.smul
          (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const).aestronglyMeasurable.smul hg0.aestronglyMeasurable)
      · exact norm_pow_smul_inner_mul_smul_le ζ h (g ζ) k
    have hgh0 (h : E) : MemLp (fun ζ ↦ (⟪ζ, h⟫ * (2 * π * Complex.I) : ℂ) • g ζ) 2 μ := by
      simpa using hgh h 0 (Nat.zero_le _)
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fderivModulation hgh0, contDiff_clm_apply_iff.2
      fun h ↦ ih (hgh h) (fun y ↦ coeFn_fderivModulation hgh0 y h) (hgh0 h),
      hasFDerivAt_fderivModulation_of_ae_eq_fourierChar_inner_smul hg0
        (by simpa using hg 1 (by omega)) hgh0 hu⟩

end Smooth

end MeasureTheory.Lp
