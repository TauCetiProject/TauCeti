/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Classical.Basic
public import TauCeti.Analysis.PDE.Wave.WeakSolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Distribution.SchwartzSpace.ContinuousFamily
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ParametricInversion
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Pointwise solutions of the forced wave equation with Schwartz forcing

On a finite-dimensional real inner product space `E`, let `G : ℝ → 𝓢(E, F)` be a forcing term
continuous into the Schwartz space. Duhamel's formula gives the solution of
`∂ₜ²u - Δu = G`, `u(0) = 0`, `∂ₜu(0) = 0`:

`u(t) = ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds`,  `D = √(-Δ)`.

This file takes, at every time, the inverse Fourier integral of
`∫₀ᵗ sin(2π (t - s) ‖ξ‖) / (2π ‖ξ‖) 𝓕 G(s) ξ ds` (`TauCeti.waveForcedSolution`), the forced
counterpart of the free solution `TauCeti.waveSolution`. It shows that this function is `C²`
jointly in time and space and smooth in space, satisfies the equation and the Cauchy data at every
point, so that it is a classical solution, and agrees with the `L²` Duhamel solution.

* **Duhamel's formula** (`TauCeti.waveForcedSolution_eq_integral`).
  `u(t, x) = ∫₀ᵗ v_s(t - s, x) ds`, where `v_s` is the free solution `TauCeti.waveSolution` with
  data `(0, G(s))`.
* **Smoothness in space** (`TauCeti.contDiff_waveForcedSolution`). `u(t)` is `C^∞` on `E`.
* **Joint regularity** (`TauCeti.contDiff_uncurry_waveForcedSolution`). `(t, x) ↦ u(t, x)` is `C²`
  on `ℝ × E`. Since `∂ₜ²u = Δu + G` and `G` is only continuous in time, this is the natural order
  of joint regularity. With the free solution, which is `C^∞` (`TauCeti.contDiff_waveSolution`),
  the solution `TauCeti.waveSolution f g + u` of the Cauchy problem with Schwartz data is a
  classical `C²` solution.
* **The time derivatives** (`TauCeti.hasDerivAt_waveForcedSolution`,
  `TauCeti.deriv_waveForcedSolution`, `TauCeti.hasDerivAt_integral_waveSolution_sub`).
  `∂ₜu(t, x) = ∫₀ᵗ w_s(t - s, x) ds`, where `w_s` is the free solution with data `(G(s), 0)`, and
  this velocity has time derivative `Δu(t, x) + G(t, x)`.
* **The equation** (`TauCeti.deriv_deriv_waveForcedSolution`). `∂ₜ²u(t, x) = Δu(t, x) + G(t, x)`
  at every point. Moreover `Δu(t)` is the forced solution with forcing `ΔG`
  (`TauCeti.laplacian_waveForcedSolution`).
* **The Cauchy data** (`TauCeti.waveForcedSolution_time_zero`,
  `TauCeti.deriv_waveForcedSolution_time_zero`). `u(0, x) = 0` and `∂ₜu(0, x) = 0`.
* **Agreement with the `L²` solution**
  (`TauCeti.waveForcedSolution_ae_eq_integral_waveSinPropagator`,
  `TauCeti.waveSolution_add_waveForcedSolution_ae_eq_waveDuhamelSolution`). At every time,
  `u(t)` represents `∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds` in `L²(E, F)`, so the pointwise solution
  `TauCeti.waveSolution f g + u` with Schwartz data `f, g` represents Duhamel's `L²` solution
  `TauCeti.waveDuhamelSolution`.

## The arguments

Since `G` is continuous into the Schwartz space, so is `s ↦ 𝓕 G(s)`, and each weighted norm
`(1 + ‖ξ‖)ᵏ ‖𝓕 G(s) ξ‖` is bounded uniformly for `s` in a compact interval
(`IsCompact.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le_of_continuousOn`). On the Fourier
side the forced term `Φ(t, ξ) = ∫₀ᵗ sin((t - s)ω) / ω 𝓕 G(s) ξ ds`, `ω = 2π ‖ξ‖`, is therefore
rapidly decreasing in `ξ`, locally uniformly in `t`. For each `ξ` it solves the ordinary
differential equation `∂ₜ²Φ = -ω² Φ + 𝓕 G(t) ξ` by the Leibniz rule for parametric primitives, so
time derivatives and the Laplacian pass under the inverse Fourier integral by dominated
convergence, as for the free solution. Duhamel's formula is Fubini's theorem, and the agreement
with the `L²` solution identifies the samplewise interval integral with the `L²`-valued Bochner
integral (`MeasureTheory.Integrable.coeFn_integral_Lp`).

For the joint regularity, the derivative of `(t, x) ↦ 𝓕⁻ (Φ t) x` in the direction `(a, v)` is the
inverse Fourier integral of `a ∂ₜΦ + 2πi ⟪ξ, v⟫ Φ` when `∂ₜΦ` and `‖ξ‖ Φ` are locally dominated
(`Real.fderiv_fourierInv_uncurry_apply_of_dominated`), and such integrals are jointly continuous
(`Real.continuous_fourierInv_uncurry_of_dominated`). The forced term `Φ`, its time derivative
`∫₀ᵗ cos((t - s)ω) 𝓕 G(s) ξ ds` and the second time derivative `𝓕 G(t) ξ - ω² Φ(t, ξ)` all have
moments of every order dominated by `(1 + ‖ξ‖)^(-N)` locally uniformly in time, and so do the
symbols of the directional derivatives of first and second order, which proves `C²`.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer, 1983, §4.2 (mild solutions of inhomogeneous Cauchy
  problems are classical for sufficiently regular forcing).
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, §2.3 (Duhamel's formula for the wave equation).
-/

public section

noncomputable section

open scoped FourierTransform Laplacian SchwartzMap ContDiff
open MeasureTheory Filter Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### The solution -/

/-- Duhamel's forced term for the wave equation `∂ₜ²u - Δu = G` on `ℝ × E` with forcing
`G : ℝ → 𝓢(E, F)` and zero Cauchy data: the inverse Fourier integral, at every time `t`, of
`∫₀ᵗ sin(2π (t - s) ‖ξ‖) / (2π ‖ξ‖) 𝓕 G(s) ξ ds`. -/
def waveForcedSolution (G : ℝ → 𝓢(E, F)) (t : ℝ) (x : E) : F :=
  𝓕⁻ (fun ξ ↦ ∫ s in 0..t, waveSinSymbol (t - s) ξ • 𝓕 (G s) ξ) x

theorem waveForcedSolution_def (G : ℝ → 𝓢(E, F)) (t : ℝ) :
    waveForcedSolution G t =
      𝓕⁻ (fun ξ ↦ ∫ s in 0..t, waveSinSymbol (t - s) ξ • 𝓕 (G s) ξ) :=
  (rfl)

/-- The solution vanishes at time `0`. -/
@[simp]
theorem waveForcedSolution_time_zero (G : ℝ → 𝓢(E, F)) : waveForcedSolution G 0 = 0 := by
  ext x
  simp [waveForcedSolution_def, Real.fourierInv_eq]

/-! ### The forced term on the Fourier side -/

/-- The forced term `∫₀ᵗ σ(t - s, ξ) 𝓕 G(s) ξ ds` on the Fourier side, for a time-dependent
symbol `σ`; the solution has `σ = sin(tω) / ω` and its velocity `σ = cos(tω)`. -/
private def forcedSymbol (σ : ℝ → E → ℂ) (G : ℝ → 𝓢(E, F)) (t : ℝ) (ξ : E) : F :=
  ∫ s in 0..t, σ (t - s) ξ • 𝓕 (G s) ξ

private theorem waveForcedSolution_eq_fourierInv_forcedSymbol (G : ℝ → 𝓢(E, F)) (t : ℝ) :
    waveForcedSolution G t = 𝓕⁻ (forcedSymbol waveSinSymbol G t) :=
  (rfl)

/-- The Fourier transforms of a continuous Schwartz family are jointly continuous in time and
frequency. -/
private theorem continuous_fourier_apply {G : ℝ → 𝓢(E, F)} (hG : Continuous G) :
    Continuous fun p : ℝ × E ↦ 𝓕 (G p.1) p.2 := by
  have h : Continuous fun s ↦ 𝓕 (G s) := (SchwartzMap.fourierTransformCLM ℂ).continuous.comp hG
  exact continuous_eval.comp (h.prodMap continuous_id)

/-- The moments `‖ξ‖ⁿ ‖𝓕 G(s) ξ‖` are bounded by a multiple of `(1 + ‖ξ‖)^(-N)`, where `N` is
Mathlib's integrable decay exponent of the volume on `E`, uniformly for `s` in a compact
interval. -/
private theorem exists_pow_mul_norm_fourier_le {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (T : ℝ)
    (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ s ∈ Set.Icc (-T) T, ∀ ξ,
      ‖ξ‖ ^ n * ‖𝓕 (G s) ξ‖ ≤
        C * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by
  set N := (volume : Measure E).integrablePower
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le_of_continuousOn
    ((SchwartzMap.fourierTransformCLM ℂ).continuous.comp hG).continuousOn (n + N) 0
  simp only [norm_iteratedFDeriv_zero] at hC
  refine ⟨max C 0, le_max_right _ _, fun s hs ξ ↦ ?_⟩
  have hpos : 0 < (1 + ‖ξ‖) ^ N := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖ξ‖ ^ n * ‖𝓕 (G s) ξ‖ * (1 + ‖ξ‖) ^ N
      ≤ (1 + ‖ξ‖) ^ n * ‖𝓕 (G s) ξ‖ * (1 + ‖ξ‖) ^ N := by
        gcongr
        linarith [norm_nonneg ξ]
    _ = (1 + ‖ξ‖) ^ (n + N) * ‖𝓕 (G s) ξ‖ := by ring
    _ ≤ max C 0 := (hC s hs ξ).trans (le_max_left _ _)

/-- For `s` between `0` and `t`, both `|s|` and `|t - s|` are at most `|t|`. -/
private theorem abs_le_abs_and_abs_sub_le_abs_of_mem_uIoc {s t : ℝ} (hs : s ∈ Set.uIoc 0 t) :
    |s| ≤ |t| ∧ |t - s| ≤ |t| := by
  have hs := Set.uIoc_subset_uIcc hs
  exact ⟨by simpa using Set.abs_sub_left_of_mem_uIcc hs,
    by simpa using Set.abs_sub_right_of_mem_uIcc hs⟩

/-- The ball of radius `1` around `t` lies in `[-(|t| + 1), |t| + 1]`. -/
private theorem mem_Icc_of_mem_ball_one {r t : ℝ} (hr : r ∈ Metric.ball t 1) :
    r ∈ Set.Icc (-(|t| + 1)) (|t| + 1) := by
  rw [Metric.mem_ball, Real.dist_eq] at hr
  exact Set.mem_Icc.2 (abs_le.1 (by linarith [abs_sub_abs_le_abs_sub r t]))

/-- A bound on the moments of the forcing transfers to the forced term, with a factor `|t|` for
the length of the time interval. -/
private theorem pow_mul_norm_forcedSymbol_le {σ : ℝ → E → ℂ} {G : ℝ → 𝓢(E, F)} {T B M : ℝ}
    {n : ℕ} {ξ : E} (hB : 0 ≤ B) (hM : 0 ≤ M) (hσ : ∀ τ, |τ| ≤ T → ‖σ τ ξ‖ ≤ B)
    (hG : ∀ s ∈ Set.Icc (-T) T, ‖ξ‖ ^ n * ‖𝓕 (G s) ξ‖ ≤ M) {t : ℝ} (ht : |t| ≤ T) :
    ‖ξ‖ ^ n * ‖forcedSymbol σ G t ξ‖ ≤ B * M * T := by
  have h : ‖ξ‖ ^ n * ‖forcedSymbol σ G t ξ‖ =
      ‖∫ s in 0..t, (‖ξ‖ ^ n : ℝ) • (σ (t - s) ξ • 𝓕 (G s) ξ)‖ := by
    rw [intervalIntegral.integral_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      forcedSymbol]
  rw [h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * M)
    fun s hs ↦ ?_).trans ?_
  · obtain ⟨hs₁, hs₂⟩ := abs_le_abs_and_abs_sub_le_abs_of_mem_uIoc hs
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm]
    exact mul_le_mul (hσ _ (hs₂.trans ht)) (hG s (Set.mem_Icc.2 (abs_le.1 (hs₁.trans ht))))
      (by positivity) hB
  · rw [sub_zero]
    gcongr

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_waveSinSymbol_le_one_add (τ : ℝ) (ξ : E) :
    ‖waveSinSymbol τ ξ‖ ≤ 1 + |τ| :=
  (norm_waveSinSymbol_le τ ξ).trans (by linarith)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_waveCosSymbol_le_one_add (τ : ℝ) (ξ : E) :
    ‖waveCosSymbol τ ξ‖ ≤ 1 + |τ| :=
  (norm_waveCosSymbol_le τ ξ).trans (by linarith [abs_nonneg τ])

/-- The integrand of the forced term is jointly continuous in frequency and time. -/
private theorem continuous_forcedIntegrand {σ : ℝ → E → ℂ}
    (hσ : Continuous (Function.uncurry σ)) {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) :
    Continuous fun p : E × ℝ ↦ σ (t - p.2) p.1 • 𝓕 (G p.2) p.1 :=
  (hσ.comp ((continuous_const.sub continuous_snd).prodMk continuous_fst)).smul
    ((continuous_fourier_apply hG).comp (continuous_snd.prodMk continuous_fst))

/-- The integrand of the forced term at a fixed frequency is jointly continuous in the two
times. -/
private theorem continuous_forcedIntegrand_sub {σ : ℝ → E → ℂ}
    (hσ : Continuous (Function.uncurry σ)) {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (ξ : E) :
    Continuous fun p : ℝ × ℝ ↦ σ (p.1 - p.2) ξ • 𝓕 (G p.2) ξ :=
  (hσ.comp ((continuous_fst.sub continuous_snd).prodMk continuous_const)).smul
    ((continuous_fourier_apply hG).comp (continuous_snd.prodMk continuous_const))

private theorem continuous_forcedSymbol {σ : ℝ → E → ℂ} (hσ : Continuous (Function.uncurry σ))
    {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) : Continuous (forcedSymbol σ G t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun ξ s ↦ σ (t - s) ξ • 𝓕 (G s) ξ) (continuous_forcedIntegrand hσ hG t) 0 t

/-- The forced term has integrable moments of every order. -/
private theorem integrable_pow_mul_norm_forcedSymbol {σ : ℝ → E → ℂ}
    (hσc : Continuous (Function.uncurry σ)) (hσ : ∀ τ ξ, ‖σ τ ξ‖ ≤ 1 + |τ|)
    {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) (n : ℕ) :
    Integrable fun ξ ↦ ‖ξ‖ ^ n * ‖forcedSymbol σ G t ξ‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_pow_mul_norm_fourier_le hG |t| n
  refine ((Measure.integrable_pow_neg_integrablePower volume).const_mul ((1 + |t|) * C * |t|)).mono'
    ((continuous_norm.pow n).mul (continuous_forcedSymbol hσc hG t).norm).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (pow_mul_norm_forcedSymbol_le (B := 1 + |t|) (by positivity) (by positivity)
    (fun τ hτ ↦ (hσ τ ξ).trans (by linarith)) (fun s hs ↦ hC s hs ξ) le_rfl).trans_eq ?_
  ring

private theorem integrable_forcedSymbol {σ : ℝ → E → ℂ}
    (hσc : Continuous (Function.uncurry σ)) (hσ : ∀ τ ξ, ‖σ τ ξ‖ ≤ 1 + |τ|)
    {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) : Integrable (forcedSymbol σ G t) :=
  (integrable_norm_iff (continuous_forcedSymbol hσc hG t).aestronglyMeasurable).1 <| by
    simpa using integrable_pow_mul_norm_forcedSymbol hσc hσ hG t 0

/-- `∂ₜ ∫₀ᵗ sin((t - s)ω) / ω a(s) ds = ∫₀ᵗ cos((t - s)ω) a(s) ds`. -/
private theorem hasDerivAt_forcedSymbol_waveSinSymbol [CompleteSpace F] {G : ℝ → 𝓢(E, F)}
    (hG : Continuous G) (t : ℝ) (ξ : E) :
    HasDerivAt (fun r ↦ forcedSymbol waveSinSymbol G r ξ)
      (forcedSymbol waveCosSymbol G t ξ) t := by
  have h := intervalIntegral.hasDerivAt_parametric_primitive_comp
    (f := fun r s ↦ waveSinSymbol (r - s) ξ • 𝓕 (G s) ξ)
    (f' := fun r s ↦ waveCosSymbol (r - s) ξ • 𝓕 (G s) ξ) (c := id) (x₀ := t) 0
    (continuous_forcedIntegrand_sub continuous_waveSinSymbol_uncurry hG ξ)
    (fun r s ↦ by
      simpa [Function.comp_def] using
        ((hasDerivAt_waveSinSymbol (r - s) ξ).scomp r ((hasDerivAt_id r).sub_const s)).smul_const
          (𝓕 (G s) ξ))
    (continuous_forcedIntegrand_sub continuous_waveCosSymbol_uncurry hG ξ)
    (hasDerivAt_id t)
  simpa [forcedSymbol] using h

/-- `∂ₜ ∫₀ᵗ cos((t - s)ω) a(s) ds = a(t) - ω² ∫₀ᵗ sin((t - s)ω) / ω a(s) ds`. -/
private theorem hasDerivAt_forcedSymbol_waveCosSymbol [CompleteSpace F] {G : ℝ → 𝓢(E, F)}
    (hG : Continuous G) (t : ℝ) (ξ : E) :
    HasDerivAt (fun r ↦ forcedSymbol waveCosSymbol G r ξ)
      (𝓕 (G t) ξ + (laplacianSymbol ξ : ℂ) • forcedSymbol waveSinSymbol G t ξ) t := by
  have h := intervalIntegral.hasDerivAt_parametric_primitive_comp
    (f := fun r s ↦ waveCosSymbol (r - s) ξ • 𝓕 (G s) ξ)
    (f' := fun r s ↦ (laplacianSymbol ξ : ℂ) • waveSinSymbol (r - s) ξ • 𝓕 (G s) ξ)
    (c := id) (x₀ := t) 0
    (continuous_forcedIntegrand_sub continuous_waveCosSymbol_uncurry hG ξ)
    (fun r s ↦ by
      simpa [Function.comp_def, mul_smul] using
        ((hasDerivAt_waveCosSymbol (r - s) ξ).scomp r ((hasDerivAt_id r).sub_const s)).smul_const
          (𝓕 (G s) ξ))
    (continuous_const.smul (continuous_forcedIntegrand_sub continuous_waveSinSymbol_uncurry hG ξ))
    (hasDerivAt_id t)
  simpa [forcedSymbol, intervalIntegral.integral_smul] using h

/-- **Fubini's theorem for the forced term.** The inverse Fourier integral of
`∫₀ᵗ σ(t - s, ξ) 𝓕 G(s) ξ ds` is the time integral of the inverse Fourier integrals of
`σ(t - s, ·) 𝓕 G(s)`. -/
private theorem fourierInv_forcedSymbol {σ : ℝ → E → ℂ} (hσc : Continuous (Function.uncurry σ))
    (hσ : ∀ τ ξ, ‖σ τ ξ‖ ≤ 1 + |τ|) {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) (x : E) :
    𝓕⁻ (forcedSymbol σ G t) x = ∫ s in 0..t, 𝓕⁻ (fun ξ ↦ σ (t - s) ξ • 𝓕 (G s) ξ) x := by
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 t)) := Real.isFiniteMeasure_restrict_Ioc _ _
  obtain ⟨C, -, hC⟩ := exists_pow_mul_norm_fourier_le hG |t| 0
  have hc : Continuous fun ξ : E ↦ 𝐞 (inner ℝ ξ x) :=
    continuous_fourierChar.comp (continuous_id.inner continuous_const)
  -- The integrand is jointly continuous and dominated by `(1 + |t|) C (1 + ‖ξ‖)^(-N)` for times
  -- between `0` and `t`, so it is integrable on the product.
  have hint : Integrable (Function.uncurry fun s ξ ↦ 𝐞 (inner ℝ ξ x) • σ (t - s) ξ • 𝓕 (G s) ξ)
      ((volume.restrict (Set.uIoc 0 t)).prod volume) := by
    have hcont : Continuous (Function.uncurry fun s ξ ↦
        𝐞 (inner ℝ ξ x) • σ (t - s) ξ • 𝓕 (G s) ξ) :=
      (hc.comp continuous_snd).smul
        ((continuous_forcedIntegrand hσc hG t).comp (continuous_snd.prodMk continuous_fst))
    refine (((Measure.integrable_pow_neg_integrablePower volume).const_mul ((1 + |t|) * C)).comp_snd
      _).mono' hcont.aestronglyMeasurable ?_
    rw [Measure.restrict_prod_eq_prod_univ]
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod MeasurableSet.univ)
      fun ⟨s, ξ⟩ hp ↦ ?_
    obtain ⟨hs₁, hs₂⟩ := abs_le_abs_and_abs_sub_le_abs_of_mem_uIoc (Set.mem_prod.1 hp).1
    simp only [Function.uncurry_apply_pair, Circle.norm_smul, norm_smul]
    have h₁ : ‖σ (t - s) ξ‖ ≤ 1 + |t| := (hσ _ _).trans (by linarith)
    have h₂ := hC s (Set.mem_Icc.2 (abs_le.1 hs₁)) ξ
    rw [pow_zero, one_mul] at h₂
    calc ‖σ (t - s) ξ‖ * ‖𝓕 (G s) ξ‖
        ≤ (1 + |t|) * (C * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ))) :=
          mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = (1 + |t|) * C * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by ring
  simp only [Real.fourierInv_eq, forcedSymbol]
  have hpull (ξ : E) : 𝐞 (inner ℝ ξ x) • ∫ s in 0..t, σ (t - s) ξ • 𝓕 (G s) ξ =
      ∫ s in 0..t, 𝐞 (inner ℝ ξ x) • σ (t - s) ξ • 𝓕 (G s) ξ := by
    simp only [Circle.smul_def]
    exact (intervalIntegral.integral_smul _ _).symm
  simp_rw [hpull]
  exact (intervalIntegral_integral_swap hint).symm

/-- **Duhamel's formula.** The forced solution at time `t` is the integral over `s ∈ [0, t]` of
the free solutions with data `(0, G(s))` at time `t - s`. -/
theorem waveForcedSolution_eq_integral {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) (x : E) :
    waveForcedSolution G t x = ∫ s in 0..t, waveSolution 0 (G s) (t - s) x := by
  simp only [waveSolution_zero_left]
  exact fourierInv_forcedSymbol continuous_waveSinSymbol_uncurry norm_waveSinSymbol_le_one_add hG
    t x

/-- A bound on the moments of the forcing near a time `t`, transferred to the forced term on
the ball of radius `1` around `t`. -/
private theorem exists_forall_mem_ball_pow_mul_norm_forcedSymbol_le {σ : ℝ → E → ℂ}
    (hσ : ∀ τ ξ, ‖σ τ ξ‖ ≤ 1 + |τ|) {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Metric.ball t 1, ∀ ξ,
      ‖ξ‖ ^ n * ‖forcedSymbol σ G r ξ‖ ≤
        C * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_pow_mul_norm_fourier_le hG (|t| + 1) n
  refine ⟨(2 + |t|) * C * (|t| + 1), by positivity, fun r hr ξ ↦ ?_⟩
  have hr' : |r| ≤ |t| + 1 := abs_le.2 (mem_Icc_of_mem_ball_one hr)
  refine (pow_mul_norm_forcedSymbol_le (B := 2 + |t|) (by positivity) (by positivity)
    (fun τ hτ ↦ (hσ τ ξ).trans (by linarith)) (fun s hs ↦ hC s hs ξ) hr').trans_eq ?_
  ring

/-- **The velocity.** The time derivative of the forced solution is the integral over
`s ∈ [0, t]` of the free solutions with data `(G(s), 0)` at time `t - s`. -/
theorem hasDerivAt_waveForcedSolution [CompleteSpace F] {G : ℝ → 𝓢(E, F)} (hG : Continuous G)
    (t : ℝ) (x : E) :
    HasDerivAt (fun r ↦ waveForcedSolution G r x)
      (∫ s in 0..t, waveSolution (G s) 0 (t - s) x) t := by
  obtain ⟨C, -, hC⟩ :=
    exists_forall_mem_ball_pow_mul_norm_forcedSymbol_le norm_waveCosSymbol_le_one_add hG t 0
  have h := Real.hasDerivAt_fourierInv_of_dominated_loc_of_deriv_le
    (G := forcedSymbol waveSinSymbol G) (G' := forcedSymbol waveCosSymbol G)
    (b := fun ξ ↦ C * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ)))
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun r ↦
      (continuous_forcedSymbol continuous_waveSinSymbol_uncurry hG r).aestronglyMeasurable)
    (integrable_forcedSymbol continuous_waveSinSymbol_uncurry norm_waveSinSymbol_le_one_add hG t)
    (continuous_forcedSymbol continuous_waveCosSymbol_uncurry hG t).aestronglyMeasurable
    (ae_of_all _ fun ξ r hr ↦ by simpa using hC r hr ξ)
    ((Measure.integrable_pow_neg_integrablePower volume).const_mul C)
    (ae_of_all _ fun ξ r _ ↦ hasDerivAt_forcedSymbol_waveSinSymbol hG r ξ) x
  simp only [waveSolution_zero_right]
  rw [← fourierInv_forcedSymbol continuous_waveCosSymbol_uncurry norm_waveCosSymbol_le_one_add hG]
  exact h

/-- The time derivative of the forced solution is the integral over `s ∈ [0, t]` of the free
solutions with data `(G(s), 0)` at time `t - s`. -/
@[simp]
theorem deriv_waveForcedSolution [CompleteSpace F] {G : ℝ → 𝓢(E, F)} (hG : Continuous G)
    (t : ℝ) (x : E) :
    deriv (fun r ↦ waveForcedSolution G r x) t = ∫ s in 0..t, waveSolution (G s) 0 (t - s) x :=
  (hasDerivAt_waveForcedSolution hG t x).deriv

/-- `-4π² ‖ξ‖²` times the forced term with forcing `G` is the forced term with forcing `ΔG`. -/
private theorem laplacianSymbol_smul_forcedSymbol (G : ℝ → 𝓢(E, F)) (t : ℝ) (ξ : E) :
    (laplacianSymbol ξ : ℂ) • forcedSymbol waveSinSymbol G t ξ =
      forcedSymbol waveSinSymbol (fun s ↦ Δ (G s)) t ξ := by
  simp only [forcedSymbol, ← intervalIntegral.integral_smul,
    SchwartzMap.fourier_laplacian_apply_eq_laplacianSymbol_smul]
  congr 1 with s
  rw [smul_comm]

/-- **The Laplacian of the forced solution** is the forced solution with forcing `ΔG`. -/
@[simp]
theorem laplacian_waveForcedSolution {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) :
    Δ (waveForcedSolution G t) = waveForcedSolution (fun s ↦ Δ (G s)) t := by
  rw [waveForcedSolution_eq_fourierInv_forcedSymbol, laplacian_fourierInv
    (fun n _ ↦ integrable_pow_mul_norm_forcedSymbol continuous_waveSinSymbol_uncurry
      norm_waveSinSymbol_le_one_add hG t n)
    (continuous_forcedSymbol continuous_waveSinSymbol_uncurry hG t).aestronglyMeasurable,
    waveForcedSolution_eq_fourierInv_forcedSymbol]
  congr 1 with ξ
  exact laplacianSymbol_smul_forcedSymbol G t ξ

/-- The time derivative `𝓕 G(r) ξ - 4π² ‖ξ‖² Φ(r, ξ)` of the Fourier-side velocity is
dominated by a multiple of `(1 + ‖ξ‖)^(-N)` for `r` near `t`. -/
private theorem exists_forall_mem_ball_norm_fourier_add_laplacianSymbol_smul_le
    {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) :
    ∃ C, ∀ r ∈ Metric.ball t 1, ∀ ξ,
      ‖𝓕 (G r) ξ + (laplacianSymbol ξ : ℂ) • forcedSymbol waveSinSymbol G r ξ‖ ≤
        C * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by
  obtain ⟨C₀, -, hC₀⟩ := exists_pow_mul_norm_fourier_le hG (|t| + 1) 0
  obtain ⟨C₂, -, hC₂⟩ :=
    exists_forall_mem_ball_pow_mul_norm_forcedSymbol_le norm_waveSinSymbol_le_one_add hG t 2
  refine ⟨C₀ + 4 * π ^ 2 * C₂, fun r hr ξ ↦ ?_⟩
  have h₀ := hC₀ r (mem_Icc_of_mem_ball_one hr) ξ
  rw [pow_zero, one_mul] at h₀
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, laplacianSymbol_apply, abs_neg,
    abs_of_nonneg (by positivity), mul_assoc]
  nlinarith [hC₂ r hr ξ, Real.pi_pos]

/-- **The acceleration.** The velocity `∫₀ᵗ w_s(t - s, x) ds` of the forced solution, where `w_s`
is the free solution with data `(G(s), 0)`, has time derivative `Δu(t, x) + G(t, x)`. -/
theorem hasDerivAt_integral_waveSolution_sub [CompleteSpace F] {G : ℝ → 𝓢(E, F)}
    (hG : Continuous G) (t : ℝ) (x : E) :
    HasDerivAt (fun r ↦ ∫ s in 0..r, waveSolution (G s) 0 (r - s) x)
      (Δ (waveForcedSolution G t) x + G t x) t := by
  have heq : (fun r ↦ ∫ s in 0..r, waveSolution (G s) 0 (r - s) x) =
      fun r ↦ 𝓕⁻ (forcedSymbol waveCosSymbol G r) x := by
    funext r
    simp only [waveSolution_zero_right]
    rw [← fourierInv_forcedSymbol continuous_waveCosSymbol_uncurry norm_waveCosSymbol_le_one_add hG]
  obtain ⟨C, hbd⟩ := exists_forall_mem_ball_norm_fourier_add_laplacianSymbol_smul_le hG t
  have h := Real.hasDerivAt_fourierInv_of_dominated_loc_of_deriv_le
    (G := forcedSymbol waveCosSymbol G)
    (G' := fun r ξ ↦ 𝓕 (G r) ξ + (laplacianSymbol ξ : ℂ) • forcedSymbol waveSinSymbol G r ξ)
    (b := fun ξ ↦ C * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ)))
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun r ↦
      (continuous_forcedSymbol continuous_waveCosSymbol_uncurry hG r).aestronglyMeasurable)
    (integrable_forcedSymbol continuous_waveCosSymbol_uncurry norm_waveCosSymbol_le_one_add hG t)
    (((continuous_fourier_apply hG).comp (continuous_const.prodMk continuous_id)).add
      ((Complex.continuous_ofReal.comp laplacianSymbol.continuous).smul
        (continuous_forcedSymbol continuous_waveSinSymbol_uncurry hG t))).aestronglyMeasurable
    (ae_of_all _ fun ξ r hr ↦ hbd r hr ξ)
    ((Measure.integrable_pow_neg_integrablePower volume).const_mul _)
    (ae_of_all _ fun ξ r _ ↦ hasDerivAt_forcedSymbol_waveCosSymbol hG r ξ) x
  have hΔG : Continuous fun s ↦ Δ (G s) := by
    simpa only [Function.comp_def, SchwartzMap.laplacianCLM_eq'] using
      (LineDeriv.laplacianCLM ℝ E 𝓢(E, F)).continuous.comp hG
  have hadd := congrFun (Integrable.fourierInv_add (𝓕 (G t)).integrable
    (integrable_forcedSymbol continuous_waveSinSymbol_uncurry norm_waveSinSymbol_le_one_add hΔG
      t)) x
  rw [Pi.add_apply, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at hadd
  rw [heq]
  refine h.congr_deriv ?_
  simp_rw [laplacianSymbol_smul_forcedSymbol]
  rw [laplacian_waveForcedSolution hG, waveForcedSolution_eq_fourierInv_forcedSymbol,
    add_comm (𝓕⁻ (forcedSymbol waveSinSymbol (fun s ↦ Δ (G s)) t) x)]
  exact hadd

/-- **The forced wave equation.** The forced solution satisfies `∂ₜ²u = Δu + G` at every
point. -/
theorem deriv_deriv_waveForcedSolution [CompleteSpace F] {G : ℝ → 𝓢(E, F)} (hG : Continuous G)
    (t : ℝ) (x : E) :
    deriv (fun r ↦ deriv (fun r' ↦ waveForcedSolution G r' x) r) t =
      Δ (waveForcedSolution G t) x + G t x := by
  simp only [deriv_waveForcedSolution hG]
  exact (hasDerivAt_integral_waveSolution_sub hG t x).deriv

/-- The forced solution has initial velocity `0`. -/
theorem deriv_waveForcedSolution_time_zero [CompleteSpace F] {G : ℝ → 𝓢(E, F)}
    (hG : Continuous G) (x : E) : deriv (fun t ↦ waveForcedSolution G t x) 0 = 0 := by
  rw [deriv_waveForcedSolution hG, intervalIntegral.integral_same]

/-- **Smoothness in space.** At every time, the forced solution is `C^∞` on `E`. -/
theorem contDiff_waveForcedSolution {G : ℝ → 𝓢(E, F)} (hG : Continuous G) (t : ℝ) :
    ContDiff ℝ ∞ (waveForcedSolution G t) := by
  rw [waveForcedSolution_eq_fourierInv_forcedSymbol, Real.fourierInv_eq_fourier_comp_neg]
  exact Real.contDiff_fourier (N := ⊤) fun n _ ↦ by
    simpa using (integrable_pow_mul_norm_forcedSymbol continuous_waveSinSymbol_uncurry
      norm_waveSinSymbol_le_one_add hG t n).comp_neg

/-! ### Joint regularity in time and space -/

/-- A family of symbols `Φ t` on `E`, jointly continuous in `(t, ξ)`, whose moments
`‖ξ‖ⁿ ‖Φ r ξ‖` of every order are bounded by a multiple of `(1 + ‖ξ‖)^(-N)` for `r` in the ball of
radius `1` around every time, where `N` is Mathlib's integrable decay exponent of the volume. -/
private def IsRapidlyDecreasingFamily (Φ : ℝ → E → F) : Prop :=
  Continuous (Function.uncurry Φ) ∧ ∀ (t : ℝ) (n : ℕ), ∃ C, ∀ r ∈ Metric.ball t 1, ∀ ξ,
    ‖ξ‖ ^ n * ‖Φ r ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ))

omit [NormedSpace ℂ F] in
private theorem IsRapidlyDecreasingFamily.add {Φ Ψ : ℝ → E → F}
    (hΦ : IsRapidlyDecreasingFamily Φ) (hΨ : IsRapidlyDecreasingFamily Ψ) :
    IsRapidlyDecreasingFamily fun t ξ ↦ Φ t ξ + Ψ t ξ := by
  refine ⟨hΦ.1.add hΨ.1, fun t n ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hΦ.2 t n
  obtain ⟨C₂, hC₂⟩ := hΨ.2 t n
  refine ⟨C₁ + C₂, fun r hr ξ ↦ ?_⟩
  calc ‖ξ‖ ^ n * ‖Φ r ξ + Ψ r ξ‖ ≤ ‖ξ‖ ^ n * ‖Φ r ξ‖ + ‖ξ‖ ^ n * ‖Ψ r ξ‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (hC₁ r hr ξ) (hC₂ r hr ξ)

/-- Multiplication by a continuous symbol of polynomial growth `‖m ξ‖ ≤ K ‖ξ‖ᵏ` keeps a family
rapidly decreasing. -/
private theorem IsRapidlyDecreasingFamily.smul_left {Φ : ℝ → E → F}
    (hΦ : IsRapidlyDecreasingFamily Φ) {m : E → ℂ} (hm : Continuous m) {K : ℝ} {k : ℕ}
    (hmK : ∀ ξ, ‖m ξ‖ ≤ K * ‖ξ‖ ^ k) : IsRapidlyDecreasingFamily fun t ξ ↦ m ξ • Φ t ξ := by
  refine ⟨(hm.comp continuous_snd).smul hΦ.1, fun t n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hΦ.2 t (n + k)
  refine ⟨max K 0 * C, fun r hr ξ ↦ ?_⟩
  have hm' : ‖m ξ‖ ≤ max K 0 * ‖ξ‖ ^ k :=
    (hmK ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [norm_smul]
  calc ‖ξ‖ ^ n * (‖m ξ‖ * ‖Φ r ξ‖) ≤ ‖ξ‖ ^ n * (max K 0 * ‖ξ‖ ^ k * ‖Φ r ξ‖) := by gcongr
    _ = max K 0 * (‖ξ‖ ^ (n + k) * ‖Φ r ξ‖) := by ring
    _ ≤ max K 0 * (C * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ))) :=
        mul_le_mul_of_nonneg_left (hC r hr ξ) (le_max_right _ _)
    _ = _ := by ring

/-- The forced terms `∫₀ᵗ σ(t - s, ξ) 𝓕 G(s) ξ ds` form a rapidly decreasing family. -/
private theorem isRapidlyDecreasingFamily_forcedSymbol {σ : ℝ → E → ℂ}
    (hσc : Continuous (Function.uncurry σ)) (hσ : ∀ τ ξ, ‖σ τ ξ‖ ≤ 1 + |τ|) {G : ℝ → 𝓢(E, F)}
    (hG : Continuous G) : IsRapidlyDecreasingFamily (forcedSymbol σ G) := by
  refine ⟨?_, fun t n ↦ ?_⟩
  · have hf : Continuous
        (Function.uncurry fun (q : ℝ × E) (s : ℝ) ↦ σ (q.1 - s) q.2 • 𝓕 (G s) q.2) :=
      (hσc.comp (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))).smul
        ((continuous_fourier_apply hG).comp (continuous_snd.prodMk
          (continuous_snd.comp continuous_fst)))
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0) hf).comp
      (continuous_id.prodMk continuous_fst)
  · obtain ⟨C, -, hC⟩ := exists_forall_mem_ball_pow_mul_norm_forcedSymbol_le hσ hG t n
    exact ⟨C, hC⟩

/-- The Fourier transforms of a continuous Schwartz family form a rapidly decreasing family. -/
private theorem isRapidlyDecreasingFamily_fourier {G : ℝ → 𝓢(E, F)} (hG : Continuous G) :
    IsRapidlyDecreasingFamily fun t ξ ↦ 𝓕 (G t) ξ := by
  refine ⟨continuous_fourier_apply hG, fun t n ↦ ?_⟩
  obtain ⟨C, -, hC⟩ := exists_pow_mul_norm_fourier_le hG (|t| + 1) n
  exact ⟨C, fun r hr ξ ↦ hC r (mem_Icc_of_mem_ball_one hr) ξ⟩

/-- The inverse Fourier integrals `(t, x) ↦ 𝓕⁻ (Φ t) x` of a rapidly decreasing family are jointly
continuous. -/
private theorem IsRapidlyDecreasingFamily.continuous_fourierInv {Φ : ℝ → E → F}
    (hΦ : IsRapidlyDecreasingFamily Φ) : Continuous fun p : ℝ × E ↦ 𝓕⁻ (Φ p.1) p.2 := by
  refine Real.continuous_fourierInv_uncurry_of_dominated
    (fun s ↦ (hΦ.1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s₀ ↦ ?_) (ae_of_all _ fun ξ ↦ hΦ.1.comp (continuous_id.prodMk continuous_const))
  obtain ⟨C, hC⟩ := hΦ.2 s₀ 0
  refine ⟨_, (Measure.integrable_pow_neg_integrablePower volume).const_mul C,
    Filter.mem_of_superset (Metric.ball_mem_nhds s₀ one_pos) fun s hs ↦ ae_of_all _ fun ξ ↦ ?_⟩
  simpa using hC s hs ξ

/-- The direction-`y` derivative symbol `y.1 • Φ' + 2πi ⟪ξ, y.2⟫ • Φ` of a family `Φ` with time
derivative `Φ'`. -/
private theorem IsRapidlyDecreasingFamily.directional {Φ Φ' : ℝ → E → F}
    (hΦ : IsRapidlyDecreasingFamily Φ) (hΦ' : IsRapidlyDecreasingFamily Φ') (y : ℝ × E) :
    IsRapidlyDecreasingFamily
      fun t ξ ↦ y.1 • Φ' t ξ + (2 * π * Complex.I * inner ℝ ξ y.2 : ℂ) • Φ t ξ := by
  refine (hΦ'.smul_left (m := fun _ ↦ (y.1 : ℂ)) continuous_const (K := ‖(y.1 : ℂ)‖) (k := 0)
    (fun ξ ↦ by simp)).add (hΦ.smul_left (by fun_prop) (K := 2 * π * ‖y.2‖) (k := 1) fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, Complex.norm_ofNat, pow_one]
  have := abs_real_inner_le_norm ξ y.2
  have := pi_pos
  nlinarith [norm_nonneg ξ, norm_nonneg y.2]

/-- **Joint differentiability of the inverse Fourier integrals of a rapidly decreasing family**
whose time derivative is rapidly decreasing, with the directional derivatives given by the
symbols of `IsRapidlyDecreasingFamily.directional`. -/
private theorem IsRapidlyDecreasingFamily.differentiable_fourierInv_and_fderiv_apply
    {Φ Φ' : ℝ → E → F} (hΦ : IsRapidlyDecreasingFamily Φ) (hΦ' : IsRapidlyDecreasingFamily Φ')
    (hd : ∀ t ξ, HasDerivAt (Φ · ξ) (Φ' t ξ) t) :
    Differentiable ℝ (fun p : ℝ × E ↦ 𝓕⁻ (Φ p.1) p.2) ∧ ∀ y : ℝ × E,
      (fun p ↦ fderiv ℝ (fun p : ℝ × E ↦ 𝓕⁻ (Φ p.1) p.2) p y) =
        fun p ↦ 𝓕⁻ (fun ξ ↦ y.1 • Φ' p.1 ξ + (2 * π * Complex.I * inner ℝ ξ y.2 : ℂ) • Φ p.1 ξ)
          p.2 := by
  -- At every time `t`, the bounds of order `0` for `Φ'` and of order `1` for `Φ` on the ball of
  -- radius `1` around `t` dominate the hypotheses of the derivative formula.
  have key (t : ℝ) : ∃ b : E → ℝ, Integrable b ∧ (∀ ξ, ∀ s ∈ Metric.ball t 1, ‖Φ' s ξ‖ ≤ b ξ) ∧
      ∀ ξ, ∀ s ∈ Metric.ball t 1, ‖ξ‖ * ‖Φ s ξ‖ ≤ b ξ := by
    obtain ⟨C₀, hC₀⟩ := hΦ'.2 t 0
    obtain ⟨C₁, hC₁⟩ := hΦ.2 t 1
    refine ⟨fun ξ ↦ (C₀ + C₁) * (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ)),
      (Measure.integrable_pow_neg_integrablePower volume).const_mul _, fun ξ s hs ↦ ?_,
      fun ξ s hs ↦ ?_⟩
    · have h₀ := hC₀ s hs ξ
      have h₁ := hC₁ s hs ξ
      have hw : 0 ≤ (1 + ‖ξ‖) ^ (-((volume : Measure E).integrablePower : ℝ)) := by positivity
      rw [pow_zero, one_mul] at h₀
      nlinarith [mul_nonneg (norm_nonneg ξ) (norm_nonneg (Φ s ξ))]
    · have h₀ := hC₀ s hs ξ
      have h₁ := hC₁ s hs ξ
      rw [pow_one] at h₁
      nlinarith [norm_nonneg (Φ' s ξ)]
  have hint (t : ℝ) : Integrable (Φ t) := by
    obtain ⟨C, hC⟩ := hΦ.2 t 0
    refine ((Measure.integrable_pow_neg_integrablePower volume).const_mul C).mono'
      (hΦ.1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    simpa using hC t (Metric.mem_ball_self one_pos) ξ
  have hmeas (Ψ : ℝ → E → F) (hΨ : IsRapidlyDecreasingFamily Ψ) (s : ℝ) :
      AEStronglyMeasurable (Ψ s) :=
    (hΨ.1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  refine ⟨fun ⟨t, x⟩ ↦ ?_, fun y ↦ funext fun ⟨t, x⟩ ↦ ?_⟩
  · obtain ⟨b, hb, hb', hbd⟩ := key t
    exact Real.differentiableAt_fourierInv_uncurry_of_dominated (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall (hmeas Φ hΦ)) (hint t) (hmeas Φ' hΦ' t) (ae_of_all _ hb')
      (ae_of_all _ hbd) hb (ae_of_all _ fun ξ s _ ↦ hd s ξ) x
  · obtain ⟨b, hb, hb', hbd⟩ := key t
    exact Real.fderiv_fourierInv_uncurry_apply_of_dominated (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall (hmeas Φ hΦ)) (hint t) (hmeas Φ' hΦ' t) (ae_of_all _ hb')
      (ae_of_all _ hbd) hb (ae_of_all _ fun ξ s _ ↦ hd s ξ) x y

/-- **Joint regularity.** The forced solution is `C²` jointly in time and space: together with the
equation `TauCeti.deriv_deriv_waveForcedSolution` and the Cauchy data, it is a classical solution
of `∂ₜ²u - Δu = G`, `u(0) = 0`, `∂ₜu(0) = 0`. The forcing is only continuous in time, and `∂ₜ²u`
contains `G` itself, so no third time derivative is available in general. -/
theorem contDiff_uncurry_waveForcedSolution [CompleteSpace F] {G : ℝ → 𝓢(E, F)}
    (hG : Continuous G) : ContDiff ℝ 2 (Function.uncurry (waveForcedSolution G)) := by
  set Φ := forcedSymbol waveSinSymbol G
  set Ψ := forcedSymbol waveCosSymbol G
  set Θ : ℝ → E → F := fun t ξ ↦ 𝓕 (G t) ξ + (laplacianSymbol ξ : ℂ) • Φ t ξ
  have hΦ : IsRapidlyDecreasingFamily Φ := isRapidlyDecreasingFamily_forcedSymbol
    continuous_waveSinSymbol_uncurry norm_waveSinSymbol_le_one_add hG
  have hΨ : IsRapidlyDecreasingFamily Ψ := isRapidlyDecreasingFamily_forcedSymbol
    continuous_waveCosSymbol_uncurry norm_waveCosSymbol_le_one_add hG
  have hΘ : IsRapidlyDecreasingFamily Θ := (isRapidlyDecreasingFamily_fourier hG).add
    (hΦ.smul_left (Complex.continuous_ofReal.comp laplacianSymbol.continuous)
      (K := 4 * π ^ 2) (k := 2) fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, laplacianSymbol_apply, abs_neg,
          abs_of_nonneg (by positivity)])
  have hdΦ (t : ℝ) (ξ : E) : HasDerivAt (Φ · ξ) (Ψ t ξ) t :=
    hasDerivAt_forcedSymbol_waveSinSymbol hG t ξ
  have hdΨ (t : ℝ) (ξ : E) : HasDerivAt (Ψ · ξ) (Θ t ξ) t :=
    hasDerivAt_forcedSymbol_waveCosSymbol hG t ξ
  have hu : Function.uncurry (waveForcedSolution G) = fun p : ℝ × E ↦ 𝓕⁻ (Φ p.1) p.2 := by
    funext ⟨t, x⟩
    rw [Function.uncurry_apply_pair, waveForcedSolution_eq_fourierInv_forcedSymbol]
  obtain ⟨hdiff, hfd⟩ := hΦ.differentiable_fourierInv_and_fderiv_apply hΨ hdΦ
  rw [hu]
  refine (contDiff_succ_iff_fderiv_apply (n := 1)).2 ⟨hdiff, by simp, fun y ↦ ?_⟩
  rw [hfd y]
  -- The directional derivative is again the inverse Fourier integral of a rapidly decreasing
  -- family, whose time derivative is rapidly decreasing, and the same argument applies once more.
  obtain ⟨hdiff₁, hfd₁⟩ := (hΦ.directional hΨ y).differentiable_fourierInv_and_fderiv_apply
    (hΨ.directional hΘ y) fun t ξ ↦ ((hdΨ t ξ).const_smul y.1).add ((hdΦ t ξ).const_smul _)
  refine (contDiff_succ_iff_fderiv_apply (n := 0)).2 ⟨hdiff₁, by simp, fun z ↦ ?_⟩
  rw [hfd₁ z, contDiff_zero]
  exact ((hΦ.directional hΨ y).directional (hΨ.directional hΘ y) z).continuous_fourierInv

/-! ### Agreement with the `L²` solution -/

section L2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Agreement with the `L²` Duhamel integral.** At every time, the forced solution is a
representative of `∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds` in `L²(E, F)`. -/
theorem waveForcedSolution_ae_eq_integral_waveSinPropagator {G : ℝ → 𝓢(E, F)}
    (hG : Continuous G) (t : ℝ) :
    waveForcedSolution G t =ᵐ[volume]
      ⇑(∫ s in 0..t, waveSinPropagator F (t - s) ((G s).toLp 2) :
        Lp F 2 (volume : Measure E)) := by
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 t)) := Real.isFiniteMeasure_restrict_Ioc _ _
  set X : ℝ → E → F := fun s x ↦ waveSolution 0 (G s) (t - s) x with hX
  have hGl : Continuous fun s ↦ ((G s).toLp 2 : Lp F 2 (volume : Measure E)) :=
    (SchwartzMap.toLpCLM ℂ F 2 volume).continuous.comp hG
  have hcont : Continuous fun s ↦ waveSinPropagator F (t - s) ((G s).toLp 2) :=
    (continuous_waveSinPropagator_sub_prod hGl).comp (continuous_const.prodMk continuous_id)
  -- The free solutions are jointly measurable in time and space, as parametric integrals of a
  -- continuous integrand.
  have hXm : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.uIoc 0 t)).prod volume) := by
    have hc : Continuous fun q : (ℝ × E) × E ↦
        𝐞 (inner ℝ q.2 q.1.2) • waveSinSymbol (t - q.1.1) q.2 • 𝓕 (G q.1.1) q.2 :=
      ((continuous_fourierChar.comp
        (continuous_snd.inner (continuous_snd.comp continuous_fst))).smul
        ((continuous_forcedIntegrand continuous_waveSinSymbol_uncurry hG t).comp
          (continuous_snd.prodMk (continuous_fst.comp continuous_fst))))
    have hsm := hc.stronglyMeasurable.integral_prod_right' (ν := volume)
    refine hsm.aestronglyMeasurable.congr (ae_of_all _ fun ⟨s, x⟩ ↦ ?_)
    simp only [hX, Function.uncurry_apply_pair, waveSolution_zero_left, Real.fourierInv_eq]
  have heq : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 t)),
      ⇑(waveSinPropagator F (t - s) ((G s).toLp 2)) =ᵐ[volume] X s :=
    ae_of_all _ fun s ↦ by
      have h := (waveSolution_ae_eq_waveCosPropagator_add_waveSinPropagator 0 (G s) (t - s)).symm
      simpa only [SchwartzMap.toLp_zero, map_zero, zero_add, hX] using h
  have hL := (hcont.integrableOn_uIoc (a := 0) (b := t)).coeFn_integral_Lp hXm heq
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  filter_upwards [Lp.coeFn_smul (if (0 : ℝ) ≤ t then (1 : ℝ) else -1)
    (∫ s in Set.uIoc 0 t, waveSinPropagator F (t - s) ((G s).toLp 2)), hL] with x h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, waveForcedSolution_eq_integral hG,
    intervalIntegral.intervalIntegral_eq_integral_uIoc]

/-- **Pointwise solutions of the forced problem agree with Duhamel's `L²` solution.** For
Schwartz data `f, g` and Schwartz forcing `G` continuous into the Schwartz space, the pointwise
solution `TauCeti.waveSolution f g t + TauCeti.waveForcedSolution G t` of `∂ₜ²u - Δu = G`,
`u(0) = f`, `∂ₜu(0) = g` is at every time a representative of the `L²` solution
`TauCeti.waveDuhamelSolution` with the same data and forcing. -/
theorem waveSolution_add_waveForcedSolution_ae_eq_waveDuhamelSolution {G : ℝ → 𝓢(E, F)}
    (hG : Continuous G) (f g : 𝓢(E, F)) (t : ℝ) :
    waveSolution f g t + waveForcedSolution G t =ᵐ[volume]
      ⇑(waveDuhamelSolution F (f.toLp 2) (g.toLp 2) (fun s ↦ (G s).toLp 2) t) := by
  rw [waveDuhamelSolution_def]
  filter_upwards [waveSolution_ae_eq_waveCosPropagator_add_waveSinPropagator f g t,
    waveForcedSolution_ae_eq_integral_waveSinPropagator hG t,
    Lp.coeFn_add (waveCosPropagator F t (f.toLp 2) + waveSinPropagator F t (g.toLp 2))
      (∫ s in 0..t, waveSinPropagator F (t - s) ((G s).toLp 2))] with x h₁ h₂ h₃
  rw [Pi.add_apply, h₁, h₂, h₃, Pi.add_apply]

end L2

end TauCeti
