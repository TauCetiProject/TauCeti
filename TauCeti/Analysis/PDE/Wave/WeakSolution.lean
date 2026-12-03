/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Energy
import TauCeti.Analysis.Calculus.Taylor.OrderOne
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.MeasureTheory.Function.ContinuousApproximation
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Weak solutions of the forced wave equation on `L²`

On a finite-dimensional real inner product space `E`, let `D = √(-Δ)` be the Fourier multiplier
with symbol `TauCeti.sqrtNegLaplacianSymbol`, `ξ ↦ 2π ‖ξ‖`. The Cauchy problem for the wave
equation

`∂ₜ²u - Δu = G`, `u(0) = f`, `∂ₜu(0) = g`

is solved by Duhamel's formula

`u(t) = cos (tD) f + D⁻¹ sin (tD) g + ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds`

in terms of the propagators `cos (tD)` (`TauCeti.waveCosPropagator`) and `D⁻¹ sin (tD)`
(`TauCeti.waveSinPropagator`). A strong solution on an order-connected set of times containing
`0` and `t`, whose forcing is integrable between `0` and `t`, is given at time `t` by this formula
(`TauCeti.IsWaveSolutionOn.eq_waveCosPropagator_add_waveSinPropagator_add_integral`), that is by
`TauCeti.waveDuhamelSolution` with the data `u(0)` and `∂ₜu(0)`
(`TauCeti.IsWaveSolutionOn.eq_waveDuhamelSolution`). Conversely,
this file shows that the formula `TauCeti.waveDuhamelSolution f g G` solves the forced problem
for all data `f, g ∈ L²` and every continuous forcing `G : ℝ → L²`, in the weak sense.

The solution starts from `f` (`TauCeti.waveDuhamelSolution_zero`). At time `t` it is
homogeneous in the data and the forcing (`TauCeti.waveDuhamelSolution_smul`), and additive in the
data and in forcings integrable between `0` and `t` (`TauCeti.waveDuhamelSolution_add`); so it is
linear on pairs of data `f, g ∈ L²` and continuous forcings. For forcing integrable between `0`
and `t` it is bounded by `‖u(t)‖ ≤ ‖f‖ + |t| ‖g‖ + |∫₀ᵗ |t - s| ‖G(s)‖ ds|`
(`TauCeti.norm_waveDuhamelSolution_le`), and for `0 ≤ t ≤ T` its Duhamel term is the retarded
integral `∫_{s < t} D⁻¹ sin ((t - s)D) G(s) ds` of the forcing restricted to `[0, T]`
(`TauCeti.waveDuhamelSolution_eq_setIntegral_Iio`), the form treated by the retarded Strichartz
estimates. For continuous forcing it is continuous in time
(`TauCeti.continuous_waveDuhamelSolution`). So it is for locally integrable forcing
(`TauCeti.continuous_waveDuhamelSolution_of_locallyIntegrable`), and on `[a, b] ∋ 0` for forcing
integrable on `[a, b]` (`TauCeti.continuousOn_waveDuhamelSolution_of_integrableOn`), where it
depends only on the forcing on `[a, b]` (`TauCeti.waveDuhamelSolution_indicator_Icc`). For
continuous forcing and every `φ ∈ L²` whose distributional Laplacian `ψ = Δφ` lies in `L²`, the
scalar function `t ↦ ⟪φ, u(t)⟫` is twice differentiable, with

`d/dt ⟪φ, u(t)⟫ = ⟪ψ, D⁻¹ sin (tD) f⟫ + ⟪φ, cos (tD) g + ∫₀ᵗ cos ((t - s)D) G(s) ds⟫`,
`d²/dt² ⟪φ, u(t)⟫ = ⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫`

(`TauCeti.hasDerivAt_inner_waveDuhamelSolution`,
`TauCeti.hasDerivAt_deriv_inner_waveDuhamelSolution`). At `t = 0` the first derivative is
`⟪φ, g⟫`, so `u` takes the initial velocity `g` weakly
(`TauCeti.hasDerivAt_inner_waveDuhamelSolution_zero`). Every Schwartz function `φ` is admissible,
with `ψ = Δφ`, so `u` solves the wave equation in the sense of distributions in space
(`TauCeti.hasDerivAt_deriv_inner_toLp_waveDuhamelSolution`). Integrating by parts twice in time,
`∫ θ''(t) ⟪φ, u(t)⟫ dt = ∫ θ(t) (⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫) dt` for every compactly supported `C²`
function `θ` (`TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution`), which is the equation
tested against `θ(t) φ(x)`.

The tested form holds for forcing that is only integrable: if `a ≤ 0 ≤ b`, `G` is integrable on
`[a, b]` and `θ` vanishes outside `[a, b]`, then
`∫ θ''(t) ⟪φ, u(t)⟫ dt = ∫ θ(t) ⟪ψ, u(t)⟫ dt + ∫ θ(t) ⟪φ, G(t)⟫ dt`
(`TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrableOn`). Continuous
forcings `Gₙ` approximate `G` in `L¹`, and on `[a, b]` the solutions depend on the forcing through
the a priori bound `‖u(t)‖ ≤ ‖f‖ + |t| ‖g‖ + |t| ∫_{Ι 0 t} ‖G‖`
(`TauCeti.norm_waveDuhamelSolution_le_mul_setIntegral`), so each term of the identity passes to the
limit.

This tested form passes to limits that need not lie in `L²`. Let `a ≤ 0 ≤ b`. If solutions `uᵢ`
with data in `L²` and forcings `Gᵢ` integrable on `[a, b]` converge to `U : ℝ → L^r` in `L^r` at
almost every time of `[a, b]` and in the mixed norm `L^q([a, b]; L^r_x)`, `1 ≤ q`, then for every
Schwartz `φ` and every `θ` vanishing outside `[a, b]` the tested forcings `∫ θ(t) ⟪φ, Gᵢ(t)⟫ dt`
converge to `∫ θ''(t) ∫ ⟪φ, U(t)⟫ dx dt - ∫ θ(t) ∫ ⟪Δφ, U(t)⟫ dx dt`
(`TauCeti.tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution`), by Hölder's inequality in
space and in time (`TauCeti.tendsto_integral_mul_integral_inner_of_tendsto_eLpNorm_eLpNorm_sub`):
`∂ₜ²U - ΔU` is the limit of the forcings on `(a, b)` in the sense of distributions. For limits of
free waves, `∫ θ''(t) ∫ ⟪φ, U(t)⟫ dx dt = ∫ θ(t) ∫ ⟪Δφ, U(t)⟫ dx dt` for every compactly supported
`θ` (`TauCeti.integral_deriv_deriv_mul_integral_inner_eq_of_tendsto_waveDuhamelSolution`). This
identifies the evolutions of data in homogeneous Besov spaces, defined as such limits, as solutions
of the wave equation.

On `[0, T]`, `T ≥ 0`, the data enter through boundary terms at `t = 0`. For forcing integrable on
`[0, T]` and a `C²` function `θ` vanishing with its derivative at `T`, but not necessarily at `0`,
the solution satisfies the **weak formulation of the Cauchy problem**

`∫₀ᵀ θ''(t) ⟪φ, u(t)⟫ dt = θ(0) ⟪φ, g⟫ - θ'(0) ⟪φ, f⟫ + ∫₀ᵀ θ(t) (⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫) dt`

(`TauCeti.setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution`): integrate by parts twice on
`[0, T]` for continuous forcing, and approximate in `L¹(0, T; L²)`. It passes to limits `U` in
`L^q(0, T; L^r_x)`: for Schwartz `φ`, the data and forcing terms converge to
`∫₀ᵀ θ''(t) ∫ ⟪φ, U(t)⟫ dx dt - ∫₀ᵀ θ(t) ∫ ⟪Δφ, U(t)⟫ dx dt`
(`TauCeti.tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution`), and for sums of series
of solutions, such as the dyadic Duhamel series, the series of these terms has this sum
(`TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`).

Integrating twice in time, Taylor's formula of order one gives the **weak formulation**: for all
such `φ, ψ` and every time `t`,

`⟪φ, u(t)⟫ = ⟪φ, f⟫ + t ⟪φ, g⟫ + ∫₀ᵗ (t - s) (⟪ψ, u(s)⟫ + ⟪φ, G(s)⟫) ds`

(`TauCeti.inner_waveDuhamelSolution`, and `TauCeti.inner_toLp_waveDuhamelSolution` for Schwartz
`φ`), which makes sense for every `u` continuous in time with values in `L²`.

By the subtraction formula `TauCeti.waveSinPropagator_sub`, for continuous forcing `G` the
retarded term is

`∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds =`
`D⁻¹ sin (tD) ∫₀ᵗ cos (sD) G(s) ds - cos (tD) ∫₀ᵗ D⁻¹ sin (sD) G(s) ds`.

The propagators are self-adjoint (`TauCeti.isSelfAdjoint_waveCosPropagator`,
`TauCeti.isSelfAdjoint_waveSinPropagator`), so they can be moved onto the test function `φ`. There
they are differentiated by `TauCeti.hasDerivAt_waveSinPropagator_apply`,
`∂ₜ (D⁻¹ sin (tD) φ) = cos (tD) φ` for every `φ ∈ L²`, and by
`TauCeti.hasDerivAt_waveCosPropagator_apply`, `∂ₜ (cos (tD) φ) = D⁻¹ sin (tD) ψ` when
`Δφ = ψ ∈ L²`.

The retarded Duhamel integral `u(t) = ∫_{s < t} D⁻¹ sin ((t - s)D) G(s) ds`, the solution with zero
data at `t = -∞`, solves the forced equation for forcing `G` that is only integrable, not
continuous, provided `s ↦ D⁻¹ sin (sD) G(s)` is integrable too:
`∫ θ''(t) ⟪φ, u(t)⟫ dt = ∫ θ(t) (⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫) dt`
(`TauCeti.integral_deriv_deriv_mul_inner_setIntegral_Iio_waveSinPropagator_sub`). Here Fubini's
theorem reduces the claim to integrations by parts against the free waves
`t ↦ D⁻¹ sin ((t - s)D) G(s)` started at each time `s`, which vanish at `t = s` with velocity
`G(s)`.
The second hypothesis is needed because `‖D⁻¹ sin (sD)‖` grows like `|s|`; it holds for forcing
terms frequency-localized away from the origin. Both sides of this identity pass to limits in a
mixed norm `L^q_t L^r_x` (`TauCeti.tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub`),
so a limit of sums `∑ⱼ uⱼ` of retarded integrals solves `∂ₜ²U - ΔU = ∑ⱼ Gⱼ` in the sense of
distributions
(`TauCeti.hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub`).

## Main declarations

* `TauCeti.waveDuhamelSolution`: the solution formula, with
  `TauCeti.continuous_waveDuhamelSolution`,
  `TauCeti.continuous_waveDuhamelSolution_of_locallyIntegrable`,
  `TauCeti.continuousOn_waveDuhamelSolution_of_integrableOn`, `TauCeti.waveDuhamelSolution_add`,
  `TauCeti.waveDuhamelSolution_sum`, `TauCeti.waveDuhamelSolution_smul`,
  `TauCeti.waveDuhamelSolution_congr`, `TauCeti.waveDuhamelSolution_indicator_Icc` and
  `TauCeti.waveDuhamelSolution_eq_setIntegral_Iio`;
* `TauCeti.norm_waveDuhamelSolution_le` and `TauCeti.norm_waveDuhamelSolution_le_mul_setIntegral`:
  a priori bounds;
* `TauCeti.hasDerivAt_inner_waveDuhamelSolution`,
  `TauCeti.hasDerivAt_deriv_inner_waveDuhamelSolution`: the weak wave equation;
* `TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution`: the wave equation tested against
  `θ(t) φ(x)`, and `TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrableOn` for
  integrable forcing;
* `TauCeti.integral_deriv_deriv_mul_integral_inner_eq_of_tendsto_waveDuhamelSolution`: limits of
  free waves in a mixed norm `L^q_t L^r_x` solve the wave equation in the sense of distributions;
* `TauCeti.tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution`: limits of forced waves in
  a mixed norm `L^q([a, b]; L^r_x)` solve the forced wave equation on `(a, b)`;
* `TauCeti.setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution`: the weak formulation of the
  Cauchy problem on `[0, T]` for forcing integrable on `[0, T]`;
* `TauCeti.tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution`,
  `TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`: limits and sums of
  series of such solutions in a mixed norm `L^q(0, T; L^r_x)` are weak solutions of the Cauchy
  problem;
* `TauCeti.inner_waveDuhamelSolution`, `TauCeti.inner_toLp_waveDuhamelSolution`: Duhamel's formula
  satisfies the weak formulation, integrated twice in time.
* `TauCeti.integral_deriv_deriv_mul_inner_setIntegral_Iio_waveSinPropagator_sub`: the retarded
  integral of an integrable forcing term solves the forced wave equation, tested against
  `θ(t) φ(x)`;
* `TauCeti.hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub`:
  limits in a mixed norm of sums of retarded integrals solve the wave equation forced by the sum
  of the forcing terms, in the sense of distributions.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Chapter 2 (the Fourier solution of the wave equation and
  Duhamel's formula).
* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Birkhäuser, 2011, Section 3.14 (cosine and sine families).
-/

public section

noncomputable section

open scoped FourierTransform ComplexInnerProductSpace Topology ENNReal SchwartzMap Laplacian
open scoped Interval
open MeasureTheory Filter Real FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The solution formula -/

variable (F) in
/-- **Duhamel's formula** `u(t) = cos (tD) f + D⁻¹ sin (tD) g + ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds`
on `L²`, for data `f, g` and forcing `G`. The formula is defined for every `G`, the Bochner
integral being `0` where it does not exist. For continuous `G` it is a weak solution of the
Cauchy problem `∂ₜ²u - Δu = G`, `u(0) = f`, `∂ₜu(0) = g`
(`TauCeti.hasDerivAt_deriv_inner_waveDuhamelSolution`,
`TauCeti.hasDerivAt_inner_waveDuhamelSolution_zero`). -/
def waveDuhamelSolution (f g : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) : Lp F 2 (volume : Measure E) :=
  waveCosPropagator F t f + waveSinPropagator F t g +
    ∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (G s)

theorem waveDuhamelSolution_def (f g : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) :
    waveDuhamelSolution F f g G t = waveCosPropagator F t f + waveSinPropagator F t g +
      ∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (G s) :=
  (rfl)

/-- The solution starts from the initial displacement. -/
@[simp]
theorem waveDuhamelSolution_zero (f g : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) : waveDuhamelSolution F f g G 0 = f := by
  simp [waveDuhamelSolution_def]

/-- Without forcing, the solution is the free solution `cos (tD) f + D⁻¹ sin (tD) g`. -/
@[simp]
theorem waveDuhamelSolution_zero_forcing (f g : Lp F 2 (volume : Measure E)) (t : ℝ) :
    waveDuhamelSolution F f g 0 t = waveCosPropagator F t f + waveSinPropagator F t g := by
  simp [waveDuhamelSolution_def]

/-- With zero data and zero forcing, the solution vanishes at all times. -/
@[simp]
theorem waveDuhamelSolution_zero_zero_zero :
    waveDuhamelSolution F (0 : Lp F 2 (volume : Measure E)) 0 0 = 0 :=
  funext fun t ↦ by simp

/-- The solution is homogeneous in the data and the forcing. -/
theorem waveDuhamelSolution_smul (c : ℂ) (f g : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) :
    waveDuhamelSolution F (c • f) (c • g) (c • G) t = c • waveDuhamelSolution F f g G t := by
  simp only [waveDuhamelSolution_def, map_smul, Pi.smul_apply, intervalIntegral.integral_smul,
    smul_add]

/-- **Superposition**: for forcings integrable between `0` and `t`, the solution at time `t` is
additive in the data and the forcing. -/
theorem waveDuhamelSolution_add (f₁ f₂ g₁ g₂ : Lp F 2 (volume : Measure E))
    {G₁ G₂ : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ} (hG₁ : IntervalIntegrable G₁ volume 0 t)
    (hG₂ : IntervalIntegrable G₂ volume 0 t) :
    waveDuhamelSolution F (f₁ + f₂) (g₁ + g₂) (G₁ + G₂) t =
      waveDuhamelSolution F f₁ g₁ G₁ t + waveDuhamelSolution F f₂ g₂ G₂ t := by
  simp only [waveDuhamelSolution_def, map_add, Pi.add_apply,
    intervalIntegral.integral_add hG₁.waveSinPropagator_sub_apply hG₂.waveSinPropagator_sub_apply]
  abel

/-- Every `L²` Fourier multiplier commutes with the solution: for a forcing integrable between `0`
and `t`, applying it to the solution at time `t` gives the solution at time `t` with the multiplier
applied to the data and to the forcing. -/
theorem fourierMultiplierCLM_waveDuhamelSolution (m : Lp ℂ ∞ (volume : Measure E))
    (f g : Lp F 2 (volume : Measure E)) {G : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ}
    (hG : IntervalIntegrable G volume 0 t) :
    Lp.fourierMultiplierCLM F m (waveDuhamelSolution F f g G t) =
      waveDuhamelSolution F (Lp.fourierMultiplierCLM F m f) (Lp.fourierMultiplierCLM F m g)
        (fun s ↦ Lp.fourierMultiplierCLM F m (G s)) t := by
  rw [waveDuhamelSolution_def, waveDuhamelSolution_def, map_add, map_add,
    fourierMultiplierCLM_waveCosPropagator_apply, fourierMultiplierCLM_waveSinPropagator_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hG.waveSinPropagator_sub_apply]
  simp_rw [fourierMultiplierCLM_waveSinPropagator_apply]

/-- The **a priori bound** `‖u(t)‖ ≤ ‖f‖ + |t| ‖g‖ + |∫₀ᵗ |t - s| ‖G(s)‖ ds|`, for forcing `G`
integrable between `0` and `t`. -/
theorem norm_waveDuhamelSolution_le (f g : Lp F 2 (volume : Measure E))
    {G : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ} (hG : IntervalIntegrable G volume 0 t) :
    ‖waveDuhamelSolution F f g G t‖ ≤
      ‖f‖ + |t| * ‖g‖ + |∫ s in (0 : ℝ)..t, |t - s| * ‖G s‖| := by
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact ((waveCosPropagator F t).le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_waveCosPropagator_le t))
  · exact ((waveSinPropagator F t).le_opNorm g).trans
      (by gcongr; exact norm_waveSinPropagator_le t)
  · refine intervalIntegral.norm_integral_le_abs_of_norm_le (Eventually.of_forall fun s ↦ ?_)
      (hG.norm.continuousOn_mul (by fun_prop : Continuous fun s ↦ |t - s|).continuousOn)
    exact ((waveSinPropagator F (t - s)).le_opNorm _).trans
      (by gcongr; exact norm_waveSinPropagator_le _)

/-- The **a priori bound** `‖u(t)‖ ≤ ‖f‖ + |t| ‖g‖ + |t| ∫_{Ι 0 t} ‖G(s)‖ ds`, for forcing `G`
integrable between `0` and `t`. -/
theorem norm_waveDuhamelSolution_le_mul_setIntegral (f g : Lp F 2 (volume : Measure E))
    {G : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ} (hG : IntervalIntegrable G volume 0 t) :
    ‖waveDuhamelSolution F f g G t‖ ≤ ‖f‖ + |t| * ‖g‖ + |t| * ∫ s in Ι 0 t, ‖G s‖ := by
  have hG' : Integrable (fun s ↦ |t| * ‖G s‖) (volume.restrict (Ι 0 t)) :=
    (intervalIntegrable_iff.1 hG).norm.const_mul _
  -- Between `0` and `t`, the weight `|t - s|` is at most `|t|`.
  have h : |∫ s in (0 : ℝ)..t, |t - s| * ‖G s‖| ≤ |t| * ∫ s in Ι 0 t, ‖G s‖ := calc
    _ ≤ ∫ s in Ι 0 t, ‖|t - s| * ‖G s‖‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ s in Ι 0 t, |t| * ‖G s‖ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hG'
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_)
      dsimp only
      rw [norm_mul, norm_norm, Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (by simpa using Set.abs_sub_right_of_mem_uIcc (Set.uIoc_subset_uIcc hs)) (norm_nonneg _)
    _ = |t| * ∫ s in Ι 0 t, ‖G s‖ := integral_const_mul _ _
  linarith [norm_waveDuhamelSolution_le f g hG]

/-- The solution at time `t` depends on the forcing only through its values between `0` and
`t`. -/
theorem waveDuhamelSolution_congr (f g : Lp F 2 (volume : Measure E))
    {G₁ G₂ : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ} (h : Set.EqOn G₁ G₂ (Set.uIcc 0 t)) :
    waveDuhamelSolution F f g G₁ t = waveDuhamelSolution F f g G₂ t := by
  rw [waveDuhamelSolution_def, waveDuhamelSolution_def,
    intervalIntegral.integral_congr fun s hs ↦ congrArg (waveSinPropagator F (t - s)) (h hs)]

/-- **Superposition** for finite families: for forcings integrable between `0` and `t`, the
solution at time `t` with the summed data and forcing is the sum of the solutions. -/
theorem waveDuhamelSolution_sum {ι : Type*} (s : Finset ι) (f g : ι → Lp F 2 (volume : Measure E))
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} {t : ℝ}
    (hG : ∀ i ∈ s, IntervalIntegrable (G i) volume 0 t) :
    waveDuhamelSolution F (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, G i) t =
      ∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t := by
  simp only [waveDuhamelSolution_def, map_sum, Finset.sum_apply,
    intervalIntegral.integral_finsetSum fun i hi ↦ (hG i hi).waveSinPropagator_sub_apply,
    Finset.sum_add_distrib]

/-- For `0 ≤ t ≤ T`, the Duhamel term of the solution at time `t` is the retarded integral
`∫_{s < t} D⁻¹ sin ((t - s)D) G(s) ds` of the forcing restricted to `[0, T]` and extended by zero,
the form treated by the retarded Strichartz estimates
(`ContDiffBump.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum`). -/
theorem waveDuhamelSolution_eq_setIntegral_Iio (f g : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    waveDuhamelSolution F f g G t = waveCosPropagator F t f + waveSinPropagator F t g +
      ∫ s in Set.Iio t, waveSinPropagator F (t - s) ((Set.Icc 0 T).indicator G s) := by
  have hind : (fun s ↦ waveSinPropagator F (t - s) ((Set.Icc 0 T).indicator G s)) =
      (Set.Icc 0 T).indicator fun s ↦ waveSinPropagator F (t - s) (G s) :=
    funext fun s ↦ by by_cases hs : s ∈ Set.Icc 0 T <;> simp [hs]
  have hset : Set.Iio t ∩ Set.Icc 0 T = Set.Ico 0 t :=
    Set.ext fun s ↦ ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁, h₂.le.trans htT⟩⟩
  rw [waveDuhamelSolution_def, hind, setIntegral_indicator measurableSet_Icc, hset,
    integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le ht]

/-- If the forcing `G` is almost everywhere strongly measurable on `[0, T]`, then so is the
solution `t ↦ u(t)` given by Duhamel's formula: on `[0, T]` it is the free solution plus the
retarded integral of the forcing restricted to `[0, T]`. -/
theorem aestronglyMeasurable_waveDuhamelSolution_restrict (f g : Lp F 2 (volume : Measure E))
    {G : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Set.Icc 0 T))) :
    AEStronglyMeasurable (fun t ↦ waveDuhamelSolution F f g G t)
      (volume.restrict (Set.Icc 0 T)) := by
  have hGi : AEStronglyMeasurable ((Set.Icc 0 T).indicator G) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).2 hG
  refine (((continuous_waveCosPropagator_apply f).add
    (continuous_waveSinPropagator_apply g)).aestronglyMeasurable.add
      (aestronglyMeasurable_setIntegral_Iio_waveSinPropagator_sub hGi)).restrict.congr ?_
  exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
    (waveDuhamelSolution_eq_setIntegral_Iio f g G ht.1 ht.2).symm

/-- A strong solution of `∂ₜ²u - Δu = G` on an order-connected set of times `s` containing `0` and
`t`, with `G` integrable between `0` and `t`, is given at time `t` by Duhamel's formula with the
data `u(0)` and `u'(0)`. -/
theorem IsWaveSolutionOn.eq_waveDuhamelSolution {u u' u'' G : ℝ → Lp F 2 (volume : Measure E)}
    {s : Set ℝ} [s.OrdConnected] (hu : IsWaveSolutionOn u u' u'' G s) {t : ℝ} (h0 : 0 ∈ s)
    (ht : t ∈ s) (hG : IntervalIntegrable G volume 0 t) :
    u t = waveDuhamelSolution F (u 0) (u' 0) G t := by
  rw [hu.eq_waveCosPropagator_add_waveSinPropagator_add_integral h0 ht hG, sub_zero,
    waveDuhamelSolution_def]

section Duhamel

variable {G : ℝ → Lp F 2 (volume : Measure E)}

/-- The integral `∫₀ᵗ cos (sD) G(s) ds` of the Duhamel splitting. -/
private def duhamelCos (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) :
    Lp F 2 (volume : Measure E) :=
  ∫ s in (0 : ℝ)..t, waveCosPropagator F s (G s)

/-- The integral `∫₀ᵗ D⁻¹ sin (sD) G(s) ds` of the Duhamel splitting. -/
private def duhamelSin (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) :
    Lp F 2 (volume : Measure E) :=
  ∫ s in (0 : ℝ)..t, waveSinPropagator F s (G s)

private theorem hasDerivAt_duhamelCos (hG : Continuous G) (t : ℝ) :
    HasDerivAt (duhamelCos G) (waveCosPropagator F t (G t)) t :=
  (hG.waveCosPropagator_apply.integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem hasDerivAt_duhamelSin (hG : Continuous G) (t : ℝ) :
    HasDerivAt (duhamelSin G) (waveSinPropagator F t (G t)) t :=
  (hG.waveSinPropagator_apply.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- For continuous forcing `G`, the Duhamel term splits as
`D⁻¹ sin (tD) ∫₀ᵗ cos (sD) G - cos (tD) ∫₀ᵗ D⁻¹ sin (sD) G`. -/
private theorem integral_waveSinPropagator_sub_apply (hG : Continuous G) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (G s) =
      waveSinPropagator F t (duhamelCos G t) - waveCosPropagator F t (duhamelSin G t) := by
  have hc₁ : Continuous fun s ↦ waveCosPropagator F s (G s) := hG.waveCosPropagator_apply
  have hc₂ : Continuous fun s ↦ waveSinPropagator F s (G s) := hG.waveSinPropagator_apply
  simp_rw [waveSinPropagator_sub, sub_apply, ContinuousLinearMap.comp_apply]
  have hc₃ : Continuous fun s ↦ waveSinPropagator F t (waveCosPropagator F s (G s)) :=
    (waveSinPropagator F t).continuous.comp hc₁
  have hc₄ : Continuous fun s ↦ waveCosPropagator F t (waveSinPropagator F s (G s)) :=
    (waveCosPropagator F t).continuous.comp hc₂
  rw [intervalIntegral.integral_sub (hc₃.intervalIntegrable 0 t) (hc₄.intervalIntegrable 0 t),
    duhamelCos, duhamelSin,
    (waveSinPropagator F t).intervalIntegral_comp_comm (hc₁.intervalIntegrable 0 t),
    (waveCosPropagator F t).intervalIntegral_comp_comm (hc₂.intervalIntegrable 0 t)]

/-- For continuous forcing, the solution is continuous in time with values in `L²`. -/
theorem continuous_waveDuhamelSolution (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) :
    Continuous (waveDuhamelSolution F f g G) :=
  ((continuous_waveCosPropagator_apply f).add (continuous_waveSinPropagator_apply g)).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
      (f := fun t s ↦ waveSinPropagator F (t - s) (G s)) (continuous_waveSinPropagator_uncurry.comp
        ((continuous_fst.sub continuous_snd).prodMk (hG.comp continuous_snd))) continuous_id)

variable {φ ψ : Lp F 2 (volume : Measure E)}

/-- Against a test function `φ` with `Δφ = ψ`, for continuous forcing `G`, the integral
`∫₀ᵗ cos ((t - s)D) G(s) ds` splits as
`⟪cos (tD) φ, ∫₀ᵗ cos (sD) G⟫ - ⟪D⁻¹ sin (tD) ψ, ∫₀ᵗ D⁻¹ sin (sD) G⟫`. -/
private theorem inner_integral_waveCosPropagator_sub_apply
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (hG : Continuous G) (t : ℝ) :
    ⟪φ, ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)⟫ =
      ⟪waveCosPropagator F t φ, duhamelCos G t⟫ -
        ⟪waveSinPropagator F t ψ, duhamelSin G t⟫ := by
  have hc₁ : Continuous fun s ↦ waveCosPropagator F s (G s) := hG.waveCosPropagator_apply
  have hc₂ : Continuous fun s ↦ waveSinPropagator F s (G s) := hG.waveSinPropagator_apply
  have hc₃ : Continuous fun s ↦ waveCosPropagator F (t - s) (G s) := by
    have := (hG.comp (continuous_sub_left t)).waveCosPropagator_apply.comp (continuous_sub_left t)
    simpa [Function.comp_def] using this
  have hinner (y : Lp F 2 (volume : Measure E)) {h : ℝ → Lp F 2 (volume : Measure E)}
      (hh : Continuous h) : ⟪y, ∫ s in (0 : ℝ)..t, h s⟫ = ∫ s in (0 : ℝ)..t, ⟪y, h s⟫ :=
    ((innerSL ℂ y).intervalIntegral_comp_comm (hh.intervalIntegrable 0 t)).symm
  rw [duhamelCos, duhamelSin, hinner _ hc₃, hinner _ hc₁, hinner _ hc₂,
    ← intervalIntegral.integral_sub ((continuous_const.inner hc₁).intervalIntegrable 0 t)
      ((continuous_const.inner hc₂).intervalIntegrable 0 t)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← inner_waveCosPropagator_apply, waveCosPropagator_sub_apply hφψ, inner_sub_left,
    inner_waveCosPropagator_apply, inner_waveSinPropagator_apply]

/-- **The weak velocity of the solution of the wave equation.** For a test function `φ ∈ L²` with
`Δφ = ψ ∈ L²` and continuous forcing `G`, the pairing `t ↦ ⟪φ, u(t)⟫` of the solution
`u(t) = cos (tD) f + D⁻¹ sin (tD) g + ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds` is differentiable, with
derivative `⟪ψ, D⁻¹ sin (tD) f⟫ + ⟪φ, cos (tD) g + ∫₀ᵗ cos ((t - s)D) G(s) ds⟫`. Formally this
pairs `φ` with the velocity `D⁻¹ sin (tD) Δf + cos (tD) g + ∫₀ᵗ cos ((t - s)D) G(s) ds`; as `Δf`
need not lie in `L²`, its first term is not an application of the `L²` operator
`TauCeti.waveSinPropagator`, and is interpreted by moving the Laplacian onto the test function. -/
theorem hasDerivAt_inner_waveDuhamelSolution (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F)))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫)
      (⟪ψ, waveSinPropagator F t f⟫ +
        ⟪φ, waveCosPropagator F t g + ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)⟫)
      t := by
  -- Move the propagators onto `φ`, so that only `φ` and `ψ` are differentiated in time.
  have hfun : (fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫) = fun t ↦
      ⟪waveCosPropagator F t φ, f⟫ + ⟪φ, waveSinPropagator F t g⟫ +
        (⟪waveSinPropagator F t φ, duhamelCos G t⟫ -
          ⟪waveCosPropagator F t φ, duhamelSin G t⟫) := by
    ext t
    rw [waveDuhamelSolution_def, integral_waveSinPropagator_sub_apply hG]
    simp only [inner_add_right, inner_sub_right, inner_waveSinPropagator_apply,
      inner_waveCosPropagator_apply]
  rw [hfun, inner_add_right, inner_integral_waveCosPropagator_sub_apply hφψ hG]
  have h₁ := (hasDerivAt_waveCosPropagator_apply hφψ t).inner ℂ (hasDerivAt_const t f)
  have h₂ := (hasDerivAt_const t φ).inner ℂ (hasDerivAt_waveSinPropagator_apply g t)
  have h₃ := (hasDerivAt_waveSinPropagator_apply φ t).inner ℂ (hasDerivAt_duhamelCos hG t)
  have h₄ := (hasDerivAt_waveCosPropagator_apply hφψ t).inner ℂ (hasDerivAt_duhamelSin hG t)
  have hcomm (x : Lp F 2 (volume : Measure E)) :
      waveSinPropagator F t (waveCosPropagator F t x) =
        waveCosPropagator F t (waveSinPropagator F t x) := by
    rw [waveSinPropagator_def]
    exact fourierMultiplierCLM_waveCosPropagator_apply t _ x
  convert (h₁.add h₂).add (h₃.sub h₄) using 1
  simp only [inner_zero_left, inner_zero_right, inner_waveSinPropagator_apply,
    inner_waveCosPropagator_apply, hcomm]
  ring

/-- For continuous forcing `G`, the weak velocity of `hasDerivAt_inner_waveDuhamelSolution` has
derivative `⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫`. -/
private theorem hasDerivAt_inner_waveDuhamelVelocity
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E))
    (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun t ↦ ⟪ψ, waveSinPropagator F t f⟫ +
        ⟪φ, waveCosPropagator F t g + ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)⟫)
      (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) t := by
  have hfun : (fun t ↦ ⟪ψ, waveSinPropagator F t f⟫ +
      ⟪φ, waveCosPropagator F t g + ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)⟫) =
      fun t ↦ ⟪ψ, waveSinPropagator F t f⟫ + ⟪waveCosPropagator F t φ, g⟫ +
        (⟪waveCosPropagator F t φ, duhamelCos G t⟫ -
          ⟪waveSinPropagator F t ψ, duhamelSin G t⟫) := by
    ext t
    rw [inner_add_right, inner_integral_waveCosPropagator_sub_apply hφψ hG,
      ← inner_waveCosPropagator_apply, add_assoc]
  -- `cos² (tD) + sin² (tD) = 1`, against `φ`.
  have hφ : ⟪φ, G t⟫ = ⟪φ, waveCosPropagator F t (waveCosPropagator F t (G t))⟫ -
      ⟪ψ, waveSinPropagator F t (waveSinPropagator F t (G t))⟫ := by
    conv_lhs => rw [show φ = waveCosPropagator F (t - t) φ by simp,
      waveCosPropagator_sub_apply hφψ]
    simp only [inner_sub_left, inner_waveCosPropagator_apply, inner_waveSinPropagator_apply]
  rw [hfun, waveDuhamelSolution_def, integral_waveSinPropagator_sub_apply hG]
  have h₁ := (hasDerivAt_const t ψ).inner ℂ (hasDerivAt_waveSinPropagator_apply f t)
  have h₂ := (hasDerivAt_waveCosPropagator_apply hφψ t).inner ℂ (hasDerivAt_const t g)
  have h₃ := (hasDerivAt_waveCosPropagator_apply hφψ t).inner ℂ (hasDerivAt_duhamelCos hG t)
  have h₄ := (hasDerivAt_waveSinPropagator_apply ψ t).inner ℂ (hasDerivAt_duhamelSin hG t)
  convert (h₁.add h₂).add (h₃.sub h₄) using 1
  simp only [inner_add_right, inner_sub_right, inner_zero_left, inner_zero_right,
    inner_waveSinPropagator_apply, inner_waveCosPropagator_apply]
  linear_combination hφ

/-- **The weak wave equation.** For a test function `φ ∈ L²` with `Δφ = ψ ∈ L²` and continuous
forcing `G`, the derivative of `t ↦ ⟪φ, u(t)⟫` is itself differentiable, with derivative
`⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫`: the solution satisfies `∂ₜ²u = Δu + G` against `φ`. -/
theorem hasDerivAt_deriv_inner_waveDuhamelSolution (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F)))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (deriv fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫)
      (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) t := by
  rw [funext fun t ↦ (hasDerivAt_inner_waveDuhamelSolution hφψ f g hG t).deriv]
  exact hasDerivAt_inner_waveDuhamelVelocity hφψ f g hG t

/-- **The weak initial velocity.** For a test function `φ ∈ L²` with `Δφ = ψ ∈ L²` and continuous
forcing `G`, the pairing `t ↦ ⟪φ, u(t)⟫` has derivative `⟪φ, g⟫` at `t = 0`. -/
theorem hasDerivAt_inner_waveDuhamelSolution_zero (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F)))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) :
    HasDerivAt (fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫) ⟪φ, g⟫ 0 := by
  simpa using hasDerivAt_inner_waveDuhamelSolution hφψ f g hG 0

/-- **The wave equation in the sense of distributions.** For every Schwartz function `φ` and
continuous forcing `G`, the derivative of `t ↦ ⟪φ, u(t)⟫` has derivative
`⟪Δφ, u(t)⟫ + ⟪φ, G(t)⟫`. -/
theorem hasDerivAt_deriv_inner_toLp_waveDuhamelSolution (φ : 𝓢(E, F))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (deriv fun t ↦ ⟪φ.toLp 2, waveDuhamelSolution F f g G t⟫)
      (⟪(Δ φ).toLp 2, waveDuhamelSolution F f g G t⟫ + ⟪φ.toLp 2, G t⟫) t :=
  hasDerivAt_deriv_inner_waveDuhamelSolution (by simp) f g hG t

/-- **Duhamel's formula is a weak solution** of the wave equation `∂ₜ²u - Δu = G`, `u(0) = f`,
`∂ₜu(0) = g`, for continuous forcing `G`: for all `φ, ψ ∈ L²` with `Δφ = ψ` and every time `t`,

`⟪φ, u t⟫ = ⟪φ, f⟫ + t ⟪φ, g⟫ + ∫₀ᵗ (t - r) (⟪ψ, u r⟫ + ⟪φ, G r⟫) dr`. -/
theorem inner_waveDuhamelSolution (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F)))
    (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) (t : ℝ) :
    ⟪φ, waveDuhamelSolution F f g G t⟫ = ⟪φ, f⟫ + t • ⟪φ, g⟫ +
      ∫ r in (0 : ℝ)..t, (t - r) • (⟪ψ, waveDuhamelSolution F f g G r⟫ + ⟪φ, G r⟫) := by
  have hc : Continuous fun r ↦ ⟪ψ, waveDuhamelSolution F f g G r⟫ + ⟪φ, G r⟫ :=
    (continuous_const.inner (continuous_waveDuhamelSolution f g hG)).add
      (continuous_const.inner hG)
  rw [intervalIntegral.eq_add_sub_smul_add_integral_sub_smul
    (fun τ _ ↦ (hasDerivAt_inner_waveDuhamelSolution hφψ f g hG τ).differentiableAt.hasDerivAt)
    (fun τ _ ↦ hasDerivAt_deriv_inner_waveDuhamelSolution hφψ f g hG τ) hc.continuousOn,
    (hasDerivAt_inner_waveDuhamelSolution_zero hφψ f g hG).deriv, waveDuhamelSolution_zero,
    sub_zero]

/-- **The wave equation in the sense of distributions, integrated in time.** Duhamel's formula
satisfies the weak formulation against every Schwartz function `φ`:
`⟪φ, u t⟫ = ⟪φ, f⟫ + t ⟪φ, g⟫ + ∫₀ᵗ (t - r) (⟪Δφ, u r⟫ + ⟪φ, G r⟫) dr`. -/
theorem inner_toLp_waveDuhamelSolution (φ : 𝓢(E, F)) (f g : Lp F 2 (volume : Measure E))
    (hG : Continuous G) (t : ℝ) :
    ⟪φ.toLp 2, waveDuhamelSolution F f g G t⟫ = ⟪φ.toLp 2, f⟫ + t • ⟪φ.toLp 2, g⟫ +
      ∫ r in (0 : ℝ)..t,
        (t - r) • (⟪(Δ φ).toLp 2, waveDuhamelSolution F f g G r⟫ + ⟪φ.toLp 2, G r⟫) :=
  inner_waveDuhamelSolution (by simp) f g hG t

/-- **The wave equation tested in space and time.** For a test function `φ ∈ L²` with
`Δφ = ψ ∈ L²`, continuous forcing `G` and a compactly supported `C²` function `θ` of time, the
solution `u(t) = cos (tD) f + D⁻¹ sin (tD) g + ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds` satisfies

`∫ θ''(t) ⟪φ, u(t)⟫ dt = ∫ θ(t) (⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫) dt`,

that is `∂ₜ²u - Δu = G` tested against `θ(t) φ(x)`. -/
theorem integral_deriv_deriv_mul_inner_waveDuhamelSolution
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E))
    (hG : Continuous G) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      ∫ t, θ t * (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) := by
  set a : ℝ → ℂ := fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫
  have ha (t : ℝ) : HasDerivAt a (deriv a t) t :=
    (hasDerivAt_inner_waveDuhamelSolution hφψ f g hG t).differentiableAt.hasDerivAt
  have ha' (t : ℝ) := hasDerivAt_deriv_inner_waveDuhamelSolution hφψ f g hG t
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  have hθ'' (t : ℝ) : HasDerivAt (deriv θ) (deriv (deriv θ) t) t :=
    (hθ'.differentiable one_ne_zero t).hasDerivAt
  have hθ₀ (t : ℝ) : HasDerivAt θ (deriv θ t) t := (hθ.differentiable (by norm_num) t).hasDerivAt
  have hint {v w : ℝ → ℂ} (hv : Continuous v) (hw : Continuous w) (hvc : HasCompactSupport v) :
      Integrable (v * w) := (hv.mul hw).integrable_of_hasCompactSupport hvc.mul_right
  have hca : Continuous a := continuous_iff_continuousAt.2 fun t ↦ (ha t).continuousAt
  have hca' : Continuous (deriv a) := continuous_iff_continuousAt.2 fun t ↦ (ha' t).continuousAt
  have hcb : Continuous fun t ↦ ⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫ :=
    (continuous_const.inner (continuous_waveDuhamelSolution f g hG)).add
      (continuous_const.inner hG)
  -- Integrate by parts twice: `∫ θ'' a = -∫ θ' a' = ∫ θ a''`.
  have h₁ := integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ ↦ hθ'' t) (fun t _ ↦ ha t)
    (hint hθ'.continuous hca' hθc.deriv) (hint (hθ'.continuous_deriv le_rfl) hca hθc.deriv.deriv)
    (hint hθ'.continuous hca hθc.deriv)
  have h₂ := integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ ↦ hθ₀ t) (fun t _ ↦ ha' t)
    (hint hθ.continuous hcb hθc) (hint hθ'.continuous hca' hθc.deriv)
    (hint hθ.continuous hca' hθc)
  rw [h₂, h₁, neg_neg]

/-- The solution depends Lipschitz continuously on the forcing: for forcings `G₁` and `G₂`
integrable between `0` and `t`, `‖u₁(t) - u₂(t)‖ ≤ |t| ∫_{Ι 0 t} ‖G₁(s) - G₂(s)‖ ds`. -/
theorem norm_waveDuhamelSolution_sub_waveDuhamelSolution_le (f g : Lp F 2 (volume : Measure E))
    {G₁ G₂ : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ} (hG₁ : IntervalIntegrable G₁ volume 0 t)
    (hG₂ : IntervalIntegrable G₂ volume 0 t) :
    ‖waveDuhamelSolution F f g G₁ t - waveDuhamelSolution F f g G₂ t‖ ≤
      |t| * ∫ s in Ι 0 t, ‖G₁ s - G₂ s‖ := by
  have h := waveDuhamelSolution_add (F := F) (G₁ := G₂) (G₂ := G₁ - G₂) f 0 g 0 hG₂
    (hG₁.sub hG₂)
  rw [add_zero, add_zero, show G₂ + (G₁ - G₂) = G₁ by abel] at h
  rw [h, add_sub_cancel_left]
  simpa using norm_waveDuhamelSolution_le_mul_setIntegral (F := F) (G := G₁ - G₂) 0 0
    (hG₁.sub hG₂)

/-- On `[a, b] ∋ 0`, the solution depends only on the forcing on `[a, b]`: it agrees with the
solution with the forcing `1_{[a, b]} G`. -/
theorem waveDuhamelSolution_indicator_Icc (f g : Lp F 2 (volume : Measure E)) {a b t : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (ht : t ∈ Set.Icc a b) :
    waveDuhamelSolution F f g ((Set.Icc a b).indicator G) t = waveDuhamelSolution F f g G t :=
  waveDuhamelSolution_congr f g fun _ hs ↦
    Set.indicator_of_mem (Set.uIcc_subset_Icc ⟨ha, hb⟩ ht hs) G

/-- On `[a, b] ∋ 0`, for forcing integrable on `[a, b]`, the solution is continuous on `[a, b]` with
values in `L²`. -/
theorem continuousOn_waveDuhamelSolution_of_integrableOn (f g : Lp F 2 (volume : Measure E))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hG : IntegrableOn G (Set.Icc a b)) :
    ContinuousOn (waveDuhamelSolution F f g G) (Set.Icc a b) := by
  -- On `[a, b]` the solution agrees with the one with the integrable forcing `H = 1_{[a, b]} G`,
  -- which near each time is a uniform limit of solutions with continuous forcings approximating
  -- `H` in `L¹`.
  set H := (Set.Icc a b).indicator G
  have hH : Integrable H := hG.integrable_indicator measurableSet_Icc
  refine ContinuousOn.congr (f := waveDuhamelSolution F f g H) (Continuous.continuousOn ?_)
    fun _ ht ↦ (waveDuhamelSolution_indicator_Icc f g ha hb ht).symm
  refine continuous_of_locally_uniform_approx_of_continuousAt fun x u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  have hx : 0 < |x| + 2 := by positivity
  obtain ⟨K, -, hHK, hKc, hK⟩ := hH.exists_hasCompactSupport_integral_sub_le (div_pos hε hx)
  refine ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    waveDuhamelSolution F f g K, (continuous_waveDuhamelSolution f g hKc).continuousAt,
    fun y hy ↦ hεu ?_⟩
  have hy : |y| < |x| + 2 :=
    abs_lt.2 ⟨by linarith [neg_abs_le x, hy.1], by linarith [le_abs_self x, hy.2]⟩
  rw [dist_eq_norm]
  calc ‖waveDuhamelSolution F f g H y - waveDuhamelSolution F f g K y‖
      ≤ |y| * ∫ s in Ι 0 y, ‖H s - K s‖ :=
        norm_waveDuhamelSolution_sub_waveDuhamelSolution_le f g hH.intervalIntegrable
          hK.intervalIntegrable
    _ ≤ |y| * (ε / (|x| + 2)) := by
        gcongr
        exact (setIntegral_le_integral (hH.sub hK).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans hHK
    _ < (|x| + 2) * (ε / (|x| + 2)) := mul_lt_mul_of_pos_right hy (div_pos hε hx)
    _ = ε := by field_simp

/-- For locally integrable forcing, the solution is continuous in time with values in `L²`. -/
theorem continuous_waveDuhamelSolution_of_locallyIntegrable (f g : Lp F 2 (volume : Measure E))
    (hG : LocallyIntegrable G) : Continuous (waveDuhamelSolution F f g G) := by
  -- Near each time `x` the solution is continuous on `[-(|x| + 1), |x| + 1]`, where the forcing
  -- is integrable.
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hx : 0 ≤ |x| + 1 := by positivity
  refine (continuousOn_waveDuhamelSolution_of_integrableOn f g (neg_nonpos.2 hx) hx
    (hG.integrableOn_isCompact isCompact_Icc)).continuousAt (Icc_mem_nhds ?_ ?_)
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]

/-- If continuous forcings `Kₙ` converge to an integrable forcing `G` in `L¹`, the solutions
tested against `w(t) χ` converge, for every continuous compactly supported `w`. -/
private theorem tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto
    (f g χ : Lp F 2 (volume : Measure E)) {K : ℕ → ℝ → Lp F 2 (volume : Measure E)}
    (hKc : ∀ n, Continuous (K n)) (hK : ∀ n, Integrable (K n)) (hG : Integrable G)
    (hKG : Tendsto (fun n ↦ ∫ s, ‖K n s - G s‖) atTop (𝓝 0)) {w : ℝ → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) :
    Tendsto (fun n ↦ ∫ t, w t * ⟪χ, waveDuhamelSolution F f g (K n) t⟫) atTop
      (𝓝 (∫ t, w t * ⟪χ, waveDuhamelSolution F f g G t⟫)) := by
  have hle {k : ℝ → Lp F 2 (volume : Measure E)} (hk : Integrable k) (t : ℝ) :
      ∫ s in Ι 0 t, ‖k s‖ ≤ ∫ s, ‖k s‖ :=
    setIntegral_le_integral hk.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
  -- At time `t` the solutions are at distance at most `|t| ∫ ‖Kₙ - G‖` from the limit.
  have hdist (n : ℕ) (t : ℝ) :
      ‖waveDuhamelSolution F f g (K n) t - waveDuhamelSolution F f g G t‖ ≤
        |t| * ∫ s, ‖K n s - G s‖ :=
    (norm_waveDuhamelSolution_sub_waveDuhamelSolution_le f g (hK n).intervalIntegrable
      hG.intervalIntegrable).trans
        (mul_le_mul_of_nonneg_left (hle ((hK n).sub hG) t) (abs_nonneg t))
  have hu (t : ℝ) : ‖waveDuhamelSolution F f g G t‖ ≤ ‖f‖ + |t| * ‖g‖ + |t| * ∫ s, ‖G s‖ :=
    (norm_waveDuhamelSolution_le_mul_setIntegral f g hG.intervalIntegrable).trans
      (by linarith [mul_le_mul_of_nonneg_left (hle hG t) (abs_nonneg t)])
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ‖w t‖ * (‖χ‖ * (‖f‖ + |t| * ‖g‖ + |t| * ((∫ s, ‖G s‖) + 1))))
    (Eventually.of_forall fun n ↦ (hw.mul (continuous_const.inner
      (continuous_waveDuhamelSolution f g (hKc n)))).aestronglyMeasurable) ?_
    ((by fun_prop : Continuous fun t ↦ ‖w t‖ *
      (‖χ‖ * (‖f‖ + |t| * ‖g‖ + |t| * ((∫ s, ‖G s‖) + 1)))).integrable_of_hasCompactSupport
        hwc.norm.mul_right) (Eventually.of_forall fun t ↦ ?_)
  · -- Once `∫ ‖Kₙ - G‖ ≤ 1`, the solutions are bounded by `‖u(t)‖ + |t|`.
    filter_upwards [hKG.eventually (eventually_le_nhds zero_lt_one)] with n hn
    refine Eventually.of_forall fun t ↦ ?_
    rw [norm_mul]
    gcongr
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left hn (abs_nonneg t)
    linarith [norm_le_insert' (waveDuhamelSolution F f g (K n) t)
      (waveDuhamelSolution F f g G t), hdist n t, hu t]
  · refine (tendsto_const_nhds.inner (tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (hdist · t) ?_))).const_mul (w t)
    simpa using hKG.const_mul |t|

/-- `TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution` for forcing integrable on `ℝ`. -/
private theorem integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrable
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E))
    (hG : Integrable G) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g G t⟫) + ∫ t, θ t * ⟪φ, G t⟫ := by
  -- Approximate `G` in `L¹` by continuous forcings `K n`, for which the identity holds.
  choose K _ hKG hKc hK using fun n : ℕ ↦
    hG.exists_hasCompactSupport_integral_sub_le (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  have hKG' : Tendsto (fun n ↦ ∫ s, ‖K n s - G s‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (integral_congr_ae (Eventually.of_forall fun s ↦
        norm_sub_rev (K n s) (G s))).trans_le (hKG n)) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hint {k : ℝ → Lp F 2 (volume : Measure E)} (hk : Integrable k) :
      Integrable fun t ↦ θ t * ⟪φ, k t⟫ :=
    (hk.const_inner φ).bdd_mul hθ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  -- The forcing term converges, since `θ` is bounded.
  have hforce : Tendsto (fun n ↦ ∫ t, θ t * ⟪φ, K n t⟫) atTop (𝓝 (∫ t, θ t * ⟪φ, G t⟫)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ C * ‖φ‖ * ∫ s, ‖K n s - G s‖) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using hKG'.const_mul (C * ‖φ‖))
    rw [← integral_sub (hint (hK n)) (hint hG)]
    calc ‖∫ t, (θ t * ⟪φ, K n t⟫ - θ t * ⟪φ, G t⟫)‖
        ≤ ∫ t, C * ‖φ‖ * ‖K n t - G t‖ := by
          refine norm_integral_le_of_norm_le (((hK n).sub hG).norm.const_mul _)
            (Eventually.of_forall fun t ↦ ?_)
          rw [← mul_sub, ← inner_sub_right, norm_mul, mul_assoc]
          exact mul_le_mul (hC t) (norm_inner_le_norm _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (hC t))
      _ = C * ‖φ‖ * ∫ t, ‖K n t - G t‖ := integral_const_mul _ _
  have hn (n : ℕ) : ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g (K n) t⟫ =
      (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g (K n) t⟫) + ∫ t, θ t * ⟪φ, K n t⟫ := by
    have h₁ : Integrable fun t ↦ θ t * ⟪ψ, waveDuhamelSolution F f g (K n) t⟫ :=
      (hθ.continuous.mul (continuous_const.inner
        (continuous_waveDuhamelSolution f g (hKc n)))).integrable_of_hasCompactSupport
          hθc.mul_right
    rw [integral_deriv_deriv_mul_inner_waveDuhamelSolution hφψ f g (hKc n) hθ hθc,
      ← integral_add h₁ (hint (hK n))]
    simp only [mul_add]
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  exact tendsto_nhds_unique
    ((tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto f g φ hKc hK hG hKG'
      (hθ'.continuous_deriv le_rfl) hθc.deriv.deriv).congr hn)
    ((tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto f g ψ hKc hK hG hKG'
      hθ.continuous hθc).add hforce)

/-- A function of time with support in `s` vanishes outside `s`, and so does its second
derivative. -/
private theorem eq_zero_and_deriv_deriv_eq_zero_of_tsupport_subset {θ : ℝ → ℂ} {s : Set ℝ}
    (hθs : tsupport θ ⊆ s) : (∀ t ∉ s, θ t = 0) ∧ ∀ t ∉ s, deriv (deriv θ) t = 0 :=
  ⟨fun _ ht ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ht (hθs h),
    fun _ ht ↦ image_eq_zero_of_notMem_tsupport fun h ↦
      ht (hθs (tsupport_deriv_subset (tsupport_deriv_subset h)))⟩

/-- **The wave equation tested in space and time, for integrable forcing.** Let `a ≤ 0 ≤ b`, let
the forcing `G` be integrable on `[a, b]`, and let `θ` be a `C²` function of time vanishing
outside `[a, b]`. For a test function `φ ∈ L²` with `Δφ = ψ ∈ L²`, the solution
`u(t) = cos (tD) f + D⁻¹ sin (tD) g + ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds` satisfies

`∫ θ''(t) ⟪φ, u(t)⟫ dt = ∫ θ(t) ⟪ψ, u(t)⟫ dt + ∫ θ(t) ⟪φ, G(t)⟫ dt`,

that is `∂ₜ²u - Δu = G` tested against `θ(t) φ(x)`. For continuous forcing and every compactly
supported `θ` this is `TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution`. -/
theorem integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrableOn
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E)) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hG : IntegrableOn G (Set.Icc a b)) {θ : ℝ → ℂ}
    (hθ : ContDiff ℝ 2 θ) (hθab : tsupport θ ⊆ Set.Icc a b) :
    ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g G t⟫) + ∫ t, θ t * ⟪φ, G t⟫ := by
  -- Only the values of `G` on `[a, b]` enter, so `G` may be replaced by `H = 1_{[a, b]} G`.
  set H := (Set.Icc a b).indicator G
  have huH {t : ℝ} (ht : t ∈ Set.Icc a b) :
      waveDuhamelSolution F f g G t = waveDuhamelSolution F f g H t :=
    (waveDuhamelSolution_indicator_Icc f g ha hb ht).symm
  obtain ⟨hθ0, hθ''0⟩ := eq_zero_and_deriv_deriv_eq_zero_of_tsupport_subset hθab
  have key {w X Y : ℝ → ℂ} (hw : ∀ t ∉ Set.Icc a b, w t = 0)
      (hXY : ∀ t ∈ Set.Icc a b, X t = Y t) : ∫ t, w t * X t = ∫ t, w t * Y t := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc a b
    · simp only [hXY t ht]
    · simp only [hw t ht, zero_mul]
  calc ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫
      = ∫ t, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g H t⟫ :=
        key hθ''0 fun t ht ↦ by rw [huH ht]
    _ = (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g H t⟫) + ∫ t, θ t * ⟪φ, H t⟫ :=
        integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrable hφψ f g
          (hG.integrable_indicator measurableSet_Icc) hθ
          (isCompact_Icc.of_isClosed_subset (isClosed_tsupport θ) hθab)
    _ = (∫ t, θ t * ⟪ψ, waveDuhamelSolution F f g G t⟫) + ∫ t, θ t * ⟪φ, G t⟫ := by
        congr 1
        · exact key hθ0 fun t ht ↦ by rw [huH ht]
        · exact key hθ0 fun t ht ↦ by rw [show H t = G t from Set.indicator_of_mem ht G]

/-- On `[0, T]`, for forcings `G` and `K` integrable on `[0, T]`, the solutions with the same data
differ by at most `T ∫₀ᵀ ‖G(s) - K(s)‖ ds`. -/
private theorem norm_waveDuhamelSolution_sub_waveDuhamelSolution_le_of_integrableOn
    (f g : Lp F 2 (volume : Measure E)) {K : ℝ → Lp F 2 (volume : Measure E)} {T t : ℝ}
    (hG : IntegrableOn G (Set.Icc 0 T)) (hK : IntegrableOn K (Set.Icc 0 T))
    (ht : t ∈ Set.Icc 0 T) :
    ‖waveDuhamelSolution F f g G t - waveDuhamelSolution F f g K t‖ ≤
      T * ∫ s in Set.Icc 0 T, ‖G s - K s‖ := by
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  refine (norm_waveDuhamelSolution_sub_waveDuhamelSolution_le f g
    (hG.mono_set hsub).intervalIntegrable (hK.mono_set hsub).intervalIntegrable).trans ?_
  rw [abs_of_nonneg ht.1]
  exact mul_le_mul ht.2 (setIntegral_mono_set (hG.sub hK).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun x hx ↦ (Set.uIoc_subset_uIcc.trans hsub) hx))
    (integral_nonneg fun _ ↦ norm_nonneg _) (ht.1.trans ht.2)

/-- On `[a, b] ∋ 0`, for forcing `K` integrable on `[a, b]` and `w` continuous on `[a, b]`, the
function `t ↦ w(t) ⟪χ, u(t)⟫` is integrable on `[a, b]`. -/
private theorem integrableOn_mul_inner_waveDuhamelSolution (f g : Lp F 2 (volume : Measure E))
    {K : ℝ → Lp F 2 (volume : Measure E)} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hK : IntegrableOn K (Set.Icc a b)) {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc a b))
    (χ : Lp F 2 (volume : Measure E)) :
    IntegrableOn (fun t ↦ w t * ⟪χ, waveDuhamelSolution F f g K t⟫) (Set.Icc a b) :=
  (hw.mul (continuousOn_const.inner
    (continuousOn_waveDuhamelSolution_of_integrableOn f g ha hb hK))).integrableOn_Icc

/-- For forcing `K` integrable on `[0, T]` and `w` continuous on `[0, T]`, the right-hand side of
the weak formulation splits as `∫₀ᵀ w (⟪ξ, u⟫ + ⟪χ, K⟫) = ∫₀ᵀ w ⟪ξ, u⟫ + ∫₀ᵀ w ⟪χ, K⟫`. -/
private theorem setIntegral_mul_inner_waveDuhamelSolution_add_inner
    (f g : Lp F 2 (volume : Measure E)) {K : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hT : 0 ≤ T) (hK : IntegrableOn K (Set.Icc 0 T)) {w : ℝ → ℂ}
    (hw : ContinuousOn w (Set.Icc 0 T)) (ξ χ : Lp F 2 (volume : Measure E)) :
    ∫ t in Set.Icc 0 T, w t * (⟪ξ, waveDuhamelSolution F f g K t⟫ + ⟪χ, K t⟫) =
      (∫ t in Set.Icc 0 T, w t * ⟪ξ, waveDuhamelSolution F f g K t⟫) +
        ∫ t in Set.Icc 0 T, w t * ⟪χ, K t⟫ := by
  simp_rw [mul_add]
  exact integral_add (integrableOn_mul_inner_waveDuhamelSolution f g le_rfl hT hK hw ξ)
    (IntegrableOn.continuousOn_mul hw (hK.const_inner χ) isCompact_Icc)

/-- The wave equation for continuous forcing, tested against `θ(t) φ(x)` on `[0, T]` for a `C²`
function `θ` vanishing with its derivative at `T`, by integrating by parts twice on `[0, T]`. -/
private theorem setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution_of_continuous
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E))
    (hG : Continuous G) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) {T : ℝ} (hT : 0 ≤ T) (hθT : θ T = 0)
    (hθ'T : deriv θ T = 0) :
    ∫ t in Set.Icc 0 T, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      θ 0 * ⟪φ, g⟫ - deriv θ 0 * ⟪φ, f⟫ +
        ∫ t in Set.Icc 0 T, θ t * (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) := by
  set a : ℝ → ℂ := fun t ↦ ⟪φ, waveDuhamelSolution F f g G t⟫
  have ha (t : ℝ) : HasDerivAt a (deriv a t) t :=
    (hasDerivAt_inner_waveDuhamelSolution hφψ f g hG t).differentiableAt.hasDerivAt
  have ha' (t : ℝ) := hasDerivAt_deriv_inner_waveDuhamelSolution hφψ f g hG t
  have ha₀ : deriv a 0 = ⟪φ, g⟫ := (hasDerivAt_inner_waveDuhamelSolution_zero hφψ f g hG).deriv
  have ha0 : a 0 = ⟪φ, f⟫ := by simp [a]
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  have hθ'' (t : ℝ) : HasDerivAt (deriv θ) (deriv (deriv θ) t) t :=
    (hθ'.differentiable one_ne_zero t).hasDerivAt
  have hθ₀ (t : ℝ) : HasDerivAt θ (deriv θ t) t := (hθ.differentiable (by norm_num) t).hasDerivAt
  have hca' : Continuous (deriv a) := continuous_iff_continuousAt.2 fun t ↦ (ha' t).continuousAt
  have hcb : Continuous fun t ↦ ⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫ :=
    (continuous_const.inner (continuous_waveDuhamelSolution f g hG)).add
      (continuous_const.inner hG)
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  -- Integrate by parts twice: `∫₀ᵀ θ'' a = -θ'(0) a(0) - ∫₀ᵀ θ' a'` and
  -- `∫₀ᵀ θ' a' = -θ(0) a'(0) - ∫₀ᵀ θ a''`, the boundary terms at `T` vanishing.
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
    (fun t _ ↦ hθ'' t) (fun t _ ↦ ha t)
    ((hθ'.continuous_deriv le_rfl).intervalIntegrable _ _) (hca'.intervalIntegrable _ _)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
    (fun t _ ↦ hθ₀ t) (fun t _ ↦ ha' t) (hθ'.continuous.intervalIntegrable _ _)
    (hcb.intervalIntegrable _ _)
  rw [hθ'T, zero_mul, zero_sub, ha0] at h₁
  rw [hθT, zero_mul, zero_sub, ha₀] at h₂
  linear_combination h₁ - h₂

/-- For forcings `G` and `K` integrable on `[0, T]` and a continuous function `w` bounded by `M` on
`[0, T]`, the pairings `∫₀ᵀ w(t) ⟪χ, u(t)⟫ dt` of the two solutions with the same data differ by at
most `M ‖χ‖ T² ∫₀ᵀ ‖G(s) - K(s)‖ ds`. -/
private theorem norm_setIntegral_mul_inner_waveDuhamelSolution_sub_le
    (f g : Lp F 2 (volume : Measure E)) {K : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hT : 0 ≤ T) (hG : IntegrableOn G (Set.Icc 0 T)) (hK : IntegrableOn K (Set.Icc 0 T))
    {w : ℝ → ℂ} (hw : Continuous w) {M : ℝ} (hM : ∀ t ∈ Set.Icc 0 T, ‖w t‖ ≤ M)
    (χ : Lp F 2 (volume : Measure E)) :
    ‖(∫ t in Set.Icc 0 T, w t * ⟪χ, waveDuhamelSolution F f g G t⟫) -
        ∫ t in Set.Icc 0 T, w t * ⟪χ, waveDuhamelSolution F f g K t⟫‖ ≤
      M * ‖χ‖ * T * (∫ s in Set.Icc 0 T, ‖G s - K s‖) * T := by
  rw [← integral_sub
    (integrableOn_mul_inner_waveDuhamelSolution f g le_rfl hT hG hw.continuousOn χ)
    (integrableOn_mul_inner_waveDuhamelSolution f g le_rfl hT hK hw.continuousOn χ)]
  simp_rw [← mul_sub, ← inner_sub_right]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := M * (‖χ‖ * (T * ∫ s in Set.Icc 0 T, ‖G s - K s‖))) measure_Icc_lt_top
    fun t ht ↦ ?_).trans (le_of_eq (by rw [Real.volume_real_Icc_of_le hT, sub_zero]; ring))
  rw [norm_mul]
  exact mul_le_mul (hM t ht) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_waveDuhamelSolution_sub_waveDuhamelSolution_le_of_integrableOn f g hG hK ht)
    (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans (hM t ht))

/-- For forcings `G` and `K` integrable on `[0, T]` and a continuous function `w` bounded by `M ≥ 0`
on `[0, T]`, the right-hand sides `∫₀ᵀ w(t) (⟪χ, u(t)⟫ + ⟪φ, G(t)⟫) dt` of the weak formulation for
the two solutions with the same data differ by at most
`(M ‖χ‖ T² + M ‖φ‖) ∫₀ᵀ ‖G(s) - K(s)‖ ds`. -/
private theorem norm_setIntegral_mul_inner_add_setIntegral_mul_inner_sub_le
    (f g : Lp F 2 (volume : Measure E)) {K : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hT : 0 ≤ T) (hG : IntegrableOn G (Set.Icc 0 T)) (hK : IntegrableOn K (Set.Icc 0 T))
    {w : ℝ → ℂ} (hw : Continuous w) {M : ℝ} (hM : ∀ t ∈ Set.Icc 0 T, ‖w t‖ ≤ M) (hM0 : 0 ≤ M)
    (χ : Lp F 2 (volume : Measure E)) :
    ‖((∫ t in Set.Icc 0 T, w t * ⟪χ, waveDuhamelSolution F f g G t⟫) +
          ∫ t in Set.Icc 0 T, w t * ⟪φ, G t⟫) -
        ((∫ t in Set.Icc 0 T, w t * ⟪χ, waveDuhamelSolution F f g K t⟫) +
          ∫ t in Set.Icc 0 T, w t * ⟪φ, K t⟫)‖ ≤
      (M * ‖χ‖ * T * T + M * ‖φ‖) * ∫ s in Set.Icc 0 T, ‖G s - K s‖ := by
  -- The forcing terms differ by at most `M ‖φ‖ ∫₀ᵀ ‖G - K‖`.
  have hf : ‖(∫ t in Set.Icc 0 T, w t * ⟪φ, G t⟫) - ∫ t in Set.Icc 0 T, w t * ⟪φ, K t⟫‖ ≤
      M * ‖φ‖ * ∫ s in Set.Icc 0 T, ‖G s - K s‖ := by
    rw [← integral_sub
      (IntegrableOn.continuousOn_mul hw.continuousOn (hG.const_inner φ) isCompact_Icc)
      (IntegrableOn.continuousOn_mul hw.continuousOn (hK.const_inner φ) isCompact_Icc)]
    simp_rw [← mul_sub, ← inner_sub_right]
    refine (norm_integral_le_of_norm_le (((hG.sub hK).norm.const_mul (M * ‖φ‖)))
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)).trans
        (le_of_eq (by simp only [integral_const_mul, Pi.sub_apply]))
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hM t ht) (norm_inner_le_norm _ _) (norm_nonneg _) hM0
  rw [add_sub_add_comm]
  refine ((norm_add_le _ _).trans (add_le_add
    (norm_setIntegral_mul_inner_waveDuhamelSolution_sub_le f g hT hG hK hw hM χ) hf)).trans
      (le_of_eq (by ring))

/-- **The weak formulation of the Cauchy problem on `[0, T]`.** Let `T ≥ 0`, let `G` be integrable
on `[0, T]`, let `φ ∈ L²` have `Δφ = ψ ∈ L²`, and let `θ` be a `C²` function of time vanishing with
its derivative at `T`. Then the solution
`u(t) = cos (tD) f + D⁻¹ sin (tD) g + ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds` satisfies

`∫₀ᵀ θ''(t) ⟪φ, u(t)⟫ dt = θ(0) ⟪φ, g⟫ - θ'(0) ⟪φ, f⟫ + ∫₀ᵀ θ(t) (⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫) dt`.

This is `∂ₜ²u - Δu = G` on `(0, T)` tested against `θ(t) φ(x)`, together with the initial
conditions `u(0) = f` and `∂ₜu(0) = g`, which give the boundary terms at `t = 0`. -/
theorem setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (f g : Lp F 2 (volume : Measure E)) {T : ℝ}
    (hT : 0 ≤ T) (hG : IntegrableOn G (Set.Icc 0 T)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ)
    (hθT : θ T = 0) (hθ'T : deriv θ T = 0) :
    ∫ t in Set.Icc 0 T, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫ =
      θ 0 * ⟪φ, g⟫ - deriv θ 0 * ⟪φ, f⟫ +
        ∫ t in Set.Icc 0 T, θ t * (⟪ψ, waveDuhamelSolution F f g G t⟫ + ⟪φ, G t⟫) := by
  have hθ'' : Continuous (deriv (deriv θ)) := (hθ.deriv' (n := 1)).continuous_deriv le_rfl
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hθ''.continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hθ.continuous.continuousOn
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT⟩)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT⟩)
  rw [setIntegral_mul_inner_waveDuhamelSolution_add_inner f g hT hG hθ.continuous.continuousOn]
  set C := M₂ * ‖φ‖ * T * T + (M₀ * ‖ψ‖ * T * T + M₀ * ‖φ‖)
  -- Both sides are Lipschitz in the forcing in `L¹(0, T; L²)`, and the identity holds for the
  -- continuous forcings, which are dense there.
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨H, hHc, hHi, hHG⟩ :=
    hG.exists_continuous_setIntegral_norm_sub_le measure_Icc_lt_top.ne (ε := ε / (C + 1))
      (by positivity)
  have hH := setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution_of_continuous hφψ f g hHc hθ hT
    hθT hθ'T
  rw [setIntegral_mul_inner_waveDuhamelSolution_add_inner f g hT hHi hθ.continuous.continuousOn]
    at hH
  rw [dist_eq_norm]
  calc _ = ‖((∫ t in Set.Icc 0 T, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g G t⟫) -
          ∫ t in Set.Icc 0 T, deriv (deriv θ) t * ⟪φ, waveDuhamelSolution F f g H t⟫) -
        (((∫ t in Set.Icc 0 T, θ t * ⟪ψ, waveDuhamelSolution F f g G t⟫) +
            ∫ t in Set.Icc 0 T, θ t * ⟪φ, G t⟫) -
          ((∫ t in Set.Icc 0 T, θ t * ⟪ψ, waveDuhamelSolution F f g H t⟫) +
            ∫ t in Set.Icc 0 T, θ t * ⟪φ, H t⟫))‖ := by
        congr 1
        linear_combination hH
    _ ≤ C * ∫ s in Set.Icc 0 T, ‖G s - H s‖ :=
        ((norm_sub_le _ _).trans (add_le_add
          (norm_setIntegral_mul_inner_waveDuhamelSolution_sub_le f g hT hG hHi hθ'' hM₂ φ)
          (norm_setIntegral_mul_inner_add_setIntegral_mul_inner_sub_le f g hT hG hHi
            hθ.continuous hM₀ hM₀0 ψ))).trans (le_of_eq (by ring))
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hHG (by positivity)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- The distributional Laplacian of a Schwartz function in `L²` is the Laplacian in `L²`. -/
private theorem laplacian_toLp_eq_toLp_laplacian (χ : 𝓢(E, F)) :
    Δ ((χ.toLp 2 : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      (((Δ χ).toLp 2 : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  simp

/-- On `[a, b] ∋ 0`, against `ϑ(t) χ(x)` with `ϑ` continuous, the pairings of solutions with
forcings integrable on `[a, b]` converge to those of their limit `U` in `L^q([a, b]; L^r_x)`,
`1 ≤ q`. -/
private theorem tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc a b))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b), Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc a b))) l (𝓝 0))
    (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) :
    Tendsto (fun i ↦ ∫ t in Set.Icc a b,
        ϑ t * ⟪χ.toLp 2 volume, waveDuhamelSolution F (f i) (g i) (G i) t⟫) l
      (𝓝 (∫ t in Set.Icc a b, ϑ t * ∫ x, ⟪χ x, U t x⟫)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hϑ.continuousOn
  exact tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub hq hae hlim
    (χ.coeFn_toLp (p := 2) two_ne_zero volume)
    (χ.memLp r.conjExponent (by simp [ENNReal.conjExponent]))
    (MemLp.of_bound hϑ.aestronglyMeasurable M (ae_restrict_of_forall_mem measurableSet_Icc hM))
    (fun i ↦ (continuousOn_waveDuhamelSolution_of_integrableOn (f i) (g i) ha hb
      (hG i)).aestronglyMeasurable measurableSet_Icc)
    fun i ↦ integrableOn_mul_inner_waveDuhamelSolution _ _ ha hb (hG i) hϑ.continuousOn _

/-- On `[a, b] ∋ 0`, the pairings of solutions with forcings integrable on `[a, b]` against
`ϑ(t) χ(x)`, for continuous `ϑ` vanishing outside `[a, b]`, converge to those of their limit `U` in
`L^q([a, b]; L^r_x)`. -/
private theorem tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto_eLpNorm {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc a b))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b), Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc a b))) l (𝓝 0))
    (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) (hϑ0 : ∀ t ∉ Set.Icc a b, ϑ t = 0) :
    Tendsto (fun i ↦ ∫ t, ϑ t * ⟪χ.toLp 2, waveDuhamelSolution F (f i) (g i) (G i) t⟫) l
      (𝓝 (∫ t, ϑ t * ∫ x, ⟪χ x, U t x⟫)) := by
  -- Both sides are integrals over `[a, b]`.
  have hset (X : ℝ → ℂ) : ∫ t in Set.Icc a b, ϑ t * X t = ∫ t, ϑ t * X t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by rw [hϑ0 t ht, zero_mul]
  rw [← hset fun t ↦ ∫ x, ⟪χ x, U t x⟫]
  exact (tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution hq ha hb hG hae hlim χ hϑ).congr
    fun i ↦ hset _

open Topology in
/-- **Limits of forced waves in mixed norm solve the forced wave equation.** Let `a ≤ 0 ≤ b` and
let `uᵢ(t) = cos (tD) fᵢ + D⁻¹ sin (tD) gᵢ + ∫₀ᵗ D⁻¹ sin ((t - s)D) Gᵢ(s) ds` be the solutions with
data `fᵢ, gᵢ ∈ L²` and forcings `Gᵢ` integrable on `[a, b]`, indexed along a countably generated
filter, and let `U : ℝ → L^r` with `uᵢ(t) → U(t)` in `L^r` for almost every `t ∈ [a, b]` and
`uᵢ → U` in the mixed norm `L^q([a, b]; L^r_x)`, for some `1 ≤ q, r ≤ ∞`. Then for every Schwartz
function `φ` and every `C²` function `θ` of time vanishing outside `[a, b]`, the forcings tested
against `θ(t) φ(x)` converge to `U` tested against `θ''(t) φ(x) - θ(t) Δφ(x)`:

`∫ θ(t) ⟪φ, Gᵢ(t)⟫ dt → ∫ θ''(t) ∫ ⟪φ(x), U(t)(x)⟫ dx dt - ∫ θ(t) ∫ ⟪Δφ(x), U(t)(x)⟫ dx dt`.

That is, `∂ₜ²U - ΔU` is the limit of the forcings on `(a, b)` in the sense of distributions.
Neither `U(t)` nor any limit of the data or the forcings needs to lie in `L²`. -/
theorem tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc a b))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b), Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc a b))) l (𝓝 0))
    (φ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθab : tsupport θ ⊆ Set.Icc a b) :
    Tendsto (fun i ↦ ∫ t, θ t * ⟪φ.toLp 2, G i t⟫) l
      (𝓝 ((∫ t, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫) - ∫ t, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫)) := by
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  obtain ⟨hθ0, hθ''0⟩ := eq_zero_and_deriv_deriv_eq_zero_of_tsupport_subset hθab
  -- Each solution satisfies the equation with its own forcing.
  have heq (i : ι) := integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrableOn
    (laplacian_toLp_eq_toLp_laplacian φ)
    (f i) (g i) ha hb (hG i) hθ hθab
  exact ((tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto_eLpNorm hq ha hb hG hae hlim
      φ (hθ'.continuous_deriv le_rfl) hθ''0).sub
    (tendsto_integral_mul_inner_waveDuhamelSolution_of_tendsto_eLpNorm hq ha hb hG hae hlim (Δ φ)
      hθ.continuous hθ0)).congr fun i ↦ by rw [heq i, add_sub_cancel_left]

/-- **Limits of solutions in mixed norm are weak solutions of the Cauchy problem.** Let `T ≥ 0`,
let `uᵢ(t) = cos (tD) fᵢ + D⁻¹ sin (tD) gᵢ + ∫₀ᵗ D⁻¹ sin ((t - s)D) Gᵢ(s) ds` be solutions with
data `fᵢ, gᵢ ∈ L²` and forcings `Gᵢ` integrable on `[0, T]`, indexed along a countably generated
filter, and let `U : ℝ → L^r` with `uᵢ(t) → U(t)` in `L^r` for almost every `t ∈ [0, T]` and
`uᵢ → U` in `L^q(0, T; L^r_x)`, `1 ≤ q`. Then for every Schwartz function `φ` and every `C²`
function `θ` of time vanishing with its derivative at `T`, the terms

`θ(0) ⟪φ, gᵢ⟫ - θ'(0) ⟪φ, fᵢ⟫ + ∫₀ᵀ θ(t) ⟪φ, Gᵢ(t)⟫ dt`

of the weak formulation (`TauCeti.setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution`) that
involve the data and the forcing converge, to
`∫₀ᵀ θ''(t) ∫ ⟪φ(x), U(t)(x)⟫ dx dt - ∫₀ᵀ θ(t) ∫ ⟪Δφ(x), U(t)(x)⟫ dx dt`. Neither `U(t)` nor any
limit of the data or of the forcings needs to lie in `L²`. -/
theorem tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {T : ℝ}
    (hT : 0 ≤ T) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc 0 T))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) l (𝓝 0))
    (φ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθT : θ T = 0) (hθ'T : deriv θ T = 0) :
    Tendsto (fun i ↦ θ 0 * ⟪φ.toLp 2 volume, g i⟫ - deriv θ 0 * ⟪φ.toLp 2 volume, f i⟫ +
        ∫ t in Set.Icc 0 T, θ t * ⟪φ.toLp 2 volume, G i t⟫) l
      (𝓝 ((∫ t in Set.Icc 0 T, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫) -
        ∫ t in Set.Icc 0 T, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫)) := by
  -- Each solution satisfies the weak formulation of its own Cauchy problem.
  have heq (i : ι) : θ 0 * ⟪φ.toLp 2 volume, g i⟫ - deriv θ 0 * ⟪φ.toLp 2 volume, f i⟫ +
      ∫ t in Set.Icc 0 T, θ t * ⟪φ.toLp 2 volume, G i t⟫ =
        (∫ t in Set.Icc 0 T, deriv (deriv θ) t *
          ⟪φ.toLp 2 volume, waveDuhamelSolution F (f i) (g i) (G i) t⟫) -
        ∫ t in Set.Icc 0 T, θ t *
          ⟪(Δ φ).toLp 2 volume, waveDuhamelSolution F (f i) (g i) (G i) t⟫ := by
    rw [setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution
      (laplacian_toLp_eq_toLp_laplacian φ) (f i) (g i) hT (hG i) hθ hθT
      hθ'T, setIntegral_mul_inner_waveDuhamelSolution_add_inner (f i) (g i) hT (hG i)
      hθ.continuous.continuousOn]
    ring
  have hθ'' : Continuous (deriv (deriv θ)) := (hθ.deriv' (n := 1)).continuous_deriv le_rfl
  simp_rw [heq]
  exact (tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution hq le_rfl hT hG hae hlim φ
    hθ'').sub (tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution hq le_rfl hT hG hae hlim
      (Δ φ) hθ.continuous)

/-- **Sums of series of solutions in mixed norm are weak solutions of the Cauchy problem.** Let
`T ≥ 0` and let `uᵢ(t) = cos (tD) fᵢ + D⁻¹ sin (tD) gᵢ + ∫₀ᵗ D⁻¹ sin ((t - s)D) Gᵢ(s) ds`, `i` in a
countable type, be solutions with data `fᵢ, gᵢ ∈ L²` and forcings `Gᵢ` integrable on `[0, T]`, whose
series converges to `U : ℝ → L^r` in `L^r` at almost every `t ∈ [0, T]` and in `L^q(0, T; L^r_x)`,
`1 ≤ q`, as for the dyadic Duhamel series with Besov data and dyadic forcing
(`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block`). Then for every
Schwartz function `φ` and every `C²` function `θ` of time vanishing with its derivative at `T`, the
series of the data and forcing terms converges:

`∑ᵢ (θ(0) ⟪φ, gᵢ⟫ - θ'(0) ⟪φ, fᵢ⟫ + ∫₀ᵀ θ(t) ⟪φ, Gᵢ(t)⟫ dt)`
`  = ∫₀ᵀ θ''(t) ∫ ⟪φ(x), U(t)(x)⟫ dx dt - ∫₀ᵀ θ(t) ∫ ⟪Δφ(x), U(t)(x)⟫ dx dt`.

That is, `U` satisfies the weak formulation on `[0, T)` tested against `θ(t) φ(x)`, with the data
and forcing terms summed jointly over `i`; the series of the `fᵢ`, `gᵢ` and `Gᵢ` themselves need not
converge. -/
theorem hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution {ι : Type*}
    [Countable ι] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {T : ℝ} (hT : 0 ≤ T)
    {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc 0 T))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ι ↦
      eLpNorm (⇑(U t) - ⇑(∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) atTop
        (𝓝 0))
    (hlim : Tendsto (fun s : Finset ι ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0))
    (φ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθT : θ T = 0) (hθ'T : deriv θ T = 0) :
    HasSum (fun i ↦ θ 0 * ⟪φ.toLp 2 volume, g i⟫ - deriv θ 0 * ⟪φ.toLp 2 volume, f i⟫ +
        ∫ t in Set.Icc 0 T, θ t * ⟪φ.toLp 2 volume, G i t⟫)
      ((∫ t in Set.Icc 0 T, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫) -
        ∫ t in Set.Icc 0 T, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫) := by
  -- On `[0, T]` the partial sums of the series are the solutions with the summed data.
  have hsum (s : Finset ι) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      ∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t =
        waveDuhamelSolution F (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, G i) t := by
    exact (waveDuhamelSolution_sum s f g fun i _ ↦ ((hG i).mono_set
      (Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable).symm
  have h := tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution
    (l := atTop) (f := fun s : Finset ι ↦ ∑ i ∈ s, f i) (g := fun s ↦ ∑ i ∈ s, g i)
    (G := fun s ↦ ∑ i ∈ s, G i) hq hT (fun s ↦ integrable_finsetSum' s fun i _ ↦ hG i)
    (U := U) ?_ ?_ φ hθ hθT hθ'T
  · refine h.congr fun s ↦ ?_
    simp only [inner_sum, Finset.mul_sum, Finset.sum_apply]
    rw [integral_finsetSum s fun i _ ↦
        IntegrableOn.continuousOn_mul hθ.continuous.continuousOn ((hG i).const_inner _)
          isCompact_Icc,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htT
    simpa only [hsum _ htT] using ht
  · refine hlim.congr fun s ↦ eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t htT
    rw [hsum s htT]

open Topology in
/-- **Limits of free waves in mixed norm solve the wave equation.** Let
`uᵢ(t) = cos (tD) fᵢ + D⁻¹ sin (tD) gᵢ` be the free waves with data `fᵢ, gᵢ ∈ L²`, indexed along
a countably generated filter, and let `U : ℝ → L^r` with `uᵢ(t) → U(t)` in `L^r` for almost every
`t` and `uᵢ → U` in the mixed norm `L^q_t L^r_x`, for some `1 ≤ q, r ≤ ∞`. Then `U` solves
`∂ₜ²U = ΔU` in the sense of distributions, tested against `θ(t) φ(x)`: for every Schwartz function
`φ` and every compactly supported `C²` function `θ` of time,

`∫ θ''(t) ∫ ⟪φ(x), U(t)(x)⟫ dx dt = ∫ θ(t) ∫ ⟪Δφ(x), U(t)(x)⟫ dx dt`.

Neither `U(t)` nor any limit of the data needs to lie in `L²`. -/
theorem integral_deriv_deriv_mul_integral_inner_eq_of_tendsto_waveDuhamelSolution {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q)
    {f g : ι → Lp F 2 (volume : Measure E)} {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t, Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) 0 t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) 0 t)) r volume) q volume) l (𝓝 0))
    (φ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    ∫ t, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫ = ∫ t, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫ := by
  -- This is the case `G = 0` of the forced limit, on an interval `[a, b]` containing `0` and the
  -- support of `θ`.
  obtain ⟨a, ha⟩ := hθc.isCompact.bddBelow
  obtain ⟨b, hb⟩ := hθc.isCompact.bddAbove
  have h := tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution (G := fun _ ↦ 0) hq
    (min_le_right a 0) (le_max_right b 0) (fun _ ↦ integrableOn_zero) (ae_restrict_of_ae hae)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self) φ hθ
    fun t ht ↦ ⟨min_le_of_left_le (ha ht), le_max_of_le_left (hb ht)⟩
  simp only [Pi.zero_apply, inner_zero_right, mul_zero, integral_zero] at h
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h).symm

/-! ### The retarded integral

The retarded Duhamel integral `u(t) = ∫_{s < t} D⁻¹ sin ((t - s)D) G(s) ds` solves the forced
wave equation with zero data at `t = -∞`. For integrable `G` it need not exist, since
`‖D⁻¹ sin (sD)‖` grows like `|s|`; it does when `s ↦ D⁻¹ sin (sD) G(s)` is integrable too, as for
forcing terms frequency-localized away from the origin. Tested against `θ(t) φ(x)`, the equation
follows by Fubini's theorem from the integration by parts against the free wave started at each
time `s`. -/

/-- **Fubini for the retarded pairing.** For `ϑ` continuous with compact support and `χ ∈ L²`, the
pairing `∫ ϑ(t) ⟪χ, u(t)⟫ dt` of the retarded integral `u(t) = ∫_{s < t} D⁻¹ sin ((t - s)D) G(s) ds`
is integrable in `t` and equals `∫ ∫_{t > s} ϑ(t) ⟪χ, D⁻¹ sin ((t - s)D) G(s)⟫ dt ds`, whose inner
integral is integrable in `s`. -/
private theorem integral_mul_inner_setIntegral_Iio_waveSinPropagator_sub (hG : Integrable G)
    (hSG : Integrable fun s ↦ waveSinPropagator F s (G s)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ)
    (hϑc : HasCompactSupport ϑ) (χ : Lp F 2 (volume : Measure E)) :
    Integrable (fun t ↦ ϑ t * ⟪χ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫) ∧
      Integrable (fun s ↦ ∫ t in Set.Ioi s, ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫) ∧
      ∫ t, ϑ t * ⟪χ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ =
        ∫ s, ∫ t in Set.Ioi s, ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫ := by
  set f : ℝ × ℝ → ℂ := {p | p.2 < p.1}.indicator
    fun p ↦ ϑ p.1 * ⟪χ, waveSinPropagator F (p.1 - p.2) (G p.2)⟫
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  -- `‖f(t, s)‖ ≤ ‖χ‖ (‖ϑ(t)‖ |t| ‖G(s)‖ + ‖ϑ(t)‖ ‖D⁻¹ sin (sD) G(s)‖)`, a sum of products.
  have hf : Integrable f (volume.prod volume) := by
    have h₁ : Integrable (fun t ↦ ‖ϑ t‖ * |t|) :=
      (hϑ.norm.mul continuous_abs).integrable_of_hasCompactSupport hϑc.norm.mul_right
    have h₂ : Integrable (fun t ↦ ‖ϑ t‖) := hϑ.norm.integrable_of_hasCompactSupport hϑc.norm
    refine (((h₁.mul_prod hG.norm).add (h₂.mul_prod hSG.norm)).const_mul ‖χ‖).mono' ?_
      (.of_forall fun p ↦ ?_)
    · exact (((hϑ.comp continuous_fst).aestronglyMeasurable).mul
        ((continuous_const.inner continuous_id).comp_aestronglyMeasurable
          (aestronglyMeasurable_waveSinPropagator_sub_prod hG.aestronglyMeasurable))).indicator
          hmeas
    · simp only [f, Set.indicator_apply]
      split_ifs
      · rw [norm_mul]
        calc ‖ϑ p.1‖ * ‖⟪χ, waveSinPropagator F (p.1 - p.2) (G p.2)⟫‖
            ≤ ‖ϑ p.1‖ * (‖χ‖ * (|p.1| * ‖G p.2‖ + ‖waveSinPropagator F p.2 (G p.2)‖)) := by
              gcongr
              exact (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (norm_waveSinPropagator_sub_apply_le _ _ _)
                  (norm_nonneg _))
          _ = _ := by simp only [Pi.add_apply]; ring
      · rw [norm_zero]
        simp only [Pi.add_apply]
        positivity
  have hslice (t : ℝ) : (fun s ↦ f (t, s)) = (Set.Iio t).indicator
      fun s ↦ ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫ := by
    ext s
    simp [f, Set.indicator_apply]
  have hslice' (s : ℝ) : (fun t ↦ f (t, s)) = (Set.Ioi s).indicator
      fun t ↦ ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫ := by
    ext t
    simp [f, Set.indicator_apply]
  have hleft (t : ℝ) : ∫ s, f (t, s) =
      ϑ t * ⟪χ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ := by
    rw [hslice, integral_indicator measurableSet_Iio, integral_const_mul,
      integral_inner ((integrable_waveSinPropagator_sub_apply hG hSG t).integrableOn)]
  have hright (s : ℝ) : ∫ t, f (t, s) =
      ∫ t in Set.Ioi s, ϑ t * ⟪χ, waveSinPropagator F (t - s) (G s)⟫ := by
    rw [hslice', integral_indicator measurableSet_Ioi]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hleft] using hf.integral_prod_left
  · simpa only [hright] using hf.integral_prod_right
  · simp_rw [← hleft, ← hright]
    exact integral_integral_swap hf

/-- For `ϑ` continuous with compact support and `χ ∈ L²`, the pairing `t ↦ ϑ(t) ⟪χ, u(t)⟫` with the
retarded integral `u(t) = ∫_{s < t} D⁻¹ sin ((t - s)D) G(s) ds` is integrable, provided `G` and
`s ↦ D⁻¹ sin (sD) G(s)` are. -/
theorem integrable_mul_inner_setIntegral_Iio_waveSinPropagator_sub (hG : Integrable G)
    (hSG : Integrable fun s ↦ waveSinPropagator F s (G s)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ)
    (hϑc : HasCompactSupport ϑ) (χ : Lp F 2 (volume : Measure E)) :
    Integrable fun t ↦ ϑ t * ⟪χ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ :=
  (integral_mul_inner_setIntegral_Iio_waveSinPropagator_sub hG hSG hϑ hϑc χ).1

/-- **Integration by parts against a wave started at time `s`.** For `φ ∈ L²` with
`Δφ = ψ ∈ L²`, `g ∈ L²` and a compactly supported `C²` function `θ`, the function
`k(t) = ⟪φ, D⁻¹ sin ((t - s)D) g⟫` vanishes at `t = s` with derivative `⟪φ, g⟫` there and
satisfies `k'' = ⟪ψ, D⁻¹ sin ((t - s)D) g⟫`, so
`∫_{t > s} θ''(t) k(t) dt = θ(s) ⟪φ, g⟫ + ∫_{t > s} θ(t) ⟪ψ, D⁻¹ sin ((t - s)D) g⟫ dt`. -/
private theorem setIntegral_Ioi_deriv_deriv_mul_inner_waveSinPropagator_sub
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (g : Lp F 2 (volume : Measure E)) {θ : ℝ → ℂ}
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (s : ℝ) :
    ∫ t in Set.Ioi s, deriv (deriv θ) t * ⟪φ, waveSinPropagator F (t - s) g⟫ =
      θ s * ⟪φ, g⟫ + ∫ t in Set.Ioi s, θ t * ⟪ψ, waveSinPropagator F (t - s) g⟫ := by
  set k : ℝ → ℂ := fun t ↦ ⟪φ, waveSinPropagator F (t - s) g⟫
  set k' : ℝ → ℂ := fun t ↦ ⟪φ, waveCosPropagator F (t - s) g⟫
  set k'' : ℝ → ℂ := fun t ↦ ⟪ψ, waveSinPropagator F (t - s) g⟫
  have hk (t : ℝ) : HasDerivAt k (k' t) t := by
    have h := (hasDerivAt_waveSinPropagator_apply (F := F) (E := E) g (t - s)).comp_sub_const t s
    have := (hasDerivAt_const t φ).inner ℂ h
    rw [inner_zero_left, add_zero] at this
    exact this
  have hk' (t : ℝ) : HasDerivAt k' (k'' t) t := by
    have h := (hasDerivAt_waveCosPropagator_apply hφψ (t - s)).comp_sub_const t s
    have := h.inner ℂ (hasDerivAt_const t g)
    rw [inner_zero_right, zero_add, inner_waveSinPropagator_apply] at this
    refine this.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    exact (inner_waveCosPropagator_apply _ _ _).symm
  have hck : Continuous k := continuous_iff_continuousAt.2 fun t ↦ (hk t).continuousAt
  have hck' : Continuous k' := continuous_iff_continuousAt.2 fun t ↦ (hk' t).continuousAt
  have hck'' : Continuous k'' :=
    continuous_const.inner ((continuous_waveSinPropagator_apply g).comp (continuous_sub_right s))
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  have hθ₀ (t : ℝ) : HasDerivAt θ (deriv θ t) t := (hθ.differentiable (by norm_num) t).hasDerivAt
  have hθ'' (t : ℝ) : HasDerivAt (deriv θ) (deriv (deriv θ) t) t :=
    (hθ'.differentiable one_ne_zero t).hasDerivAt
  have hint {v w : ℝ → ℂ} (hv : Continuous v) (hw : Continuous w) (hc : HasCompactSupport (v * w)) :
      IntegrableOn (v * w) (Set.Ioi s) :=
    ((hv.mul hw).integrable_of_hasCompactSupport hc).integrableOn
  have hs {v w : ℝ → ℂ} (hv : Continuous v) (hw : Continuous w) :
      Tendsto (v * w) (𝓝[>] s) (𝓝 (v s * w s)) :=
    ((hv.mul hw).tendsto s).mono_left nhdsWithin_le_nhds
  have hk0 : k s = 0 := by simp [k]
  have hk'0 : k' s = ⟪φ, g⟫ := by simp [k']
  -- Integrate by parts twice: `∫ θ'' k = -∫ θ' k' = θ(s) k'(s) + ∫ θ k''`, the boundary terms at
  -- infinity vanishing by compact support.
  have h₁ := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ ↦ hθ'' t) (fun t _ ↦ hk t)
    (hint hθ'.continuous hck' hθc.deriv.mul_right)
    (hint (hθ'.continuous_deriv le_rfl) hck hθc.deriv.deriv.mul_right)
    (hs hθ'.continuous hck) (hθc.deriv.mul_right.is_zero_at_infty.mono_left atTop_le_cocompact)
  have h₂ := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ ↦ hθ₀ t) (fun t _ ↦ hk' t)
    (hint hθ.continuous hck'' hθc.mul_right) (hint hθ'.continuous hck' hθc.deriv.mul_right)
    (hs hθ.continuous hck') (hθc.mul_right.is_zero_at_infty.mono_left atTop_le_cocompact)
  simp only [hk0, mul_zero, sub_zero, zero_sub, hk'0] at h₁ h₂
  -- Fold the integrands into `k` and `k''`, the form in which `h₁` and `h₂` are stated.
  change ∫ t in Set.Ioi s, deriv (deriv θ) t * k t = θ s * ⟪φ, g⟫ + ∫ t in Set.Ioi s, θ t * k'' t
  linear_combination h₁ - h₂

/-- **The retarded integral solves the forced wave equation, tested in space and time.** Let
`G : ℝ → L²` be integrable with `s ↦ D⁻¹ sin (sD) G(s)` integrable, and let
`u(t) = ∫_{s < t} D⁻¹ sin ((t - s)D) G(s) ds` be its retarded Duhamel integral, the solution of
`∂ₜ²u - Δu = G` with zero data at `t = -∞`. For a test function `φ ∈ L²` with `Δφ = ψ ∈ L²` and a
compactly supported `C²` function `θ` of time,

`∫ θ''(t) ⟪φ, u(t)⟫ dt = ∫ θ(t) (⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫) dt`.

The second hypothesis holds when the values of `G` are frequency-localized away from the origin,
where the operators `D⁻¹ sin (sD)` are bounded uniformly in `s`; without it the retarded integral
need not exist, since `‖D⁻¹ sin (sD)‖` grows like `|s|`. -/
theorem integral_deriv_deriv_mul_inner_setIntegral_Iio_waveSinPropagator_sub
    (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) (hG : Integrable G)
    (hSG : Integrable fun s ↦ waveSinPropagator F s (G s)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ)
    (hθc : HasCompactSupport θ) :
    ∫ t, deriv (deriv θ) t * ⟪φ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ =
      ∫ t, θ t * (⟪ψ, ∫ s in Set.Iio t, waveSinPropagator F (t - s) (G s)⟫ + ⟪φ, G t⟫) := by
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  obtain ⟨-, -, h₁⟩ := integral_mul_inner_setIntegral_Iio_waveSinPropagator_sub hG hSG
    (hθ'.continuous_deriv le_rfl) hθc.deriv.deriv φ
  obtain ⟨hi₁, hi₂, h₂⟩ := integral_mul_inner_setIntegral_Iio_waveSinPropagator_sub hG hSG
    hθ.continuous hθc ψ
  have hθG : Integrable fun t ↦ θ t * ⟪φ, G t⟫ :=
    (hG.const_inner φ).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hθ.continuous hθc
  simp_rw [mul_add]
  rw [integral_add hi₁ hθG, h₁, h₂, ← integral_add hi₂ hθG]
  exact integral_congr_ae (ae_of_all _ fun s ↦
    (setIntegral_Ioi_deriv_deriv_mul_inner_waveSinPropagator_sub hφψ (G s) hθ hθc s).trans
      (add_comm _ _))

/-- The forced wave equation for the retarded integral of `G`, tested against `θ(t) ψ(x)` for a
Schwartz function `ψ`, with the pairing with `G` written as an integral over space. -/
private theorem integral_deriv_deriv_mul_inner_setIntegral_Iio_sub_eq (hG : Integrable G)
    (hSG : Integrable fun s ↦ waveSinPropagator F s (G s)) (ψ : 𝓢(E, F)) {θ : ℝ → ℂ}
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    (∫ t, deriv (deriv θ) t *
        ⟪ψ.toLp 2, ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G τ)⟫) -
      ∫ t, θ t * ⟪(Δ ψ).toLp 2, ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G τ)⟫ =
        ∫ t, θ t * ∫ x, ⟪ψ x, G t x⟫ := by
  have hpair (t : ℝ) : ∫ x, ⟪ψ x, G t x⟫ = ⟪ψ.toLp 2, G t⟫ :=
    ψ.integral_inner_eq_inner_toLp (G t)
  refine (congrArg (· - _) (integral_deriv_deriv_mul_inner_setIntegral_Iio_waveSinPropagator_sub
    (laplacian_toLp_eq_toLp_laplacian ψ) hG hSG hθ hθc)).trans ?_
  have hθG : Integrable fun t ↦ θ t * ⟪ψ.toLp 2, G t⟫ :=
    (hG.const_inner _).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hθ.continuous hθc
  simp_rw [mul_add, hpair]
  rw [integral_add (integrable_mul_inner_setIntegral_Iio_waveSinPropagator_sub hG hSG
    hθ.continuous hθc _) hθG]
  ring

/-- **Limits of sums of retarded integrals solve the forced wave equation.** Let `Gⱼ : ℝ → L²`,
`j ∈ ι`, be integrable forcing terms with each `s ↦ D⁻¹ sin (sD) Gⱼ(s)` integrable, and let
`U : ℝ → L^r` be a limit of the finite sums of their retarded integrals
`uⱼ(t) = ∫_{τ < t} D⁻¹ sin ((t - τ)D) Gⱼ(τ) dτ`, in `L^r` for almost every `t` and in the mixed
norm `L^q_t L^r_x` for some `1 ≤ q`. Then `∂ₜ²U - ΔU = ∑ⱼ Gⱼ` in the sense of distributions,
tested against `θ(t) ψ(x)`: for every Schwartz function `ψ` and every compactly supported `C²`
function `θ` of time, the series `∑ⱼ ∫ θ(t) ∫ ⟪ψ(x), Gⱼ(t)(x)⟫ dx dt` converges, with sum

`∫ θ''(t) ∫ ⟪ψ(x), U(t)(x)⟫ dx dt - ∫ θ(t) ∫ ⟪Δψ(x), U(t)(x)⟫ dx dt`. -/
theorem hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub
    {ι : Type*} [Countable ι] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q)
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hint : ∀ j, Integrable (G j))
    (hSG : ∀ j, Integrable fun s ↦ waveSinPropagator F s (G j s))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t, Tendsto (fun s : Finset ι ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
      ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G j τ))) r volume) atTop (𝓝 0))
    (hlim : Tendsto (fun s : Finset ι ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
      ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G j τ))) r volume) q volume) atTop (𝓝 0))
    (ψ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    HasSum (fun j ↦ ∫ t, θ t * ∫ x, ⟪ψ x, G j t x⟫)
      ((∫ t, deriv (deriv θ) t * ∫ x, ⟪ψ x, U t x⟫) - ∫ t, θ t * ∫ x, ⟪(Δ ψ) x, U t x⟫) := by
  have hum (j : ι) := aestronglyMeasurable_setIntegral_Iio_waveSinPropagator_sub
    (hint j).aestronglyMeasurable
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  have hi (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) (hϑc : HasCompactSupport ϑ) (j : ι) :=
    integrable_mul_inner_setIntegral_Iio_waveSinPropagator_sub (hint j) (hSG j) hϑ hϑc (χ.toLp 2)
  -- Against `ϑ(t) χ(x)`, the pairings of the partial sums converge to those of `U`.
  have hconv (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) (hϑc : HasCompactSupport ϑ) :
      Tendsto (fun s : Finset ι ↦ ∫ t, ϑ t * ⟪χ.toLp 2, ∑ j ∈ s,
        ∫ τ in Set.Iio t, waveSinPropagator F (t - τ) (G j τ)⟫) atTop
        (𝓝 (∫ t, ϑ t * ∫ x, ⟪χ x, U t x⟫)) :=
    tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub hq hae hlim
      (χ.coeFn_toLp (p := 2) two_ne_zero volume)
      (χ.memLp r.conjExponent (by simp [ENNReal.conjExponent])) (hϑ.memLp_of_hasCompactSupport hϑc)
      (fun s ↦ Finset.aestronglyMeasurable_fun_sum s fun j _ ↦ hum j) fun s ↦ by
        simp_rw [inner_sum, Finset.mul_sum]
        exact integrable_finsetSum s fun j _ ↦ hi χ hϑ hϑc j
  -- `HasSum` is by definition the convergence of the partial sums along `atTop`.
  refine ((hconv ψ (hθ'.continuous_deriv le_rfl) hθc.deriv.deriv).sub
    (hconv (Δ ψ) hθ.continuous hθc)).congr fun s ↦ ?_
  simp_rw [inner_sum, Finset.mul_sum]
  rw [integral_finsetSum s fun j _ ↦ hi ψ (hθ'.continuous_deriv le_rfl) hθc.deriv.deriv j,
    integral_finsetSum s fun j _ ↦ hi (Δ ψ) hθ.continuous hθc j, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_deriv_deriv_mul_inner_setIntegral_Iio_sub_eq (hint j) (hSG j) ψ hθ hθc

end Duhamel

end TauCeti
