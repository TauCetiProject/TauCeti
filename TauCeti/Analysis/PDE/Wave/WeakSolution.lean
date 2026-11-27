/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Energy
import TauCeti.Analysis.Calculus.Taylor.OrderOne
import TauCeti.MeasureTheory.Function.Holder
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
(`TauCeti.continuous_waveDuhamelSolution`), and for every `φ ∈ L²` whose distributional
Laplacian `ψ = Δφ` lies in `L²`, the scalar function `t ↦ ⟪φ, u(t)⟫` is twice differentiable,
with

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

This tested form passes to limits that need not lie in `L²`. If free waves `uᵢ` with data in `L²`
converge to `U : ℝ → L^r` in `L^r` at almost every time and in the mixed norm `L^q_t L^r_x`,
`1 ≤ q`, then `∫ θ''(t) ∫ ⟪φ, U(t)⟫ dx dt = ∫ θ(t) ∫ ⟪Δφ, U(t)⟫ dx dt` for every Schwartz `φ`
(`TauCeti.integral_deriv_deriv_mul_integral_inner_eq_of_tendsto_waveDuhamelSolution`), by Hölder's
inequality in space and in time
(`TauCeti.tendsto_integral_mul_integral_inner_of_tendsto_eLpNorm_eLpNorm_sub`). This identifies
the evolutions of data in homogeneous Besov spaces, defined as such limits, as solutions of the
wave equation.

For forcing that is only integrable on `[0, T]`, the solution is continuous on `[0, T]`
(`TauCeti.continuousOn_waveDuhamelSolution`) and Lipschitz in the forcing in `L¹(0, T; L²)`
(`TauCeti.norm_waveDuhamelSolution_sub_waveDuhamelSolution_le`). Approximating the forcing by
continuous ones gives the **weak formulation of the Cauchy problem on `[0, T]`**: for every `C²`
function `θ` vanishing with its derivative at `T`,

`∫₀ᵀ θ''(t) ⟪φ, u(t)⟫ dt = θ(0) ⟪φ, g⟫ - θ'(0) ⟪φ, f⟫ + ∫₀ᵀ θ(t) (⟪ψ, u(t)⟫ + ⟪φ, G(t)⟫) dt`

(`TauCeti.setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution`), which tests the equation on
`(0, T)` and both initial conditions. It passes to limits of solutions in `L^q(0, T; L^r_x)`
(`TauCeti.tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution`), and so to sums of
series of solutions, such as the dyadic Duhamel series for data in homogeneous Besov spaces and
forcings known only through their dyadic blocks
(`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block`): the sum `U` of
such a series satisfies the weak formulation with the data and forcing terms summed over the
series (`TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`), and in
particular `∂ₜ²U - ΔU = ∑ᵢ Gᵢ` in the sense of distributions on `(0, T) × E`
(`TauCeti.hasSum_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`).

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

## Main declarations

* `TauCeti.waveDuhamelSolution`: the solution formula, with
  `TauCeti.continuous_waveDuhamelSolution`, `TauCeti.waveDuhamelSolution_add`,
  `TauCeti.waveDuhamelSolution_smul` and `TauCeti.waveDuhamelSolution_eq_setIntegral_Iio`;
* `TauCeti.hasDerivAt_inner_waveDuhamelSolution`,
  `TauCeti.hasDerivAt_deriv_inner_waveDuhamelSolution`: the weak wave equation;
* `TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution`: the wave equation tested against
  `θ(t) φ(x)`;
* `TauCeti.integral_deriv_deriv_mul_integral_inner_eq_of_tendsto_waveDuhamelSolution`: limits of
  free waves in a mixed norm `L^q_t L^r_x` solve the wave equation in the sense of distributions;
* `TauCeti.inner_waveDuhamelSolution`, `TauCeti.inner_toLp_waveDuhamelSolution`: Duhamel's formula
  satisfies the weak formulation, integrated twice in time;
* `TauCeti.waveDuhamelSolution_sum`: superposition of finitely many solutions;
* `TauCeti.norm_waveDuhamelSolution_sub_waveDuhamelSolution_le`,
  `TauCeti.continuousOn_waveDuhamelSolution`: stability in the forcing and continuity on `[0, T]`
  for forcing integrable on `[0, T]`;
* `TauCeti.setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution`: the weak formulation of the
  Cauchy problem on `[0, T]` for forcing integrable on `[0, T]`;
* `TauCeti.tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution`,
  `TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`,
  `TauCeti.hasSum_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`: limits and sums of
  series of such solutions in a mixed norm `L^q(0, T; L^r_x)` are weak solutions.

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

/-- **Superposition** of finitely many solutions: for forcings integrable between `0` and `t`, the
solution with summed data and forcing is the sum of the solutions at time `t`. -/
theorem waveDuhamelSolution_sum {ι : Type*} (s : Finset ι)
    (f g : ι → Lp F 2 (volume : Measure E)) {G : ι → ℝ → Lp F 2 (volume : Measure E)} {t : ℝ}
    (hG : ∀ i ∈ s, IntervalIntegrable (G i) volume 0 t) :
    waveDuhamelSolution F (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, G i) t =
      ∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t := by
  simp only [waveDuhamelSolution_def, map_sum, Finset.sum_apply, Finset.sum_add_distrib]
  rw [intervalIntegral.integral_finsetSum fun i hi ↦ (hG i hi).waveSinPropagator_sub_apply]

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

/-- A function integrable on `[0, T]` is integrable between `0` and every `t ∈ [0, T]`. -/
private theorem intervalIntegrable_of_integrableOn_Icc {X : Type*} [NormedAddCommGroup X]
    {G : ℝ → X} {T t : ℝ} (hG : IntegrableOn G (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable G volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
    (hG.mono_set (Set.Icc_subset_Icc le_rfl ht.2))

omit [CompleteSpace F] in
/-- A forcing integrable on `[0, T]` is approximated in `L¹(0, T; L²)` by continuous forcings. -/
private theorem exists_continuous_setIntegral_norm_sub_le {G : ℝ → Lp F 2 (volume : Measure E)}
    {T : ℝ} (hG : IntegrableOn G (Set.Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ → Lp F 2 (volume : Measure E), Continuous H ∧ IntegrableOn H (Set.Icc 0 T) ∧
      ∫ s in Set.Icc 0 T, ‖G s - H s‖ ≤ ε := by
  have := Measure.Regular.restrict_of_measure_ne_top (μ := (volume : Measure ℝ))
    (measure_Icc_lt_top (a := (0 : ℝ)) (b := T)).ne
  obtain ⟨H, -, hHG, hHc, hHi⟩ := Integrable.exists_hasCompactSupport_integral_sub_le hG hε
  exact ⟨H, hHc, hHi, hHG⟩

/-- **Stability in the forcing.** For forcings `G` and `H` integrable on `[0, T]` and a time
`t ∈ [0, T]`, the solutions with the same data differ at time `t` by at most
`T ∫₀ᵀ ‖G(s) - H(s)‖ ds`. -/
theorem norm_waveDuhamelSolution_sub_waveDuhamelSolution_le (f g : Lp F 2 (volume : Measure E))
    {G H : ℝ → Lp F 2 (volume : Measure E)} {T t : ℝ} (hG : IntegrableOn G (Set.Icc 0 T))
    (hH : IntegrableOn H (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    ‖waveDuhamelSolution F f g G t - waveDuhamelSolution F f g H t‖ ≤
      T * ∫ s in Set.Icc 0 T, ‖G s - H s‖ := by
  have hGi := intervalIntegrable_of_integrableOn_Icc hG ht
  have hHi := intervalIntegrable_of_integrableOn_Icc hH ht
  rw [waveDuhamelSolution_def, waveDuhamelSolution_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hGi.waveSinPropagator_sub_apply
      hHi.waveSinPropagator_sub_apply]
  simp_rw [← map_sub]
  -- On `[0, t]`, `‖D⁻¹ sin ((t - s)D)‖ ≤ t - s ≤ T`.
  calc _ ≤ ∫ s in (0 : ℝ)..t, T * ‖G s - H s‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Eventually.of_forall fun s hs ↦ ?_) ((hGi.sub hHi).norm.const_mul T)
        refine ((waveSinPropagator F (t - s)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((norm_waveSinPropagator_le _).trans ?_) (norm_nonneg _))
        rw [abs_of_nonneg (by linarith [hs.2])]
        linarith [hs.1, ht.2]
    _ = T * ∫ s in Set.Ioc 0 t, ‖G s - H s‖ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1]
    _ ≤ T * ∫ s in Set.Icc 0 T, ‖G s - H s‖ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set (hG.sub hH).norm
          (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall
            (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl ht.2) :
              Set.Ioc 0 t ⊆ Set.Icc 0 T)))
          (ht.1.trans ht.2)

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

/-- For forcing integrable on `[0, T]`, the solution is continuous on `[0, T]` with values in `L²`.
It is the uniform limit on `[0, T]` of the solutions with continuous forcings approximating `G` in
`L¹(0, T; L²)` (`TauCeti.norm_waveDuhamelSolution_sub_waveDuhamelSolution_le`). -/
theorem continuousOn_waveDuhamelSolution (f g : Lp F 2 (volume : Measure E)) {T : ℝ}
    (hG : IntegrableOn G (Set.Icc 0 T)) :
    ContinuousOn (waveDuhamelSolution F f g G) (Set.Icc 0 T) := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨H, hHc, hHi, hHG⟩ :=
    exists_continuous_setIntegral_norm_sub_le hG (ε := ε / (|T| + 1)) (by positivity)
  refine ⟨waveDuhamelSolution F f g H, (continuous_waveDuhamelSolution f g hHc).continuousOn,
    fun t ht ↦ hεu ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [dist_eq_norm]
  calc _ ≤ T * ∫ s in Set.Icc 0 T, ‖G s - H s‖ :=
        norm_waveDuhamelSolution_sub_waveDuhamelSolution_le f g hG hHi ht
    _ ≤ T * (ε / (|T| + 1)) := mul_le_mul_of_nonneg_left hHG hT
    _ < ε := by
        rw [abs_of_nonneg hT, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- For forcing `K` integrable on `[0, T]` and `w` continuous on `[0, T]`, the function
`t ↦ w(t) ⟪χ, u(t)⟫` is integrable on `[0, T]`. -/
private theorem integrableOn_mul_inner_waveDuhamelSolution (f g : Lp F 2 (volume : Measure E))
    {K : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ} (hK : IntegrableOn K (Set.Icc 0 T))
    {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 0 T)) (χ : Lp F 2 (volume : Measure E)) :
    IntegrableOn (fun t ↦ w t * ⟪χ, waveDuhamelSolution F f g K t⟫) (Set.Icc 0 T) :=
  (hw.mul (continuousOn_const.inner (continuousOn_waveDuhamelSolution f g hK))).integrableOn_Icc

omit [CompleteSpace F] in
/-- For `K` integrable on `[0, T]` and `w` continuous on `[0, T]`, the function `t ↦ w(t) ⟪χ, K(t)⟫`
is integrable on `[0, T]`. -/
private theorem integrableOn_mul_inner {K : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hK : IntegrableOn K (Set.Icc 0 T)) {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 0 T))
    (χ : Lp F 2 (volume : Measure E)) :
    IntegrableOn (fun t ↦ w t * ⟪χ, K t⟫) (Set.Icc 0 T) :=
  IntegrableOn.continuousOn_mul hw (Integrable.const_inner (𝕜 := ℂ) χ hK) isCompact_Icc

/-- For forcing `K` integrable on `[0, T]` and `w` continuous on `[0, T]`, the right-hand side of
the weak formulation splits as `∫₀ᵀ w (⟪ξ, u⟫ + ⟪χ, K⟫) = ∫₀ᵀ w ⟪ξ, u⟫ + ∫₀ᵀ w ⟪χ, K⟫`. -/
private theorem setIntegral_mul_inner_waveDuhamelSolution_add_inner
    (f g : Lp F 2 (volume : Measure E)) {K : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hK : IntegrableOn K (Set.Icc 0 T)) {w : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc 0 T))
    (ξ χ : Lp F 2 (volume : Measure E)) :
    ∫ t in Set.Icc 0 T, w t * (⟪ξ, waveDuhamelSolution F f g K t⟫ + ⟪χ, K t⟫) =
      (∫ t in Set.Icc 0 T, w t * ⟪ξ, waveDuhamelSolution F f g K t⟫) +
        ∫ t in Set.Icc 0 T, w t * ⟪χ, K t⟫ := by
  simp_rw [mul_add]
  exact integral_add (integrableOn_mul_inner_waveDuhamelSolution f g hK hw ξ)
    (integrableOn_mul_inner hK hw χ)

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
  rw [← integral_sub (integrableOn_mul_inner_waveDuhamelSolution f g hG hw.continuousOn χ)
    (integrableOn_mul_inner_waveDuhamelSolution f g hK hw.continuousOn χ)]
  simp_rw [← mul_sub, ← inner_sub_right]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := M * (‖χ‖ * (T * ∫ s in Set.Icc 0 T, ‖G s - K s‖))) measure_Icc_lt_top
    fun t ht ↦ ?_).trans (le_of_eq (by rw [Real.volume_real_Icc_of_le hT, sub_zero]; ring))
  rw [norm_mul]
  exact mul_le_mul (hM t ht) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_waveDuhamelSolution_sub_waveDuhamelSolution_le f g hG hK ht) (norm_nonneg _)))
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
    rw [← integral_sub (integrableOn_mul_inner hG hw.continuousOn φ)
      (integrableOn_mul_inner hK hw.continuousOn φ)]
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
  rw [setIntegral_mul_inner_waveDuhamelSolution_add_inner f g hG hθ.continuous.continuousOn]
  set C := M₂ * ‖φ‖ * T * T + (M₀ * ‖ψ‖ * T * T + M₀ * ‖φ‖)
  -- Both sides are Lipschitz in the forcing in `L¹(0, T; L²)`, and the identity holds for the
  -- continuous forcings, which are dense there.
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨H, hHc, hHi, hHG⟩ :=
    exists_continuous_setIntegral_norm_sub_le hG (ε := ε / (C + 1)) (by positivity)
  have hH := setIntegral_deriv_deriv_mul_inner_waveDuhamelSolution_of_continuous hφψ f g hHc hθ hT
    hθT hθ'T
  rw [setIntegral_mul_inner_waveDuhamelSolution_add_inner f g hHi hθ.continuous.continuousOn] at hH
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

omit [CompleteSpace F] in
/-- The pairing `∫ ⟪χ(x), h(x)⟫ dx` of a Schwartz function `χ` with `h ∈ L²` is `⟪χ, h⟫`. -/
private theorem integral_inner_eq_inner_toLp (χ : 𝓢(E, F)) (h : Lp F 2 (volume : Measure E)) :
    ∫ x, ⟪χ x, h x⟫ = ⟪χ.toLp 2, h⟫ := by
  rw [L2.inner_def]
  exact integral_congr_ae (by filter_upwards [χ.coeFn_toLp 2] with x hx; rw [hx])

/-- The distributional Laplacian of a Schwartz function in `L²` is the Laplacian in `L²`. -/
private theorem laplacian_toLp_eq_toLp_laplacian (χ : 𝓢(E, F)) :
    Δ ((χ.toLp 2 : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      (((Δ χ).toLp 2 : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  simp

omit [CompleteSpace F] in
/-- Against `ϑ(t) χ(x)` with `ϑ ∈ L^{q'}(μ)`, the pairings of `uᵢ : ℝ → L²` converge to those of
their limit `U : ℝ → L^r`, if `uᵢ(t) → U(t)` in `L^r` for `μ`-almost every `t` and `uᵢ → U` in
`L^q(μ; L^r_x)`, `1 ≤ q`. -/
private theorem tendsto_integral_mul_inner_toLp_of_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {μ : Measure ℝ}
    {u : ι → ℝ → Lp F 2 (volume : Measure E)} {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂μ, Tendsto (fun i ↦ eLpNorm (⇑(U t) - ⇑(u i t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(u i t)) r volume) q μ) l
      (𝓝 0))
    (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : MemLp ϑ q.conjExponent μ)
    (hm : ∀ i, AEStronglyMeasurable (fun t ↦ ⟪χ.toLp 2, u i t⟫) μ)
    (hi : ∀ i, Integrable (fun t ↦ ϑ t * ⟪χ.toLp 2, u i t⟫) μ) :
    Tendsto (fun i ↦ ∫ t, ϑ t * ⟪χ.toLp 2, u i t⟫ ∂μ) l
      (𝓝 (∫ t, ϑ t * ∫ x, ⟪χ x, U t x⟫ ∂volume ∂μ)) := by
  have := (ENNReal.HolderConjugate.conjExponent hq).symm
  have := (ENNReal.HolderConjugate.conjExponent (Fact.out : (1 : ℝ≥0∞) ≤ r)).symm
  simp_rw [← integral_inner_eq_inner_toLp χ] at hm hi ⊢
  exact tendsto_integral_mul_integral_inner_of_tendsto_eLpNorm_eLpNorm_sub
    (p := q.conjExponent) (r := r.conjExponent) hϑ (χ.memLp _)
    (ae_of_all _ fun t ↦ Lp.memLp (U t))
    (ae_of_all _ fun t i ↦ MemLp.integrable_inner_of_holderConjugate (q := 2) (q' := 2)
      (χ.memLp 2) (Lp.memLp _)) hm hi hae hlim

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
  -- Against `ϑ(t) χ(x)`, the pairings of the free waves converge to those of `U`.
  have hconv (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) (hϑc : HasCompactSupport ϑ) :
      Tendsto (fun i ↦ ∫ t, ϑ t * ⟪χ.toLp 2, waveDuhamelSolution F (f i) (g i) 0 t⟫) l
        (𝓝 (∫ t, ϑ t * ∫ x, ⟪χ x, U t x⟫)) := by
    have hcont (i : ι) : Continuous fun t ↦ ⟪χ.toLp 2, waveDuhamelSolution F (f i) (g i) 0 t⟫ :=
      continuous_const.inner (continuous_waveDuhamelSolution (f i) (g i) continuous_zero)
    exact tendsto_integral_mul_inner_toLp_of_tendsto hq hae hlim χ
      (hϑ.memLp_of_hasCompactSupport hϑc) (fun i ↦ (hcont i).aestronglyMeasurable)
      fun i ↦ (hϑ.mul (hcont i)).integrable_of_hasCompactSupport hϑc.mul_right
  have heq (i : ι) := integral_deriv_deriv_mul_inner_waveDuhamelSolution
    (laplacian_toLp_eq_toLp_laplacian φ) (f i) (g i)
    continuous_zero hθ hθc
  simp only [Pi.zero_apply, inner_zero_right, add_zero] at heq
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  exact tendsto_nhds_unique ((hconv φ (hθ'.continuous_deriv le_rfl) hθc.deriv.deriv).congr heq)
    (hconv (Δ φ) hθ.continuous hθc)

end Duhamel

/-! ### Limits of solutions with integrable forcing -/

section Limits

variable {ι : Type*} {q r : ℝ≥0∞} [Fact (1 ≤ r)] {T : ℝ}

/-- Against `ϑ(t) χ(x)` on `[0, T]`, the pairings of solutions with forcings integrable on `[0, T]`
converge to those of their limit `U` in `L^q(0, T; L^r_x)`, `1 ≤ q`. -/
private theorem tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution {l : Filter ι}
    [l.IsCountablyGenerated] (hq : 1 ≤ q) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc 0 T))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun i ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) l (𝓝 0))
    (χ : 𝓢(E, F)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) :
    Tendsto (fun i ↦ ∫ t in Set.Icc 0 T,
        ϑ t * ⟪χ.toLp 2 volume, waveDuhamelSolution F (f i) (g i) (G i) t⟫) l
      (𝓝 (∫ t in Set.Icc 0 T, ϑ t * ∫ x, ⟪χ x, U t x⟫)) := by
  have hcont (i : ι) : ContinuousOn
      (fun t ↦ ⟪χ.toLp 2 volume, waveDuhamelSolution F (f i) (g i) (G i) t⟫) (Set.Icc 0 T) :=
    continuousOn_const.inner (continuousOn_waveDuhamelSolution (f i) (g i) (hG i))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hϑ.continuousOn
  exact tendsto_integral_mul_inner_toLp_of_tendsto hq hae hlim χ
    (MemLp.of_bound hϑ.aestronglyMeasurable M (ae_restrict_of_forall_mem measurableSet_Icc hM))
    (fun i ↦ (hcont i).aestronglyMeasurable measurableSet_Icc)
    fun i ↦ integrableOn_mul_inner_waveDuhamelSolution _ _ (hG i) hϑ.continuousOn _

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
theorem tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution {l : Filter ι}
    [l.IsCountablyGenerated] (hq : 1 ≤ q) (hT : 0 ≤ T) {f g : ι → Lp F 2 (volume : Measure E)}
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
      hθ'T, setIntegral_mul_inner_waveDuhamelSolution_add_inner (f i) (g i) (hG i)
      hθ.continuous.continuousOn]
    ring
  have hθ'' : Continuous (deriv (deriv θ)) := (hθ.deriv' (n := 1)).continuous_deriv le_rfl
  simp_rw [heq]
  exact (tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution hq hG hae hlim φ hθ'').sub
    (tendsto_setIntegral_mul_inner_toLp_waveDuhamelSolution hq hG hae hlim (Δ φ) hθ.continuous)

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
theorem hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution [Countable ι]
    (hq : 1 ≤ q) (hT : 0 ≤ T) {f g : ι → Lp F 2 (volume : Measure E)}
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
    exact (waveDuhamelSolution_sum s f g fun i _ ↦
      intervalIntegrable_of_integrableOn_Icc (hG i) ht).symm
  have h := tendsto_add_setIntegral_mul_inner_of_tendsto_waveDuhamelSolution
    (l := atTop) (f := fun s : Finset ι ↦ ∑ i ∈ s, f i) (g := fun s ↦ ∑ i ∈ s, g i)
    (G := fun s ↦ ∑ i ∈ s, G i) hq hT (fun s ↦ integrable_finsetSum' s fun i _ ↦ hG i)
    (U := U) ?_ ?_ φ hθ hθT hθ'T
  · refine h.congr fun s ↦ ?_
    simp only [inner_sum, Finset.mul_sum, Finset.sum_apply]
    rw [integral_finsetSum s fun i _ ↦ integrableOn_mul_inner (hG i) hθ.continuous.continuousOn _,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htT
    simpa only [hsum _ htT] using ht
  · refine hlim.congr fun s ↦ eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t htT
    rw [hsum s htT]

/-- **Sums of series of solutions in mixed norm solve the wave equation in the sense of
distributions on `(0, T) × E`.** In the setting of
`TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`, let the `C²` function
`θ` vanish with its derivative at both `0` and `T`. Then the series of the forcing terms converges,
and the sum `U` satisfies `∂ₜ²U - ΔU = ∑ᵢ Gᵢ` tested against `θ(t) φ(x)`:

`∑ᵢ ∫₀ᵀ θ(t) ⟪φ, Gᵢ(t)⟫ dt`
`  = ∫₀ᵀ θ''(t) ∫ ⟪φ(x), U(t)(x)⟫ dx dt - ∫₀ᵀ θ(t) ∫ ⟪Δφ(x), U(t)(x)⟫ dx dt`. -/
theorem hasSum_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution [Countable ι]
    (hq : 1 ≤ q) (hT : 0 ≤ T) {f g : ι → Lp F 2 (volume : Measure E)}
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} (hG : ∀ i, IntegrableOn (G i) (Set.Icc 0 T))
    {U : ℝ → Lp F r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ι ↦
      eLpNorm (⇑(U t) - ⇑(∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) atTop
        (𝓝 0))
    (hlim : Tendsto (fun s : Finset ι ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0))
    (φ : 𝓢(E, F)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθ0 : θ 0 = 0) (hθ'0 : deriv θ 0 = 0)
    (hθT : θ T = 0) (hθ'T : deriv θ T = 0) :
    HasSum (fun i ↦ ∫ t in Set.Icc 0 T, θ t * ⟪φ.toLp 2 volume, G i t⟫)
      ((∫ t in Set.Icc 0 T, deriv (deriv θ) t * ∫ x, ⟪φ x, U t x⟫) -
        ∫ t in Set.Icc 0 T, θ t * ∫ x, ⟪(Δ φ) x, U t x⟫) := by
  simpa [hθ0, hθ'0] using hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution hq hT
    hG hae hlim φ hθ hθT hθ'T

end Limits

end TauCeti
