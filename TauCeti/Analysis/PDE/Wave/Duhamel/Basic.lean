/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Energy
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Duhamel's formula for the forced wave equation on `L²`

For initial displacement `f`, velocity `g`, and forcing `G`, the wave propagators give
the solution at time `t` as

`u(t) = cos(tD) f + D⁻¹ sin(tD) g + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds`,
where `D = √(-Δ)`. A strong solution agrees with this expression at time `t` if its domain contains
the interval between `0` and `t` and the forcing is integrable on that interval
(`TauCeti.IsWaveSolutionOn.eq_waveDuhamelSolution`).

The formula is additive for integrable Duhamel terms and unchanged by almost-everywhere
modification of the forcing between `0` and `t`. The pointwise norm estimate
`TauCeti.norm_waveDuhamelSolution_le` controls the forcing contribution by the integral of
`|t - s| ‖G(s)‖`. This gives Lipschitz dependence on the forcing in `L¹` over bounded time
intervals and time continuity for locally integrable forcing
(`TauCeti.continuous_waveDuhamelSolution_of_locallyIntegrable`). The weak differential
equation and its distributional tests are proved in `TauCeti.Analysis.PDE.Wave.WeakSolution`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Chapter 2 (the Fourier solution of the wave equation and
  Duhamel's formula).
* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Birkhäuser, 2011, Section 3.14 (cosine and sine families).
-/

public section

noncomputable section

open scoped Topology ENNReal Interval
open MeasureTheory Filter

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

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

/-- **Superposition**: for integrable propagated forcings, the solution at time `t` is
additive in the data and the forcing. -/
theorem waveDuhamelSolution_add (f₁ f₂ g₁ g₂ : Lp F 2 (volume : Measure E))
    {G₁ G₂ : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ}
    (hG₁ : IntervalIntegrable (fun s ↦ waveSinPropagator F (t - s) (G₁ s)) volume 0 t)
    (hG₂ : IntervalIntegrable (fun s ↦ waveSinPropagator F (t - s) (G₂ s)) volume 0 t) :
    waveDuhamelSolution F (f₁ + f₂) (g₁ + g₂) (G₁ + G₂) t =
      waveDuhamelSolution F f₁ g₁ G₁ t + waveDuhamelSolution F f₂ g₂ G₂ t := by
  simp only [waveDuhamelSolution_def, map_add, Pi.add_apply,
    intervalIntegral.integral_add hG₁ hG₂]
  abel

/-- Every `L²` Fourier multiplier commutes with the solution: for an integrable Duhamel
integrand, applying the multiplier at time `t` gives the solution with the multiplier applied to
the data and forcing. -/
theorem fourierMultiplierCLM_waveDuhamelSolution (m : Lp ℂ ∞ (volume : Measure E))
    (f g : Lp F 2 (volume : Measure E)) {G : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ}
    (hG : IntervalIntegrable (fun s ↦ waveSinPropagator F (t - s) (G s)) volume 0 t) :
    Lp.fourierMultiplierCLM F m (waveDuhamelSolution F f g G t) =
      waveDuhamelSolution F (Lp.fourierMultiplierCLM F m f) (Lp.fourierMultiplierCLM F m g)
        (fun s ↦ Lp.fourierMultiplierCLM F m (G s)) t := by
  rw [waveDuhamelSolution_def, waveDuhamelSolution_def, map_add, map_add,
    fourierMultiplierCLM_waveCosPropagator_apply, fourierMultiplierCLM_waveSinPropagator_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hG]
  simp_rw [fourierMultiplierCLM_waveSinPropagator_apply]

/-- The **a priori bound** `‖u(t)‖ ≤ ‖f‖ + |t| ‖g‖ + |∫₀ᵗ |t - s| ‖G(s)‖ ds|`, for `|t - s| ‖G(s)‖`
integrable between `0` and `t`. -/
theorem norm_waveDuhamelSolution_le (f g : Lp F 2 (volume : Measure E))
    {G : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ}
    (hG : IntervalIntegrable (fun s ↦ |t - s| * ‖G s‖) volume 0 t) :
    ‖waveDuhamelSolution F f g G t‖ ≤
      ‖f‖ + |t| * ‖g‖ + |∫ s in (0 : ℝ)..t, |t - s| * ‖G s‖| := by
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact ((waveCosPropagator F t).le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_waveCosPropagator_le t))
  · exact ((waveSinPropagator F t).le_opNorm g).trans
      (by gcongr; exact norm_waveSinPropagator_le t)
  · refine intervalIntegral.norm_integral_le_abs_of_norm_le (Eventually.of_forall fun s ↦ ?_) hG
    exact ((waveSinPropagator F (t - s)).le_opNorm _).trans
      (by gcongr; exact norm_waveSinPropagator_le _)

/-- The **a priori bound** `‖u(t)‖ ≤ ‖f‖ + |t| ‖g‖ + |t| ∫_{Ι 0 t} ‖G(s)‖ ds`, for `‖G‖`
integrable between `0` and `t`. -/
theorem norm_waveDuhamelSolution_le_mul_setIntegral (f g : Lp F 2 (volume : Measure E))
    {G : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ}
    (hG : IntervalIntegrable (fun s ↦ ‖G s‖) volume 0 t) :
    ‖waveDuhamelSolution F f g G t‖ ≤ ‖f‖ + |t| * ‖g‖ + |t| * ∫ s in Ι 0 t, ‖G s‖ := by
  have hG' : Integrable (fun s ↦ |t| * ‖G s‖) (volume.restrict (Ι 0 t)) :=
    (intervalIntegrable_iff.1 hG).const_mul _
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
  exact (norm_waveDuhamelSolution_le f g
    (hG.continuousOn_mul (by fun_prop : Continuous fun s ↦ |t - s|).continuousOn)).trans
      (add_le_add le_rfl h)

/-- Forcings agreeing almost everywhere between `0` and `t` give the same solution at `t`. -/
theorem waveDuhamelSolution_congr_ae (f g : Lp F 2 (volume : Measure E))
    {G₁ G₂ : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ}
    (h : G₁ =ᵐ[volume.restrict (Ι 0 t)] G₂) :
    waveDuhamelSolution F f g G₁ t = waveDuhamelSolution F f g G₂ t := by
  rw [waveDuhamelSolution_def, waveDuhamelSolution_def,
    intervalIntegral.integral_congr_ae_restrict
      (h.mono fun s hs ↦ congrArg (waveSinPropagator F (t - s)) hs)]

/-- **Superposition** for finite families: for integrable propagated forcings, the
solution at time `t` with the summed data and forcing is the sum of the solutions. -/
theorem waveDuhamelSolution_sum {ι : Type*} (s : Finset ι) (f g : ι → Lp F 2 (volume : Measure E))
    {G : ι → ℝ → Lp F 2 (volume : Measure E)} {t : ℝ}
    (hG : ∀ i ∈ s, IntervalIntegrable (fun τ ↦ waveSinPropagator F (t - τ) (G i τ)) volume 0 t) :
    waveDuhamelSolution F (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, G i) t =
      ∑ i ∈ s, waveDuhamelSolution F (f i) (g i) (G i) t := by
  simp only [waveDuhamelSolution_def, map_sum, Finset.sum_apply,
    intervalIntegral.integral_finsetSum hG,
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
    integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le ht]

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

/-- A strong solution of `∂ₜ²u - Δu = G` on a set of times containing the interval from `0` to
`t`, with `G` integrable between `0` and `t`, is given at time `t` by Duhamel's formula with the
data `u(0)` and `u'(0)`. -/
theorem IsWaveSolutionOn.eq_waveDuhamelSolution {u u' u'' G : ℝ → Lp F 2 (volume : Measure E)}
    {s : Set ℝ} (hu : IsWaveSolutionOn u u' u'' G s) {t : ℝ} (ht : Set.uIcc 0 t ⊆ s)
    (hG : IntervalIntegrable G volume 0 t) :
    u t = waveDuhamelSolution F (u 0) (u' 0) G t := by
  rw [(hu.mono ht).eq_waveCosPropagator_add_waveSinPropagator_add_integral
    Set.left_mem_uIcc Set.right_mem_uIcc hG, sub_zero,
    waveDuhamelSolution_def]

variable {G : ℝ → Lp F 2 (volume : Measure E)}

/-- For continuous forcing, the solution is continuous in time with values in `L²`. -/
theorem continuous_waveDuhamelSolution (f g : Lp F 2 (volume : Measure E)) (hG : Continuous G) :
    Continuous (waveDuhamelSolution F f g G) :=
  ((continuous_waveCosPropagator_apply f).add (continuous_waveSinPropagator_apply g)).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
      (f := fun t s ↦ waveSinPropagator F (t - s) (G s)) (continuous_waveSinPropagator_sub_prod hG)
      continuous_id)

/-- The solution depends Lipschitz continuously on the forcing: for forcings `G₁` and `G₂`
integrable between `0` and `t`, `‖u₁(t) - u₂(t)‖ ≤ |t| ∫_{Ι 0 t} ‖G₁(s) - G₂(s)‖ ds`. -/
theorem norm_waveDuhamelSolution_sub_waveDuhamelSolution_le (f g : Lp F 2 (volume : Measure E))
    {G₁ G₂ : ℝ → Lp F 2 (volume : Measure E)} {t : ℝ} (hG₁ : IntervalIntegrable G₁ volume 0 t)
    (hG₂ : IntervalIntegrable G₂ volume 0 t) :
    ‖waveDuhamelSolution F f g G₁ t - waveDuhamelSolution F f g G₂ t‖ ≤
      |t| * ∫ s in Ι 0 t, ‖G₁ s - G₂ s‖ := by
  have h := waveDuhamelSolution_add (F := F) (G₁ := G₂) (G₂ := G₁ - G₂) f 0 g 0
    hG₂.waveSinPropagator_sub_apply (hG₁.sub hG₂).waveSinPropagator_sub_apply
  rw [add_zero, add_zero, show G₂ + (G₁ - G₂) = G₁ by abel] at h
  rw [h, add_sub_cancel_left]
  simpa using norm_waveDuhamelSolution_le_mul_setIntegral (F := F) (G := G₁ - G₂) 0 0
    (hG₁.sub hG₂).norm

/-- On `[a, b] ∋ 0`, the solution depends only on the forcing on `[a, b]`: it agrees with the
solution with the forcing `1_{[a, b]} G`. -/
theorem waveDuhamelSolution_indicator_Icc (f g : Lp F 2 (volume : Measure E)) {a b t : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (ht : t ∈ Set.Icc a b) :
    waveDuhamelSolution F f g ((Set.Icc a b).indicator G) t = waveDuhamelSolution F f g G t :=
  waveDuhamelSolution_congr_ae f g (ae_restrict_of_forall_mem measurableSet_uIoc fun _ hs ↦
    Set.indicator_of_mem (Set.uIcc_subset_Icc ⟨ha, hb⟩ ht (Set.uIoc_subset_uIcc hs)) G)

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

end TauCeti
