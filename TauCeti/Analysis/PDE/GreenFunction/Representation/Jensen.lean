/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Disk
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Kernel.Potential

/-!
# Green's representation on a disc and Jensen's formula

Let `D = ball c ρ ⊆ ℂ` be a disc of positive radius and `G(w, a) = planarGreenKernelDisk c ρ w a`
its Dirichlet Green kernel with pole `w`, evaluated at `a`. Let `v` be of class `C²` on a
neighbourhood of the closed disc, and let `h` be harmonic on `D`, continuous on the closed disc and
equal to `v` on the circle `∂D` (such an `h` exists by
`TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`). Then, for every `a` in
the closed disc,

`v(a) = h(a) - ∫_D G(w, a) Δv(w) dw`
(`TauCeti.eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`).

At the centre the kernel is `G(w, c) = (2π)⁻¹ log (ρ / ‖w - c‖)` and `h(c)` is the circle average
of `v` by the mean-value property, which gives **Jensen's formula** for `C²` functions,

`v(c) = circleAverage v c ρ - (2π)⁻¹ ∫_D log (ρ / ‖w - c‖) Δv(w) dw`
(`TauCeti.eq_circleAverage_sub_setIntegral_log_mul_laplacian`).

These are the representation formulas behind the exponential integrability of subharmonic
functions of one complex variable: the Laplacian of a subharmonic `v` is a nonnegative density,
Jensen's formula bounds its mass by `circleAverage v c ρ - v(c)`, and the representation writes
`v` as a harmonic function minus the Green potential of this density.

## The argument

For a bounded measurable `g` on `D`, the Green potential `q(a) = ∫_D G(w, a) g(w) dw`

* is continuous on the closed disc (`TauCeti.continuousOn_setIntegral_planarGreenKernelDisk_mul`):
  the truncations `min (G(w, a)) n` give potentials continuous in `a` by dominated convergence, and
  they converge to `q` uniformly on the closed disc, since
  `0 ≤ G(w, a) ≤ |Φ(a - w)| + C` (`TauCeti.abs_planarGreenKernelDisk_le`) and the tails of the
  locally integrable Newtonian kernel `Φ = TauCeti.planarNewtonianKernel` are uniformly small;
* vanishes on the circle, where the kernel vanishes
  (`TauCeti.setIntegral_planarGreenKernelDisk_mul_eq_zero`);
* has distributional Laplacian `-g` in `D`
  (`TauCeti.integral_laplacian_mul_setIntegral_planarGreenKernelDisk_mul`). Indeed
  `∫ G(w, a) Δφ(a) da = -φ(w)` for every test function `φ` on `D`
  (`TauCeti.integral_planarGreenKernelDisk_mul_laplacian`), because `G(w, ·)` is
  `Φ(· - w) + (2π)⁻¹ log ρ` plus a function harmonic in `D`
  (`TauCeti.harmonicAt_planarGreenKernelDisk_sub_newtonianKernel`), and Fubini's theorem for the
  symmetric kernel `G` (`MeasureTheory.Integrable.setIntegral_mul_integral_mul_comm`) moves the
  Laplacian onto the kernel.

So `v + q - h` is continuous on `D` and weakly harmonic there, hence harmonic by Weyl's lemma
(`TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn`). It is continuous on the closed disc and zero on the
circle, so it vanishes by the comparison principle (`TauCeti.SubharmonicOn.le_of_le_sphere`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, 2012, Chapter I, §4.B,
  Proposition 4.22, for the Green representation of subharmonic functions on balls.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.4.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
open Real (circleAverage circleAverage_congr_sphere)
open scoped Distributions

variable {c : ℂ} {ρ : ℝ}

/-! ### The kernel against bounded densities -/

section Potential

variable {g : ℂ → ℝ} {B : ℝ}

/-- The disk kernel with pole `w`, as a function of `w` at a fixed point `a`, is strongly
measurable. -/
private theorem aestronglyMeasurable_planarGreenKernelDisk_left (a : ℂ) {μ : Measure ℂ} :
    AEStronglyMeasurable (fun w ↦ planarGreenKernelDisk c ρ w a) μ :=
  ((measurable_planarGreenKernelDisk c ρ).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable

/-- The majorant `w ↦ |Φ(a - w)| + C` of the disk kernel is integrable on every disc. -/
private theorem integrableOn_abs_planarNewtonianKernel_sub_add (a : ℂ) (C : ℝ) :
    IntegrableOn (fun w ↦ |planarNewtonianKernel (a - w)| + C) (ball c ρ) := by
  have hN : IntegrableOn (fun w ↦ planarNewtonianKernel (a - w)) (closedBall c ρ) :=
    (locallyIntegrable_planarNewtonianKernel.comp_sub_left a).integrableOn_isCompact
      (isCompact_closedBall c ρ)
  exact (hN.mono_set ball_subset_closedBall).abs.add (integrableOn_const measure_ball_lt_top.ne)

/-- **The disk kernel against a bounded density is integrable.** For `a` in the closed disc and `g`
bounded and measurable on the disc, `w ↦ G(w, a) g(w)` is integrable on the disc. -/
theorem integrableOn_planarGreenKernelDisk_mul
    (hgm : AEStronglyMeasurable g (volume.restrict (ball c ρ)))
    (hgB : ∀ w ∈ ball c ρ, ‖g w‖ ≤ B) {a : ℂ} (ha : a ∈ closedBall c ρ) :
    IntegrableOn (fun w ↦ planarGreenKernelDisk c ρ w a * g w) (ball c ρ) := by
  refine ((integrableOn_abs_planarNewtonianKernel_sub_add a
    |(2 * Real.pi)⁻¹ * Real.log (2 * ρ)|).mul_const B).mono'
    ((aestronglyMeasurable_planarGreenKernelDisk_left a).mul hgm) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne a)]
    with w hw hwa
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (abs_planarGreenKernelDisk_le (mem_ball_iff_norm.1 hw).le
    (mem_closedBall_iff_norm.1 ha) fun h ↦ hwa h.symm) (hgB w hw) (norm_nonneg _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **The Green potential vanishes on the circle.** For `a` on the boundary circle,
`∫_D G(w, a) g(w) dw = 0`, since the kernel vanishes there. -/
theorem setIntegral_planarGreenKernelDisk_mul_eq_zero (g : ℂ → ℝ) {a : ℂ}
    (ha : a ∈ sphere c ρ) :
    ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w = 0 := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.2 hρ, Measure.restrict_empty, integral_zero_measure]
  · simp [planarGreenKernelDisk_eq_zero_of_norm_sub_eq hρ (mem_sphere_iff_norm.1 ha)]

/-- The truncated kernel `min (G(w, a)) n` against `g` is strongly measurable in `w`. -/
private theorem aestronglyMeasurable_min_planarGreenKernelDisk_mul
    (hgm : AEStronglyMeasurable g (volume.restrict (ball c ρ))) (a : ℂ) (n : ℕ) :
    AEStronglyMeasurable (fun w ↦ min (planarGreenKernelDisk c ρ w a) n * g w)
      (volume.restrict (ball c ρ)) :=
  ((((measurable_planarGreenKernelDisk c ρ).comp (measurable_id.prodMk measurable_const)).min
    measurable_const).aestronglyMeasurable).mul hgm

/-- Away from its pole the truncated kernel `min (G(w, a)) n` lies in `[0, n]`, so its product
with `g` is bounded by `n B` almost everywhere on the disc. -/
private theorem ae_norm_min_planarGreenKernelDisk_mul_le
    (hgB : ∀ w ∈ ball c ρ, ‖g w‖ ≤ B) (n : ℕ) {a : ℂ} (ha : a ∈ closedBall c ρ) :
    ∀ᵐ w ∂volume.restrict (ball c ρ), ‖min (planarGreenKernelDisk c ρ w a) n * g w‖ ≤ n * B := by
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne a)]
    with w hw hwa
  have h0 := planarGreenKernelDisk_nonneg (mem_ball_iff_norm.1 hw).le
    (mem_closedBall_iff_norm.1 ha) (Ne.symm hwa)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_min h0 (Nat.cast_nonneg n))]
  exact mul_le_mul (min_le_right _ _) (hgB w hw) (norm_nonneg _) (Nat.cast_nonneg n)

/-- The potentials of the truncated kernels `min (G(w, a)) n` are continuous on the closed disc:
the truncated kernel is bounded, and continuous in `a` away from the pole. -/
private theorem continuousOn_setIntegral_min_planarGreenKernelDisk_mul
    (hgm : AEStronglyMeasurable g (volume.restrict (ball c ρ)))
    (hgB : ∀ w ∈ ball c ρ, ‖g w‖ ≤ B) (n : ℕ) :
    ContinuousOn (fun a ↦ ∫ w in ball c ρ, min (planarGreenKernelDisk c ρ w a) n * g w)
      (closedBall c ρ) := by
  intro a ha
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ n * B)
    (Eventually.of_forall fun x ↦ aestronglyMeasurable_min_planarGreenKernelDisk_mul hgm x n)
    ?_ (integrableOn_const measure_ball_lt_top.ne) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ae_norm_min_planarGreenKernelDisk_mul_le hgB n hx
  · filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne a)]
      with w hw hwa
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ continuousAt_const)
    exact (differentiableAt_planarGreenKernelDisk (mem_ball_iff_norm.1 hw).le
      (mem_closedBall_iff_norm.1 ha) (Ne.symm hwa)).continuousAt.min continuousAt_const

/-- The tail `max (|Φ| + C - n) 0` of the Newtonian majorant, cut off to the disc `ball 0 r`, is
integrable. -/
private theorem integrable_indicator_max_abs_planarNewtonianKernel (r C : ℝ) (n : ℕ) :
    Integrable ((ball (0 : ℂ) r).indicator
      fun z ↦ max (|planarNewtonianKernel z| + C - n) 0) := by
  refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
  refine (integrableOn_abs_planarNewtonianKernel_sub_add (c := 0) (ρ := r) 0 (|C| + n)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), zero_sub, planarNewtonianKernel_neg]
  exact max_le (by linarith [le_abs_self C, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)

/-- The tails `max (|Φ| + C - n) 0` of the Newtonian majorant, cut off to the disc `ball 0 r`,
have integrals tending to zero. -/
private theorem tendsto_integral_indicator_max_abs_planarNewtonianKernel (r C : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ z, (ball (0 : ℂ) r).indicator
      (fun z ↦ max (|planarNewtonianKernel z| + C - n) 0) z) atTop (𝓝 0) := by
  have hint : IntegrableOn (fun z ↦ |planarNewtonianKernel z| + |C|) (ball (0 : ℂ) r) := by
    simpa only [zero_sub, planarNewtonianKernel_neg] using
      integrableOn_abs_planarNewtonianKernel_sub_add (c := 0) (ρ := r) 0 |C|
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n : ℕ ↦ (ball (0 : ℂ) r).indicator
      (fun z ↦ max (|planarNewtonianKernel z| + C - n) 0))
    (f := fun _ ↦ 0) _
    (fun n ↦ (integrable_indicator_max_abs_planarNewtonianKernel r C n).aestronglyMeasurable)
    (hint.integrable_indicator measurableSet_ball) (fun n ↦ ?_) ?_
  · simpa only [integral_zero] using h
  · refine Eventually.of_forall fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_eq_abs,
        abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self C, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
    · simp [indicator_of_notMem hz]
  · refine Eventually.of_forall fun z ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|planarNewtonianKernel z| + C⌉₊] with n hn
    have hle : |planarNewtonianKernel z| + C ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    by_cases hz : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hz, max_eq_right (by linarith)]
    · rw [indicator_of_notMem hz]

/-- The pointwise truncation error of the disk kernel is bounded by a tail of the Newtonian
majorant: for `a` in the closed disc and `w ≠ a` in the disc,
`G(w, a) - min (G(w, a)) n ≤ ψₙ(a - w)`, with `ψₙ = max (|Φ| + C - n) 0` on `ball 0 (2ρ)`. -/
private theorem sub_min_planarGreenKernelDisk_le {a w : ℂ}
    (ha : a ∈ closedBall c ρ) (hw : w ∈ ball c ρ) (hwa : w ≠ a) (n : ℕ) :
    planarGreenKernelDisk c ρ w a - min (planarGreenKernelDisk c ρ w a) n ≤
      (ball (0 : ℂ) (2 * ρ)).indicator (fun z ↦ max (|planarNewtonianKernel z| +
        |(2 * Real.pi)⁻¹ * Real.log (2 * ρ)| - n) 0) (a - w) := by
  have hw' := mem_ball_iff_norm.1 hw
  have ha' := mem_closedBall_iff_norm.1 ha
  have hmem : a - w ∈ ball (0 : ℂ) (2 * ρ) := by
    rw [mem_ball_zero_iff]
    calc ‖a - w‖ = ‖(a - c) - (w - c)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖a - c‖ + ‖w - c‖ := norm_sub_le _ _
      _ < 2 * ρ := by linarith
  have hGle := (le_abs_self _).trans (abs_planarGreenKernelDisk_le hw'.le ha' (Ne.symm hwa))
  rw [indicator_of_mem hmem]
  rcases le_total (planarGreenKernelDisk c ρ w a) n with h | h
  · rw [min_eq_left h, sub_self]
    exact le_max_right _ _
  · rw [min_eq_right h]
    exact le_max_of_le_left (by linarith)

/-- The truncation error of the Green potential: at every point of the closed disc,
`|q(a) - qₙ(a)| ≤ B ∫ ψₙ`, where `qₙ` is the potential of the truncated kernel
`min (G(w, a)) n` and `ψₙ` the tail of the Newtonian majorant. -/
private theorem norm_setIntegral_sub_setIntegral_min_le (hρ : 0 < ρ)
    (hgm : AEStronglyMeasurable g (volume.restrict (ball c ρ)))
    (hgB : ∀ w ∈ ball c ρ, ‖g w‖ ≤ B) (n : ℕ) {a : ℂ} (ha : a ∈ closedBall c ρ) :
    ‖(∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w) -
        ∫ w in ball c ρ, min (planarGreenKernelDisk c ρ w a) n * g w‖ ≤
      B * ∫ z, (ball (0 : ℂ) (2 * ρ)).indicator (fun z ↦ max (|planarNewtonianKernel z| +
        |(2 * Real.pi)⁻¹ * Real.log (2 * ρ)| - n) 0) z := by
  set ψ : ℂ → ℝ := (ball (0 : ℂ) (2 * ρ)).indicator fun z ↦
    max (|planarNewtonianKernel z| + |(2 * Real.pi)⁻¹ * Real.log (2 * ρ)| - n) 0
  have hψa : Integrable fun w ↦ B * ψ (a - w) :=
    ((integrable_indicator_max_abs_planarNewtonianKernel _ _ n).comp_sub_left a).const_mul B
  have hGn : IntegrableOn (fun w ↦ min (planarGreenKernelDisk c ρ w a) n * g w) (ball c ρ) :=
    (integrableOn_const measure_ball_lt_top.ne (C := (n : ℝ) * B)).mono'
      (aestronglyMeasurable_min_planarGreenKernelDisk_mul hgm a n)
      (ae_norm_min_planarGreenKernelDisk_mul_le hgB n ha)
  rw [← integral_sub (integrableOn_planarGreenKernelDisk_mul hgm hgB ha) hGn]
  calc _ ≤ ∫ w in ball c ρ, B * ψ (a - w) := by
        refine norm_integral_le_of_norm_le hψa.integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne a)]
          with w hw hwa
        rw [← sub_mul, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 (min_le_left _ _)), mul_comm]
        exact mul_le_mul (hgB w hw) (sub_min_planarGreenKernelDisk_le ha hw hwa n)
          (sub_nonneg.2 (min_le_left _ _)) ((norm_nonneg _).trans (hgB w hw))
    _ ≤ ∫ w, B * ψ (a - w) := by
        refine setIntegral_le_integral hψa (Eventually.of_forall fun w ↦ ?_)
        have hB : 0 ≤ B := (norm_nonneg _).trans (hgB c (mem_ball_self hρ))
        exact mul_nonneg hB (indicator_nonneg (fun _ _ ↦ le_max_right _ _) _)
    _ = B * ∫ z, ψ z := by rw [integral_const_mul, integral_sub_left_eq_self]

/-- **Continuity of the Green potential.** For `g` bounded and measurable on the disc, the Green
potential `a ↦ ∫_D G(w, a) g(w) dw` is continuous on the closed disc. -/
theorem continuousOn_setIntegral_planarGreenKernelDisk_mul
    (hgm : AEStronglyMeasurable g (volume.restrict (ball c ρ)))
    (hgB : ∀ w ∈ ball c ρ, ‖g w‖ ≤ B) :
    ContinuousOn (fun a ↦ ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w)
      (closedBall c ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact Set.Subsingleton.continuousOn (subsingleton_closedBall c hρ) _
  refine TendstoUniformlyOn.continuousOn (p := atTop) (F := fun (n : ℕ) a ↦
      ∫ w in ball c ρ, min (planarGreenKernelDisk c ρ w a) n * g w) ?_
    (Frequently.of_forall (continuousOn_setIntegral_min_planarGreenKernelDisk_mul hgm hgB))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim := (tendsto_integral_indicator_max_abs_planarNewtonianKernel (2 * ρ)
    |(2 * Real.pi)⁻¹ * Real.log (2 * ρ)|).const_mul B
  rw [mul_zero] at hlim
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn a ha
  rw [dist_eq_norm]
  exact (norm_setIntegral_sub_setIntegral_min_le hρ hgm hgB n ha).trans_lt hn

end Potential

/-! ### The distributional Laplacian of the Green potential -/

section Laplacian

/-- **The Green kernel inverts the Laplacian against test functions.** For a test function `φ`
supported in the disc and a pole `w` in the disc, `∫ G(w, a) Δφ(a) da = -φ(w)`: the
distributional Laplacian of `G(w, ·)` in the disc is `-δ_w`. -/
theorem integral_planarGreenKernelDisk_mul_laplacian {Ω : Opens ℂ}
    (hΩ : (Ω : Set ℂ) ⊆ ball c ρ) (φ : 𝓓(Ω, ℝ)) {w : ℂ} (hw : w ∈ ball c ρ) :
    ∫ a, planarGreenKernelDisk c ρ w a * Δ (φ : ℂ → ℝ) a = -(φ : ℂ → ℝ) w := by
  have hρ : 0 < ρ := pos_of_mem_ball hw
  have hφ : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hw' : ‖w - c‖ < ρ := mem_ball_iff_norm.1 hw
  -- The regular part `H = G(w, ·) - Φ(ρ⁻¹ • (· - w))` of the kernel is harmonic in the disc.
  set H : ℂ → ℝ := fun a ↦ planarGreenKernelDisk c ρ w a - planarNewtonianKernel (ρ⁻¹ • (a - w))
  have hH : HarmonicOnNhd H Ω := fun a ha ↦
    harmonicAt_planarGreenKernelDisk_sub_newtonianKernel hρ hw' (mem_ball_iff_norm.1 (hΩ ha))
  have hHi : Integrable fun a ↦ Δ (φ : ℂ → ℝ) a • H a :=
    φ.integrable_laplacian_smul le_top
      (hH.contDiffOn.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
  have hNi := integrable_laplacian_mul_planarNewtonianKernel_sub hφ φ.hasCompactSupport w
  have hΔi : Integrable (Δ (φ : ℂ → ℝ)) :=
    hφ.continuous_laplacian.integrable_of_hasCompactSupport φ.hasCompactSupport.laplacian
  -- Off the pole, `Φ(ρ⁻¹ • (a - w)) = Φ(a - w) + (2π)⁻¹ log ρ`.
  have hsplit : (fun a ↦ planarGreenKernelDisk c ρ w a * Δ (φ : ℂ → ℝ) a) =ᵐ[volume]
      fun a ↦ Δ (φ : ℂ → ℝ) a • H a + (Δ (φ : ℂ → ℝ) a * planarNewtonianKernel (a - w) +
        (2 * Real.pi)⁻¹ * Real.log ρ * Δ (φ : ℂ → ℝ) a) := by
    filter_upwards [volume.ae_ne w] with a ha
    have hN : planarNewtonianKernel (ρ⁻¹ • (a - w)) =
        planarNewtonianKernel (a - w) + (2 * Real.pi)⁻¹ * Real.log ρ := by
      rw [planarNewtonianKernel_def, planarNewtonianKernel_def, norm_inv_smul_of_nonneg hρ.le,
        Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 ha)) hρ.ne']
      ring
    simp only [H, smul_eq_mul, hN]
    ring
  have hNΔi : Integrable fun a ↦ Δ (φ : ℂ → ℝ) a * planarNewtonianKernel (a - w) +
      (2 * Real.pi)⁻¹ * Real.log ρ * Δ (φ : ℂ → ℝ) a := hNi.add (hΔi.const_mul _)
  rw [integral_congr_ae hsplit, integral_add hHi hNΔi,
    hH.integral_laplacian_smul_eq_zero φ, integral_add hNi (hΔi.const_mul _), integral_const_mul,
    integral_laplacian_mul_planarNewtonianKernel_sub hφ φ.hasCompactSupport w,
    integral_laplacian_eq_zero_of_hasCompactSupport hφ φ.hasCompactSupport]
  ring

variable {g : ℂ → ℝ}

/-- **The distributional Laplacian of the Green potential.** For `g` integrable on the disc, the
Green potential `q(a) = ∫_D G(w, a) g(w) dw` satisfies `∫ Δφ q = -∫ φ g` for every test
function `φ` supported in the disc: `-Δq = g` in the sense of distributions on the disc. -/
theorem integral_laplacian_mul_setIntegral_planarGreenKernelDisk_mul
    (hg : IntegrableOn g (ball c ρ)) {Ω : Opens ℂ} (hΩ : (Ω : Set ℂ) ⊆ ball c ρ)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ a, Δ (φ : ℂ → ℝ) a * ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w =
      -∫ w, (φ : ℂ → ℝ) w * g w := by
  have hφ : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hΔsupp : Function.support (Δ (φ : ℂ → ℝ)) ⊆ ball c ρ :=
    (subset_tsupport _).trans ((tsupport_laplacian_subset _).trans (φ.tsupport_subset.trans hΩ))
  have hφsupp : Function.support (φ : ℂ → ℝ) ⊆ ball c ρ :=
    (subset_tsupport _).trans (φ.tsupport_subset.trans hΩ)
  obtain ⟨C, hC⟩ :=
    hφ.continuous_laplacian.bounded_above_of_compact_support φ.hasCompactSupport.laplacian
  -- Fubini's theorem for the symmetric kernel `K x y = G(y, x)`.
  have hGf : Integrable (Function.uncurry fun x y ↦ planarGreenKernelDisk c ρ y x * g y)
      ((volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))) := by
    refine locallyIntegrable_planarNewtonianKernel.integrable_uncurry_mul_of_abs_le
      (G := fun x y ↦ planarGreenKernelDisk c ρ y x)
      (C := |(2 * Real.pi)⁻¹ * Real.log (2 * ρ)|) measurableSet_ball isBounded_ball
      ((measurable_planarGreenKernelDisk c ρ).comp measurable_swap).aestronglyMeasurable
      (fun x hx y hy hxy ↦ ?_) hg
    exact abs_planarGreenKernelDisk_le (mem_ball_iff_norm.1 hy).le
      (mem_closedBall_iff_norm.1 (ball_subset_closedBall hx)) hxy
  have key := Integrable.setIntegral_mul_integral_mul_comm hGf measurableSet_ball
    (fun x y ↦ planarGreenKernelDisk_comm c ρ y x)
    hφ.continuous_laplacian.aestronglyMeasurable hC hΔsupp
  calc ∫ a, Δ (φ : ℂ → ℝ) a * ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w
      = ∫ a in ball c ρ, Δ (φ : ℂ → ℝ) a *
          ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * g w :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha ↦ by
          rw [Function.notMem_support.1 fun h ↦ ha (hΔsupp h), zero_mul]).symm
    _ = ∫ x in ball c ρ, g x * ∫ a, planarGreenKernelDisk c ρ a x * Δ (φ : ℂ → ℝ) a :=
        key.symm
    _ = ∫ x in ball c ρ, g x * -(φ : ℂ → ℝ) x :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          simp only [planarGreenKernelDisk_comm c ρ _ x]
          rw [integral_planarGreenKernelDisk_mul_laplacian hΩ φ hx]
    _ = -∫ w, (φ : ℂ → ℝ) w * g w := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [Function.notMem_support.1 fun h ↦ hx (hφsupp h), neg_zero, mul_zero],
          ← integral_neg]
        simp only [mul_neg, mul_comm]

end Laplacian

/-! ### The representation formulas -/

section Representation

variable {v : ℂ → ℝ}

/-- **Green's representation formula on a disc.** Let `v` be `C²` on a neighbourhood of the closed
disc `closedBall c ρ`, and let `h` be harmonic on the open disc, continuous on the closed disc and
equal to `v` on the circle. Then at every point `a` of the closed disc

`v(a) = h(a) - ∫_D G(w, a) Δv(w) dw`,

where `G = TauCeti.planarGreenKernelDisk c ρ` is the Green kernel of the disc, with pole `w`. -/
theorem eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian
    (hv : ∀ x ∈ closedBall c ρ, ContDiffAt ℝ 2 v x) {h : ℂ → ℝ}
    (hh : HarmonicOnNhd h (ball c ρ)) (hhc : ContinuousOn h (closedBall c ρ))
    (hhv : EqOn h v (sphere c ρ)) {a : ℂ} (ha : a ∈ closedBall c ρ) :
    v a = h a - ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * Δ v w := by
  set q : ℂ → ℝ := fun a ↦ ∫ w in ball c ρ, planarGreenKernelDisk c ρ w a * Δ v w
  set Ω : Opens ℂ := ⟨ball c ρ, isOpen_ball⟩
  have hvc : ContinuousOn v (closedBall c ρ) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hv2 : ContDiffOn ℝ 2 v Ω := fun x hx ↦ (hv x (ball_subset_closedBall hx)).contDiffWithinAt
  have hΔc : ContinuousOn (Δ v) (closedBall c ρ) := fun x hx ↦
    (hv x hx).continuousAt_laplacian.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall c ρ).exists_bound_of_continuousOn hΔc
  have hΔm : AEStronglyMeasurable (Δ v) (volume.restrict (ball c ρ)) :=
    (hΔc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hΔB : ∀ w ∈ ball c ρ, ‖Δ v w‖ ≤ B := fun w hw ↦ hB w (ball_subset_closedBall hw)
  have hqc : ContinuousOn q (closedBall c ρ) :=
    continuousOn_setIntegral_planarGreenKernelDisk_mul hΔm hΔB
  -- `v + q` has distributional Laplacian `Δv - Δv = 0` in the disc.
  have hvq : WeaklyHarmonicOn volume Ω (fun x ↦ v x + q x) := by
    have hloc : LocallyIntegrableOn (fun x ↦ v x + q x) Ω volume :=
      ((hvc.add hqc).mono ball_subset_closedBall).locallyIntegrableOn measurableSet_ball
    refine weaklyHarmonicOn_iff.2 ⟨hloc, fun φ ↦ ?_⟩
    have hvi := φ.integrable_laplacian_smul (μ := volume) le_top
      ((hvc.mono ball_subset_closedBall).locallyIntegrableOn measurableSet_ball)
    have hqi := φ.integrable_laplacian_smul (μ := volume) le_top
      ((hqc.mono ball_subset_closedBall).locallyIntegrableOn measurableSet_ball)
    simp only [smul_add]
    rw [integral_add hvi hqi, hv2.integral_laplacian_smul_eq_integral_smul_laplacian φ]
    simp only [smul_eq_mul, q]
    rw [integral_laplacian_mul_setIntegral_planarGreenKernelDisk_mul
      ((hΔc.integrableOn_compact (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall)
      subset_rfl φ,
      add_neg_cancel]
  -- Hence `u = v + q - h` is harmonic in the disc, by Weyl's lemma.
  set u : ℂ → ℝ := fun x ↦ v x + q x - h x
  have huc : ContinuousOn u (closedBall c ρ) := (hvc.add hqc).sub hhc
  have hu : HarmonicOnNhd u (ball c ρ) :=
    (harmonicOnNhd_iff_weaklyHarmonicOn (huc.mono ball_subset_closedBall)).2
      (hvq.sub hh.weaklyHarmonicOn)
  -- `u` vanishes on the circle, so it vanishes on the closed disc.
  have hu0 : ∀ x ∈ sphere c ρ, u x = 0 := fun x hx ↦ by
    simp only [u, q, hhv hx, setIntegral_planarGreenKernelDisk_mul_eq_zero _ hx, add_zero,
      sub_self]
  have h₁ := hu.subharmonicOn.le_of_le_sphere huc (harmonicOnNhd_const 0) continuousOn_const
    (fun x hx ↦ (hu0 x hx).le) a ha
  have h₂ := hu.neg.subharmonicOn.le_of_le_sphere huc.neg (harmonicOnNhd_const 0)
    continuousOn_const (fun x hx ↦ by simp [hu0 x hx]) a ha
  simp only [u, Pi.neg_apply] at h₁ h₂
  linarith

/-- **Jensen's formula for `C²` functions.** If `v` is `C²` on a neighbourhood of the closed disc
`closedBall c ρ`, then its value at the centre is its circle average minus the logarithmic
potential of its Laplacian:

`v(c) = circleAverage v c ρ - (2π)⁻¹ ∫_D log (ρ / ‖w - c‖) Δv(w) dw`. -/
theorem eq_circleAverage_sub_setIntegral_log_mul_laplacian (hρ : 0 ≤ ρ)
    (hv : ∀ x ∈ closedBall c ρ, ContDiffAt ℝ 2 v x) :
    v c = circleAverage v c ρ -
      (2 * Real.pi)⁻¹ * ∫ w in ball c ρ, Real.log (ρ / ‖w - c‖) * Δ v w := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp
  obtain ⟨h, hh, hhc, hhv⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := c) (r := ρ) (g := v) fun x hx ↦
      (hv x (sphere_subset_closedBall hx)).continuousAt.continuousWithinAt
  have hmean : h c = circleAverage v c ρ := by
    have hcl : HarmonicContOnCl h (ball c |ρ|) := by
      rw [abs_of_pos hρ]
      exact ⟨hh, by rwa [closure_ball c hρ.ne']⟩
    rw [← hcl.circleAverage_eq]
    exact circleAverage_congr_sphere (by rwa [abs_of_pos hρ])
  rw [eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian hv hh hhc hhv
    (mem_closedBall_self hρ.le), hmean, ← integral_const_mul]
  simp only [planarGreenKernelDisk_center_right, mul_assoc]

end Representation

end TauCeti
