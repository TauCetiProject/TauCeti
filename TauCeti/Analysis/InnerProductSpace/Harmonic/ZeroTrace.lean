/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Comp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.SpecialFunctions.SmoothAbs

/-!
# Harmonic functions with zero Sobolev trace on the unit ball

Let `E` be a nontrivial finite-dimensional real inner product space with an additive Haar measure
`μ`. If a function `u` in `W^{1,p}_0` of the open unit ball, for some `p ≥ 1`, has a harmonic
representative `h`, then `u = 0` and `h` vanishes on the ball. This holds already at the
`W^{1,1}_0` endpoint.

## Main declaration

* `TauCeti.W1p0.eq_zero_and_eqOn_of_harmonicOnNhd_unitBall`: both the Sobolev function and its
  harmonic representative vanish.

## Implementation notes

By the finite-measure inclusion it suffices to treat `p = 1`. The smooth approximation
`TauCeti.smoothAbs 1` of the absolute value preserves zero trace and, composed with `h`, gives a
nonnegative subharmonic function `g`. Testing `g` against interior cutoffs of the torsion function
`1 - ‖z‖ ^ 2` and passing to the limit gives `∫ ⟪∇g, ∇(1 - ‖z‖²)⟫ ≤ 0` over the ball, while the
weak integration-by-parts identity of the zero-trace function gives
`∫ ⟪∇g, ∇(1 - ‖z‖²)⟫ = 2 dim E ∫ g`. Hence `∫ g = 0`, so `g`, and with it `h`, vanishes.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

private def positivePrimitive (m t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (m * s - 1)

private theorem hasDerivAt_positivePrimitive (m t : ℝ) :
    HasDerivAt (positivePrimitive m) (Real.smoothTransition (m * t - 1)) t := by
  have hc : Continuous fun s : ℝ ↦ Real.smoothTransition (m * s - 1) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt

private theorem contDiff_positivePrimitive (m : ℝ) : ContDiff ℝ 1 (positivePrimitive m) := by
  refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_positivePrimitive m t).differentiableAt, ?_⟩
  rw [show deriv (positivePrimitive m) = fun t ↦ Real.smoothTransition (m * t - 1) from
    funext fun t ↦ (hasDerivAt_positivePrimitive m t).deriv]
  exact Real.smoothTransition.continuous.comp (by fun_prop)

private theorem positivePrimitive_eq_zero {m t : ℝ} (hm : 0 ≤ m) (ht : m * t ≤ 1) :
    positivePrimitive m t = 0 := by
  unfold positivePrimitive
  calc
    _ = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      apply Real.smoothTransition.zero_of_nonpos
      rw [sub_nonpos]
      rcases mem_uIcc.mp hs with ⟨_, hst⟩ | ⟨_, hs₀⟩
      · exact (mul_le_mul_of_nonneg_left hst hm).trans ht
      · exact (mul_nonpos_of_nonneg_of_nonpos hm hs₀).trans zero_le_one
    _ = 0 := intervalIntegral.integral_zero

private theorem positivePrimitive_nonneg {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    0 ≤ positivePrimitive m t := by
  rcases le_or_gt 0 t with ht | ht
  · exact intervalIntegral.integral_nonneg ht (fun s _ ↦ Real.smoothTransition.nonneg _)
  · rw [positivePrimitive_eq_zero hm
      ((mul_nonpos_of_nonneg_of_nonpos hm ht.le).trans zero_le_one)]

variable {E : Type*} [NormedAddCommGroup E]

/-- The torsion function `1 - ‖z‖ ^ 2` of the unit ball. -/
private def ballTorsion (z : E) : ℝ := 1 - ‖z‖ ^ 2

private theorem ballTorsion_eq : (ballTorsion : E → ℝ) = (fun _ ↦ 1) - fun x ↦ ‖x‖ ^ 2 := rfl

private theorem ballTorsion_pos {z : E} (hz : z ∈ ball (0 : E) 1) : 0 < ballTorsion z :=
  sub_pos.2 (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero)

private def ballTorsionCutoff (n : ℕ) : E → ℝ :=
  positivePrimitive ((n : ℝ) + 1) ∘ ballTorsion

private theorem ballTorsionCutoff_nonneg (n : ℕ) (z : E) :
    0 ≤ ballTorsionCutoff n z :=
  positivePrimitive_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) (ballTorsion z)

variable [InnerProductSpace ℝ E]

private theorem contDiff_ballTorsion {n : WithTop ℕ∞} : ContDiff ℝ n (ballTorsion : E → ℝ) :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

private theorem contDiff_ballTorsionCutoff (n : ℕ) : ContDiff ℝ 1 (ballTorsionCutoff n : E → ℝ) :=
  (contDiff_positivePrimitive _).comp contDiff_ballTorsion

private theorem tsupport_ballTorsionCutoff_subset (n : ℕ) :
    tsupport (ballTorsionCutoff n : E → ℝ) ⊆ ball (0 : E) 1 := by
  have hclosed : IsClosed {z : E | 1 ≤ ((n : ℝ) + 1) * ballTorsion z} :=
    isClosed_le continuous_const (continuous_const.mul (contDiff_ballTorsion (n := 0)).continuous)
  have hsupport : Function.support (ballTorsionCutoff n : E → ℝ) ⊆
      {z | 1 ≤ ((n : ℝ) + 1) * ballTorsion z} := by
    intro z hz
    exact le_of_not_gt fun h ↦ hz (positivePrimitive_eq_zero (by positivity) h.le)
  have hset := closure_minimal hsupport hclosed
  intro z hz
  have hz₁ := hset hz
  have hτ : 0 < ballTorsion z := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n : ℝ) + 1) h
    exact (not_lt_of_ge hz₁) (h'.trans_lt zero_lt_one)
  rw [mem_ball_zero_iff]
  unfold ballTorsion at hτ
  nlinarith [norm_nonneg z]

variable [FiniteDimensional ℝ E]

private theorem laplacian_ballTorsion (z : E) :
    Δ (ballTorsion : E → ℝ) z = -(2 * Module.finrank ℝ E) := by
  rw [ballTorsion_eq, contDiffAt_const.laplacian_sub (contDiff_norm_sq ℝ).contDiffAt,
    laplacian_const, Pi.zero_apply, laplacian_norm_sq, zero_sub]

private theorem gradient_ballTorsionCutoff (n : ℕ) (z : E) :
    ∇ (ballTorsionCutoff n) z =
      Real.smoothTransition (((n : ℝ) + 1) * ballTorsion z - 1) • ∇ ballTorsion z := by
  have hD := (contDiff_ballTorsion (E := E) (n := 1)).differentiable one_ne_zero z
  exact ((hasDerivAt_positivePrimitive _ _).comp_hasGradientAt
    (hD.hasFDerivAt.hasGradientAt)).gradient

private theorem tendsto_gradient_ballTorsionCutoff {z : E} (hz : z ∈ ball (0 : E) 1) :
    Tendsto (fun n ↦ ∇ (ballTorsionCutoff n) z) atTop (𝓝 (∇ ballTorsion z)) := by
  have he : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ballTorsion z) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
      (ballTorsion_pos hz)
  apply tendsto_const_nhds.congr'
  filter_upwards [he.eventually_ge_atTop (2 : ℝ)] with n hn
  rw [gradient_ballTorsionCutoff, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

private theorem norm_gradient_ballTorsion_le {z : E} (hz : z ∈ ball (0 : E) 1) :
    ‖∇ ballTorsion z‖ ≤ 2 := by
  rw [ballTorsion_eq, gradient_sub (differentiableAt_const (1 : ℝ))
    ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero z), gradient_fun_const, zero_sub,
    norm_neg]
  have hg := gradient_norm_sq_sub (0 : E) z
  simp only [sub_zero] at hg
  rw [hg, norm_smul, Real.norm_two]
  exact mul_le_of_le_one_right (by norm_num) (mem_ball_zero_iff.mp hz).le

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Almost-everywhere statements on the unit ball do not depend on whether it is written as
`unitBallOpens E` or as `ball 0 1`. -/
private theorem ae_restrict_unitBallOpens :
    ae (μ.restrict (unitBallOpens E : Set E)) = ae (μ.restrict (ball (0 : E) 1)) := by
  rw [coe_unitBallOpens]

private theorem integral_inner_gradient_ballTorsionCutoff_nonpos
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g (ball 0 1))
    (hΔ : ∀ z ∈ ball (0 : E) 1, 0 ≤ Δ g z) (n : ℕ) :
    ∫ z in ball (0 : E) 1, ⟪∇ g z, ∇ (ballTorsionCutoff n) z⟫_ℝ ∂μ ≤ 0 := by
  have hs := tsupport_ballTorsionCutoff_subset (E := E) n
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))
  have hi := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ)
    (fun z hz ↦ hg.contDiffAt (isOpen_ball.mem_nhds (hs hz))) (contDiff_ballTorsionCutoff n) hc
  rw [← integral_indicator measurableSet_ball]
  calc
    _ = ∫ z, ⟪∇ g z, ∇ (ballTorsionCutoff n) z⟫_ℝ ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : E) 1
      · exact indicator_of_mem hz _
      · have he := (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hz (hs h))).gradient_eq
        rw [indicator_of_notMem hz, he,
          show ∇ (0 : E → ℝ) z = 0 from gradient_fun_const z (0 : ℝ), inner_zero_right]
    _ = -∫ z, ballTorsionCutoff n z * Δ g z ∂μ := hi
    _ ≤ 0 := neg_nonpos.2 <| integral_nonneg fun z ↦ by
      by_cases hz : z ∈ ball (0 : E) 1
      · exact mul_nonneg (ballTorsionCutoff_nonneg n z) (hΔ z hz)
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hs h)), zero_mul]
        exact le_rfl

private theorem integral_inner_gradient_ballTorsion_nonpos
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g (ball 0 1))
    (hΔ : ∀ z ∈ ball (0 : E) 1, 0 ≤ Δ g z)
    (hint : IntegrableOn (∇ g) (ball 0 1) μ) :
    ∫ z in ball (0 : E) 1, ⟪∇ g z, ∇ ballTorsion z⟫_ℝ ∂μ ≤ 0 := by
  let F : ℕ → E → ℝ := fun n z ↦ ⟪∇ g z, ∇ (ballTorsionCutoff n) z⟫_ℝ
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (μ.restrict (ball 0 1)) :=
    hint.aestronglyMeasurable.inner
      ((contDiff_ballTorsionCutoff n).continuous_gradient one_ne_zero).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ z ∂μ.restrict (ball 0 1), ‖F n z‖ ≤ ‖∇ g z‖ * 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    refine (abs_real_inner_le_norm (∇ g z) (∇ (ballTorsionCutoff n) z)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [gradient_ballTorsionCutoff, norm_smul,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      (norm_gradient_ballTorsion_le hz)
  have hlim : ∀ᵐ z ∂μ.restrict (ball 0 1),
      Tendsto (fun n ↦ F n z) atTop (𝓝 ⟪∇ g z, ∇ ballTorsion z⟫_ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact tendsto_const_nhds.inner (tendsto_gradient_ballTorsionCutoff hz)
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence _ hF
    (hint.norm.mul_const 2) hbound hlim)
    (Eventually.of_forall (integral_inner_gradient_ballTorsionCutoff_nonpos hg hΔ))

private theorem integral_inner_gradient_ballTorsion_w1p0
    (u : W1p0 μ (unitBallOpens E) 1) :
    ∫ z in ball (0 : E) 1, ⟪W1p.gradient (u : W1p μ (unitBallOpens E) 1) z, ∇ ballTorsion z⟫_ℝ ∂μ
      = 2 * Module.finrank ℝ E *
        ∫ z in ball (0 : E) 1, W1p.value (u : W1p μ (unitBallOpens E) 1) z ∂μ := by
  let χ : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  let φ : TestFunction (⊤ : Opens E) ℝ ⊤ := ⟨fun z ↦ χ z * ballTorsion z,
    χ.contDiff.mul contDiff_ballTorsion, χ.hasCompactSupport.mul_right, Set.subset_univ _⟩
  have hφ {z : E} (hz : z ∈ ball (0 : E) 1) :
      (φ : E → ℝ) =ᶠ[𝓝 z] ballTorsion :=
    (χ.eventuallyEq_one_of_mem_ball (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hz)).mono
      (fun x hx ↦ by rw [TestFunction.coe_mk, show χ x = 1 from hx, one_mul])
  let U : E → ℝ := W1p.value (u : W1p μ (unitBallOpens E) 1)
  let G : E → E := W1p.gradient (u : W1p μ (unitBallOpens E) 1)
  have hweak := (W1p0.hasWeakFDerivOn_indicator le_top u)
    |>.integral_laplacian_smul_eq_neg_integral_inner φ
  simp only [coe_unitBallOpens] at hweak
  have hleft :
      (∫ z, Δ (φ : E → ℝ) z • (ball (0 : E) 1).indicator U z ∂μ) =
        ∫ z in ball (0 : E) 1, -(2 * Module.finrank ℝ E : ℝ) * U z ∂μ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : E) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, smul_eq_mul,
        (laplacian_congr_nhds (hφ hz)).eq_of_nhds, laplacian_ballTorsion]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]
  have hright :
      (∫ z, ⟪∇ (φ : E → ℝ) z, (ball (0 : E) 1).indicator G z⟫_ℝ ∂μ) =
        ∫ z in ball (0 : E) 1, ⟪G z, ∇ ballTorsion z⟫_ℝ ∂μ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : E) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, (hφ hz).gradient_eq, real_inner_comm]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, inner_zero_right]
  rw [hleft, hright, integral_const_mul] at hweak
  linarith

private theorem ae_eq_zero_of_nonneg_subharmonic_zeroTrace [Nontrivial E]
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g (ball 0 1))
    (hΔ : ∀ z ∈ ball (0 : E) 1, 0 ≤ Δ g z) (h₀ : ∀ z ∈ ball (0 : E) 1, 0 ≤ g z)
    (u : W1p0 μ (unitBallOpens E) 1)
    (hu : W1p.value (u : W1p μ (unitBallOpens E) 1) =ᵐ[μ.restrict (ball 0 1)] g) :
    g =ᵐ[μ.restrict (ball (0 : E) 1)] 0 := by
  have hg₁ : ContDiffOn ℝ 1 g (unitBallOpens E : Set E) := by
    rw [coe_unitBallOpens]
    exact hg.of_le (by norm_num)
  have hgrad : W1p.gradient (u : W1p μ (unitBallOpens E) 1) =ᵐ[μ.restrict (ball 0 1)] ∇ g :=
    (W1p.gradient_ae_eq_of_contDiffOn (u : W1p μ (unitBallOpens E) 1) hg₁
      (hu.filter_mono ae_restrict_unitBallOpens.le)).filter_mono ae_restrict_unitBallOpens.ge
  have hgradInt : IntegrableOn (∇ g) (unitBallOpens E : Set E) μ :=
    memLp_one_iff_integrable.mp <| MemLp.ae_eq (hgrad.filter_mono ae_restrict_unitBallOpens.le)
      (Lp.memLp (W1p.gradient (u : W1p μ (unitBallOpens E) 1)))
  rw [coe_unitBallOpens] at hgradInt
  have hI₁ := integral_inner_gradient_ballTorsion_nonpos hg hΔ hgradInt
  have hI₂ := integral_inner_gradient_ballTorsion_w1p0 u
  rw [integral_congr_ae (hgrad.mono fun z hz ↦ by rw [hz]), integral_congr_ae hu] at hI₂
  have hnonneg : 0 ≤ᵐ[μ.restrict (ball (0 : E) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using h₀ z hz
  have hInt : IntegrableOn g (unitBallOpens E : Set E) μ :=
    memLp_one_iff_integrable.mp <| MemLp.ae_eq (hu.filter_mono ae_restrict_unitBallOpens.le)
      (Lp.memLp (W1p.value (u : W1p μ (unitBallOpens E) 1)))
  rw [coe_unitBallOpens] at hInt
  have hd : (0 : ℝ) < 2 * Module.finrank ℝ E := by positivity [Module.finrank_pos (R := ℝ) (M := E)]
  apply (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp
  exact le_antisymm (nonpos_of_mul_nonpos_right (hI₂ ▸ hI₁) hd) (integral_nonneg_of_ae hnonneg)

private theorem ae_eq_zero_of_harmonic_zeroTrace_one [Nontrivial E]
    {h : E → ℝ} (hh : HarmonicOnNhd h (ball 0 1)) (u : W1p0 μ (unitBallOpens E) 1)
    (hu : W1p.value (u : W1p μ (unitBallOpens E) 1) =ᵐ[μ.restrict (ball 0 1)] h) :
    h =ᵐ[μ.restrict (ball (0 : E) 1)] 0 := by
  have hF : ContDiff ℝ 2 (smoothAbs 1) := contDiff_smoothAbs one_ne_zero
  have hF₁ : ContDiff ℝ 1 (smoothAbs 1) := hF.of_le (by norm_num)
  have hF₀ : smoothAbs 1 0 = 0 := smoothAbs_zero_right zero_le_one
  have hF' (s : ℝ) : ‖deriv (smoothAbs 1) s‖₊ ≤ 1 :=
    NNReal.coe_le_coe.mp (abs_deriv_smoothAbs_le_one 1 s)
  have hcomp := W1p.contDiffComp_mem_w1p0Submodule ENNReal.one_ne_top hF₁ hF' hF₀ u.property
  have hv : W1p.value (W1p.contDiffComp ENNReal.one_ne_top hF₁ hF' hF₀
      (u : W1p μ (unitBallOpens E) 1)) =ᵐ[μ.restrict (ball 0 1)] smoothAbs 1 ∘ h := by
    have : W1p.value (W1p.contDiffComp ENNReal.one_ne_top hF₁ hF' hF₀
        (u : W1p μ (unitBallOpens E) 1)) =ᵐ[μ.restrict (ball 0 1)]
          smoothAbs 1 ∘ W1p.value (u : W1p μ (unitBallOpens E) 1) :=
      (W1p.value_contDiffComp_ae ENNReal.one_ne_top hF₁ hF' hF₀
        (u : W1p μ (unitBallOpens E) 1)).filter_mono ae_restrict_unitBallOpens.ge
    exact this.trans (hu.fun_comp (smoothAbs 1))
  have hg : ContDiffOn ℝ 2 (smoothAbs 1 ∘ h) (ball 0 1) :=
    hF.contDiffOn.comp (fun z hz ↦ (hh z hz).1.contDiffWithinAt) (mapsTo_univ _ _)
  have hΔ (z : E) (hz : z ∈ ball (0 : E) 1) : 0 ≤ Δ (smoothAbs 1 ∘ h) z := by
    rw [(hh z hz).laplacian_comp hF.contDiffAt]
    exact mul_nonneg (deriv_deriv_smoothAbs_nonneg 1 (h z)) (sq_nonneg _)
  filter_upwards [ae_eq_zero_of_nonneg_subharmonic_zeroTrace hg hΔ
      (fun z _ ↦ smoothAbs_nonneg 1 (h z)) ⟨_, hcomp⟩ hv] with z hz using
    (smoothAbs_eq_zero_iff zero_le_one (h z)).mp hz

/-- Let `u ∈ W^{1,p}_0` of the open unit ball of a nontrivial finite-dimensional real inner product
space, with `p ≥ 1`. If `u` agrees almost everywhere with a function `h` that is harmonic on the
ball, then `u = 0` and `h` vanishes on the ball. -/
theorem W1p0.eq_zero_and_eqOn_of_harmonicOnNhd_unitBall [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {h : E → ℝ} (hh : HarmonicOnNhd h (ball 0 1)) (u : W1p0 μ (unitBallOpens E) p)
    (hu : W1p.value (u : W1p μ (unitBallOpens E) p) =ᵐ[μ.restrict (ball 0 1)] h) :
    u = 0 ∧ EqOn h 0 (ball 0 1) := by
  have : IsFiniteMeasure (μ.restrict (unitBallOpens E : Set E)) :=
    isFiniteMeasure_restrict.2 (coe_unitBallOpens E ▸ isBounded_ball.measure_lt_top.ne)
  let v := W1p0.ofExponentLEL (Fact.out : 1 ≤ p) u
  have hv : W1p.value (v : W1p μ (unitBallOpens E) 1) =ᵐ[μ.restrict (ball 0 1)] h := by
    rw [W1p0.coe_ofExponentLEL, W1p.coeFn_value_ofExponentLE]
    exact hu
  have hzero := ae_eq_zero_of_harmonic_zeroTrace_one hh v hv
  refine ⟨Subtype.ext (W1p.ext_value (Lp.ext ?_)),
    Measure.eqOn_open_of_ae_eq hzero isOpen_ball
      (fun z hz ↦ (hh z hz).1.continuousAt.continuousWithinAt) continuousOn_const⟩
  -- Both sides are `L^p` classes on the ball; compare representatives.
  rw [Submodule.coe_zero, W1p.value_zero]
  exact ((hu.trans hzero).filter_mono ae_restrict_unitBallOpens.le).trans
    (Lp.coeFn_zero ℝ p (μ.restrict (unitBallOpens E : Set E))).symm

end TauCeti
