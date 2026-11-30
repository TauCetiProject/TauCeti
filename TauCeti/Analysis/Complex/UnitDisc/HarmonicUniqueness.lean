/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Comp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.SpecialFunctions.SmoothAbs

/-!
# Uniqueness for harmonic representatives with zero Sobolev trace on the disc

A harmonic representative of a zero-trace planar Sobolev function vanishes on the disc. The
proof uses the finite-measure inclusion into `W^{1,1}_0`. A smooth convex approximation to the
absolute value preserves zero trace and is subharmonic after composition. Testing with cutoffs
of `1 - ‖z‖²` and integrating by parts gives zero integral of this nonnegative function.

* `TauCeti.W1p0.eq_zero_and_eqOn_of_harmonicOnNhd_unitBall` gives both the vanishing Sobolev jet
  and the pointwise vanishing of its harmonic representative.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

private theorem deriv_deriv_smoothAbs_one_nonneg (t : ℝ) :
    0 ≤ deriv (deriv (smoothAbs 1)) t := by
  simp only [funext (deriv_smoothAbs 1), one_pow]
  have hpos : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hd : HasDerivAt (fun x : ℝ ↦ x / √(x ^ 2 + 1)) _ t :=
    (hasDerivAt_id t).div (Real.hasDerivAt_sqrt_sq_add (p := 1) t (by positivity)) hpos.ne'
  rw [hd.deriv]
  apply div_nonneg _ (sq_nonneg _)
  simp only [id, one_mul]
  apply sub_nonneg.2
  rw [mul_comm t (t / _), div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + 1)]

private def discTorsion (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2

private theorem contDiff_discTorsion {n : WithTop ℕ∞} : ContDiff ℝ n discTorsion :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

private theorem laplacian_discTorsion (z : ℂ) : Δ discTorsion z = -4 := by
  change Δ ((fun _ : ℂ ↦ (1 : ℝ)) - fun x : ℂ ↦ ‖x‖ ^ 2) z = -4
  rw [contDiffAt_const.laplacian_sub (contDiff_norm_sq ℝ).contDiffAt,
    laplacian_const, laplacian_norm_sq, Complex.finrank_real_complex]
  norm_num

private theorem discTorsion_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < discTorsion z := by
  have h := mem_ball_zero_iff.mp hz
  unfold discTorsion
  nlinarith [mul_pos (sub_pos.2 h) (show 0 < 1 + ‖z‖ by positivity)]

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

private def discTorsionCutoff (n : ℕ) : ℂ → ℝ :=
  positivePrimitive ((n : ℝ) + 1) ∘ discTorsion

private theorem contDiff_discTorsionCutoff (n : ℕ) : ContDiff ℝ 1 (discTorsionCutoff n) :=
  (contDiff_positivePrimitive _).comp contDiff_discTorsion

private theorem gradient_discTorsionCutoff (n : ℕ) (z : ℂ) :
    ∇ (discTorsionCutoff n) z =
      Real.smoothTransition (((n : ℝ) + 1) * discTorsion z - 1) • ∇ discTorsion z := by
  have hD := (contDiff_discTorsion (n := 1)).differentiable one_ne_zero z
  exact ((hasDerivAt_positivePrimitive _ _).comp_hasGradientAt
    (hD.hasFDerivAt.hasGradientAt)).gradient

private theorem discTorsionCutoff_nonneg (n : ℕ) (z : ℂ) :
    0 ≤ discTorsionCutoff n z :=
  positivePrimitive_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) (discTorsion z)

private theorem tsupport_discTorsionCutoff_subset (n : ℕ) :
    tsupport (discTorsionCutoff n) ⊆ ball (0 : ℂ) 1 := by
  have hclosed : IsClosed {z | 1 ≤ ((n : ℝ) + 1) * discTorsion z} :=
    isClosed_le continuous_const (continuous_const.mul (contDiff_discTorsion (n := 0)).continuous)
  have hsupport : Function.support (discTorsionCutoff n) ⊆
      {z | 1 ≤ ((n : ℝ) + 1) * discTorsion z} := by
    intro z hz
    change 1 ≤ ((n : ℝ) + 1) * discTorsion z
    by_contra! h
    exact hz (positivePrimitive_eq_zero (by positivity) h.le)
  have hset := closure_minimal hsupport hclosed
  intro z hz
  have hz₁ := hset hz
  have hτ : 0 < discTorsion z := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n : ℝ) + 1) h
    exact (not_lt_of_ge hz₁) (h'.trans_lt zero_lt_one)
  rw [mem_ball_zero_iff]
  unfold discTorsion at hτ
  nlinarith [norm_nonneg z]

private theorem tendsto_gradient_discTorsionCutoff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n ↦ ∇ (discTorsionCutoff n) z) atTop (𝓝 (∇ discTorsion z)) := by
  have he : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * discTorsion z) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
      (discTorsion_pos hz)
  apply tendsto_const_nhds.congr'
  filter_upwards [he.eventually_ge_atTop (2 : ℝ)] with n hn
  rw [gradient_discTorsionCutoff, Real.smoothTransition.one_of_one_le (by linarith), one_smul]


private theorem norm_gradient_discTorsion_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖∇ discTorsion z‖ ≤ 2 := by
  change ‖∇ ((fun _ : ℂ ↦ (1 : ℝ)) - fun x : ℂ ↦ ‖x‖ ^ 2) z‖ ≤ 2
  rw [gradient_sub (differentiableAt_const (1 : ℝ)) ((contDiff_norm_sq ℝ (n := 1)).differentiable
    one_ne_zero z), gradient_fun_const, zero_sub, norm_neg]
  have hg := gradient_norm_sq_sub (0 : ℂ) z
  simp only [sub_zero] at hg
  rw [hg, norm_smul, Real.norm_two]
  exact mul_le_of_le_one_right (by norm_num) (mem_ball_zero_iff.mp hz).le

private theorem integral_inner_gradient_discTorsionCutoff_nonpos
    {g : ℂ → ℝ} (hg : ContDiffOn ℝ 2 g (ball 0 1))
    (hΔ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ Δ g z) (n : ℕ) :
    ∫ z in ball (0 : ℂ) 1, ⟪∇ g z, ∇ (discTorsionCutoff n) z⟫_ℝ ≤ 0 := by
  have hs := tsupport_discTorsionCutoff_subset n
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))
  have hi := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun z hz ↦ hg.contDiffAt (isOpen_ball.mem_nhds (hs hz))) (contDiff_discTorsionCutoff n) hc
  rw [← integral_indicator measurableSet_ball]
  calc
    _ = ∫ z, ⟪∇ g z, ∇ (discTorsionCutoff n) z⟫_ℝ := by
      apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · exact indicator_of_mem hz _
      · have he := (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hz (hs h))).gradient_eq
        rw [indicator_of_notMem hz, he,
          show ∇ (0 : ℂ → ℝ) z = 0 from gradient_fun_const z (0 : ℝ), inner_zero_right]
    _ = -∫ z, discTorsionCutoff n z * Δ g z := hi
    _ ≤ 0 := neg_nonpos.2 <| integral_nonneg fun z ↦ by
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · exact mul_nonneg (discTorsionCutoff_nonneg n z) (hΔ z hz)
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hs h)), zero_mul]
        exact le_rfl

private theorem integral_inner_gradient_discTorsion_nonpos
    {g : ℂ → ℝ} (hg : ContDiffOn ℝ 2 g (ball 0 1))
    (hΔ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ Δ g z)
    (hint : IntegrableOn (∇ g) (ball 0 1)) :
    ∫ z in ball (0 : ℂ) 1, ⟪∇ g z, ∇ discTorsion z⟫_ℝ ≤ 0 := by
  let μ : Measure ℂ := volume.restrict (ball 0 1)
  let F : ℕ → ℂ → ℝ := fun n z ↦ ⟪∇ g z, ∇ (discTorsionCutoff n) z⟫_ℝ
  let f : ℂ → ℝ := fun z ↦ ⟪∇ g z, ∇ discTorsion z⟫_ℝ
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    hint.aestronglyMeasurable.inner
      ((contDiff_discTorsionCutoff n).continuous_gradient one_ne_zero).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ z ∂μ, ‖F n z‖ ≤ ‖∇ g z‖ * 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : ℂ) 1))]
      with z hz
    refine (abs_real_inner_le_norm (∇ g z) (∇ (discTorsionCutoff n) z)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [gradient_discTorsionCutoff, norm_smul,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      (norm_gradient_discTorsion_le hz)
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : ℂ) 1))]
      with z hz
    exact tendsto_const_nhds.inner (tendsto_gradient_discTorsionCutoff hz)
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence _ hF
    (hint.norm.mul_const 2) hbound hlim)
    (Eventually.of_forall (integral_inner_gradient_discTorsionCutoff_nonpos hg hΔ))

private abbrev openDisc : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩

private theorem integral_inner_gradient_discTorsion_w1p0
    (u : W1p0 (volume : Measure ℂ) openDisc 1) :
    ∫ z in ball (0 : ℂ) 1, ⟪W1p.gradient (u : W1p volume openDisc 1) z, ∇ discTorsion z⟫_ℝ
      = 4 * ∫ z in ball (0 : ℂ) 1, W1p.value (u : W1p volume openDisc 1) z := by
  let χ : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  let φ : TestFunction (⊤ : Opens ℂ) ℝ ⊤ := ⟨fun z ↦ χ z * discTorsion z,
    χ.contDiff.mul contDiff_discTorsion, χ.hasCompactSupport.mul_right, Set.subset_univ _⟩
  have hφ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      (φ : ℂ → ℝ) =ᶠ[𝓝 z] discTorsion :=
    (χ.eventuallyEq_one_of_mem_ball (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hz)).mono
      (fun x hx ↦ by change χ x * discTorsion x = _; rw [show χ x = 1 from hx, one_mul])
  let U : ℂ → ℝ := W1p.value (u : W1p volume openDisc 1)
  let G : ℂ → ℂ := W1p.gradient (u : W1p volume openDisc 1)
  have hweak := (W1p0.hasWeakFDerivOn_indicator le_top u)
    |>.integral_laplacian_smul_eq_neg_integral_inner φ
  have hleft :
      (∫ z, Δ (φ : ℂ → ℝ) z • (ball (0 : ℂ) 1).indicator (U) z) =
        ∫ z in ball (0 : ℂ) 1, (-4 : ℝ) * U z := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, smul_eq_mul,
        (laplacian_congr_nhds (hφ hz)).eq_of_nhds, laplacian_discTorsion]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]
  have hright :
      (∫ z, ⟪∇ (φ : ℂ → ℝ) z, (ball (0 : ℂ) 1).indicator (G) z⟫_ℝ) =
        ∫ z in ball (0 : ℂ) 1, ⟪G z, ∇ discTorsion z⟫_ℝ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, (hφ hz).gradient_eq, real_inner_comm]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, inner_zero_right]
  change (∫ z, Δ (φ : ℂ → ℝ) z • (ball (0 : ℂ) 1).indicator (U) z) =
      -∫ z, ⟪∇ (φ : ℂ → ℝ) z, (ball (0 : ℂ) 1).indicator (G) z⟫_ℝ at hweak
  rw [hleft, hright, integral_const_mul] at hweak
  linarith


private theorem ae_eq_zero_of_nonneg_subharmonic_zeroTrace
    {g : ℂ → ℝ} (hg : ContDiffOn ℝ 2 g (ball 0 1))
    (hΔ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ Δ g z) (h₀ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z)
    (u : W1p0 (volume : Measure ℂ) openDisc 1)
    (hu : W1p.value (u : W1p volume openDisc 1) =ᵐ[volume.restrict (ball 0 1)] g) :
    g =ᵐ[volume.restrict (ball (0 : ℂ) 1)] 0 := by
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn (u : W1p volume openDisc 1)
    (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hu
  have hgradInt : IntegrableOn (∇ g) (ball (0 : ℂ) 1) :=
    memLp_one_iff_integrable.mp <|
      MemLp.ae_eq hgrad (Lp.memLp (W1p.gradient (u : W1p volume openDisc 1)))
  have hI₁ := integral_inner_gradient_discTorsion_nonpos hg hΔ hgradInt
  have hI₂ := integral_inner_gradient_discTorsion_w1p0 u
  have hI₃ : ∫ z in ball (0 : ℂ) 1, ⟪W1p.gradient (u : W1p volume openDisc 1) z,
      ∇ discTorsion z⟫_ℝ = ∫ z in ball (0 : ℂ) 1, ⟪∇ g z, ∇ discTorsion z⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hgrad] with z hz
    rw [hz]
  rw [hI₃, integral_congr_ae hu] at hI₂
  have hnonneg : 0 ≤ᵐ[volume.restrict (ball (0 : ℂ) 1)] g := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : ℂ) 1))]
      with z hz using h₀ z hz
  have hInt : IntegrableOn g (ball (0 : ℂ) 1) :=
    memLp_one_iff_integrable.mp (MemLp.ae_eq hu (Lp.memLp (W1p.value (u : W1p volume openDisc 1))))
  apply (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp
  linarith [integral_nonneg_of_ae hnonneg]

private theorem ae_eq_zero_of_harmonic_zeroTrace_one
    {h : ℂ → ℝ} (hh : HarmonicOnNhd h (ball 0 1)) (u : W1p0 (volume : Measure ℂ) openDisc 1)
    (hu : W1p.value (u : W1p volume openDisc 1) =ᵐ[volume.restrict (ball 0 1)] h) :
    h =ᵐ[volume.restrict (ball (0 : ℂ) 1)] 0 := by
  have hF : ContDiff ℝ 2 (smoothAbs 1) := contDiff_smoothAbs one_ne_zero
  have hF₁ : ContDiff ℝ 1 (smoothAbs 1) := hF.of_le (by norm_num)
  have hF₀ : smoothAbs 1 0 = 0 := smoothAbs_zero_right zero_le_one
  have hF' (s : ℝ) : ‖deriv (smoothAbs 1) s‖₊ ≤ 1 :=
    NNReal.coe_le_coe.mp (abs_deriv_smoothAbs_le_one 1 s)
  let v : W1p0 (volume : Measure ℂ) openDisc 1 :=
    ⟨W1p.contDiffComp ENNReal.one_ne_top hF₁ hF' hF₀ (u : W1p volume openDisc 1),
      W1p.contDiffComp_mem_w1p0Submodule ENNReal.one_ne_top hF₁ hF' hF₀ u.property⟩
  have hv : W1p.value (v : W1p volume openDisc 1) =ᵐ[volume.restrict (ball 0 1)] smoothAbs 1 ∘ h :=
    (W1p.value_contDiffComp_ae ENNReal.one_ne_top hF₁ hF' hF₀ (u : W1p volume openDisc 1)).trans
      (hu.fun_comp (smoothAbs 1))
  have hg : ContDiffOn ℝ 2 (smoothAbs 1 ∘ h) (ball 0 1) :=
    hF.contDiffOn.comp (fun z hz ↦ (hh z hz).1.contDiffWithinAt) (mapsTo_univ _ _)
  have hΔ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : 0 ≤ Δ (smoothAbs 1 ∘ h) z := by
    rw [(hh z hz).laplacian_comp hF.contDiffAt]
    exact mul_nonneg (deriv_deriv_smoothAbs_one_nonneg (h z)) (sq_nonneg _)
  filter_upwards [ae_eq_zero_of_nonneg_subharmonic_zeroTrace hg hΔ
      (fun z _ ↦ smoothAbs_nonneg 1 (h z)) v hv] with z hz using
    (smoothAbs_eq_zero_iff zero_le_one (h z)).mp hz

private theorem eq_zero_and_eqOn_of_harmonic_zeroTrace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {h : ℂ → ℝ} (hh : HarmonicOnNhd h (ball 0 1))
    (u : W1p0 (volume : Measure ℂ) openDisc p)
    (hu : W1p.value (u : W1p volume openDisc p) =ᵐ[volume.restrict (ball 0 1)] h) :
    u = 0 ∧ EqOn h 0 (ball 0 1) := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict (openDisc : Set ℂ)) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  let v := W1p0.ofExponentLEL (Fact.out : 1 ≤ p) u
  have hv : W1p.value (v : W1p volume openDisc 1) =ᵐ[volume.restrict (ball 0 1)] h := by
    change W1p.value (W1p0.ofExponentLEL (Fact.out : 1 ≤ p) u : W1p volume openDisc 1) =ᵐ[_] h
    rw [W1p0.coe_ofExponentLEL, W1p.coeFn_value_ofExponentLE]
    exact hu
  have hzero := ae_eq_zero_of_harmonic_zeroTrace_one hh v hv
  refine ⟨Subtype.ext (W1p.ext_value (Lp.ext ?_)),
    Measure.eqOn_open_of_ae_eq hzero isOpen_ball
      (fun z hz ↦ (hh z hz).1.continuousAt.continuousWithinAt) continuousOn_const⟩
  change W1p.value (u : W1p volume openDisc p) =ᵐ[_]
    ⇑(W1p.value (0 : W1p volume openDisc p))
  rw [W1p.value_zero]
  exact (hu.trans hzero).trans
    (Lp.coeFn_zero ℝ p ((volume : Measure ℂ).restrict (openDisc : Set ℂ))).symm

/-- A harmonic representative of a zero-trace Sobolev function on the planar unit ball is zero.
This holds already at the `W^{1,1}_0` endpoint. -/
theorem W1p0.eq_zero_and_eqOn_of_harmonicOnNhd_unitBall {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {h : ℂ → ℝ} (hh : HarmonicOnNhd h (ball 0 1))
    (u : W1p0 (volume : Measure ℂ) (unitBallOpens ℂ) p)
    (hu : W1p.value (u : W1p volume (unitBallOpens ℂ) p) =ᵐ[volume.restrict (ball 0 1)] h) :
    u = 0 ∧ EqOn h 0 (ball 0 1) := by
  have hdisc : unitBallOpens ℂ = openDisc := SetLike.coe_injective (coe_unitBallOpens ℂ)
  revert u
  rw [hdisc]
  exact fun u hu ↦ eq_zero_and_eqOn_of_harmonic_zeroTrace hh u hu

end TauCeti
