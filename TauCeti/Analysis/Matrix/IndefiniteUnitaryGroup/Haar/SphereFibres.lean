/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Polar

/-!
# Sphere-fibre disintegration kernel on `ℂ^κ`

For a finite index type `κ` with `k ∈ κ` and a measure `μ` on the unitary group
`U(κ) = Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ)`, this file defines the s-finite kernel
`Matrix.unitaryGroupOf.sphereKernel μ k : ProbabilityTheory.Kernel ℝ (κ → ℂ)` sending a squared
radius `r : ℝ` to the pushforward of `μ` along `h ↦ h (√r e_k)` scaled by the radial density
`π ^ m (r⁺) ^ (m - 1) / (m - 1)!`, where `m = Fintype.card κ`.

For `m ≥ 2` and a right-invariant probability measure `μ` on `U(κ)`, this kernel disintegrates
Lebesgue measure on `ℂ^κ` along the squared norm `ω ↦ ∑ i, ‖ω i‖ ^ 2`, depends continuously on `r`
against every continuous function `(κ → ℂ) → ℝ≥0`, and assigns to the coordinate box
`{ω | ∀ i, ‖ω i‖ ≤ R}` mass at most `π ^ m (m R²) ^ (m - 1) / (m - 1)!`.

## Main definitions and results

* `Matrix.unitaryGroupOf.sphereKernel`: the s-finite kernel `ℝ → Measure (κ → ℂ)` of scaled sphere
  measures.
* `Matrix.unitaryGroupOf.lintegral_sphereKernel`: formula for integrating an a.e. measurable
  function against `sphereKernel μ k r`.
* `Matrix.unitaryGroupOf.continuous_lintegral_sphereKernel`: continuity in `r` of
  `r ↦ ∫⁻ x, (f x : ℝ≥0∞) ∂(sphereKernel μ k r)` for any finite measure `μ` and continuous
  `f : (κ → ℂ) → ℝ≥0`.
* `Matrix.unitaryGroupOf.lintegral_eq_lintegral_sphereKernel`: for `1 < Fintype.card κ` and a
  right-invariant probability measure `μ`, `sphereKernel μ k` disintegrates Lebesgue measure on
  `ℂ^κ` along `ω ↦ ∑ i, ‖ω i‖ ^ 2`.
* `Matrix.unitaryGroupOf.sphereKernel_box_le`: upper bound on the mass of a coordinate box under
  `sphereKernel μ k r` for any sub-probability measure `μ` (`μ Set.univ ≤ 1`).

## Provenance

Adapted from `New.Floors.exists_isDisintegration_le_sphereDensity` in
`src/Lib/DiscreteSeries/Bruhat/SphereFibres.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
Haar measure and compactly supported tests to arbitrary right-invariant probability (resp. finite
or sub-probability) measures on `U(κ)` and arbitrary continuous nonnegative functions.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Real

namespace Matrix.unitaryGroupOf

private noncomputable def sphereDensityReal (κ : Type*) [Fintype κ] (r : ℝ) : ℝ :=
  π ^ Fintype.card κ * (max r 0) ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!

private theorem sphereDensityReal_nonneg (κ : Type*) [Fintype κ] (r : ℝ) :
    0 ≤ sphereDensityReal κ r := by
  unfold sphereDensityReal; positivity

section SphereKernel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem sum_norm_sq_mulVec_single (k : κ) {r : ℝ} (hr : 0 ≤ r)
    (h : unitaryGroupOf (1 : Matrix κ κ ℂ)) :
    ∑ i, ‖(((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) i‖ ^ 2 = r := by
  have hU : (((h : GL κ ℂ) : Matrix κ κ ℂ)ᴴ * ((h : GL κ ℂ) : Matrix κ κ ℂ)) k k = 1 := by
    have hp := mem_unitaryGroupOf_iff.mp h.property
    rw [Matrix.mul_one, Matrix.star_eq_conjTranspose] at hp
    simp [hp]
  have hcol : ∑ i, ‖((h : GL κ ℂ) : Matrix κ κ ℂ) i k‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hU
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_mul',
      ← Complex.ofReal_pow] using hre
  simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hr, ← Finset.sum_mul,
    hcol, one_mul]

private theorem mulVec_single_mem_closedBall (k : κ) {r R : ℝ} (hrR : r ≤ R)
    (h : unitaryGroupOf (1 : Matrix κ κ ℂ)) :
    ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ) ∈
      Metric.closedBall (0 : κ → ℂ) (√(max R 0)) := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  refine Real.le_sqrt_of_sq_le ?_
  obtain hr0 | hr0 := le_total 0 r
  · calc ‖(((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) i‖ ^ 2
        ≤ ∑ j, ‖(((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) j‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun j ↦ ‖(((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) j‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = r := sum_norm_sq_mulVec_single k hr0 h
      _ ≤ max R 0 := hrR.trans (le_max_left R 0)
  · simp [Real.sqrt_eq_zero_of_nonpos hr0]

variable [MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]

/-- The kernel `ℝ → Measure (κ → ℂ)` sending `r` to the pushforward of `μ` along `h ↦ h (√r e_k)`
scaled by `π ^ m (r⁺) ^ (m - 1) / (m - 1)!`, where `m = Fintype.card κ`. -/
noncomputable def sphereKernel (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) :
    Kernel ℝ (κ → ℂ) :=
  ((Kernel.id ×ₖ Kernel.const ℝ μ).map fun p ↦
    ((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ)).withDensity
      fun r _ ↦ ENNReal.ofReal (sphereDensityReal κ r)

instance isSFiniteKernel_sphereKernel (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) :
    IsSFiniteKernel (sphereKernel μ k) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top

private theorem sphereKernel_apply_of_measurable (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))
    [SFinite μ] (k : κ)
    (hm : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
      ((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ)) (r : ℝ) :
    sphereKernel μ k r =
      ENNReal.ofReal (π ^ Fintype.card κ * (max r 0) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!) •
        μ.map fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
          ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ) := by
  have hmap : ((Kernel.id ×ₖ Kernel.const ℝ μ).map fun p ↦
      ((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ)) r =
      μ.map fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
        ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ) := by
    rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
    rfl
  rw [sphereKernel, Kernel.withDensity_apply _ (by unfold sphereDensityReal; fun_prop),
    withDensity_const, hmap]
  rfl

private theorem sphereKernel_of_not_measurable (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))
    (k : κ) (hm : ¬ Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
      ((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ)) (r : ℝ) :
    sphereKernel μ k r = 0 := by
  rw [sphereKernel, Kernel.withDensity_apply _ (by unfold sphereDensityReal; fun_prop),
    Kernel.map_of_not_measurable _ hm, zero_apply, withDensity_const, smul_zero]

/-- For any finite measure `μ` on `U(κ)` and any continuous `f : (κ → ℂ) → ℝ≥0`, the lower integral
of `f` against `sphereKernel μ k r` depends continuously on `r : ℝ`. -/
theorem continuous_lintegral_sphereKernel (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))
    [IsFiniteMeasure μ] (k : κ) {f : (κ → ℂ) → ℝ≥0} (hf : Continuous f) :
    Continuous fun r : ℝ ↦ ∫⁻ x, (f x : ℝ≥0∞) ∂sphereKernel μ k r := by
  by_cases hm : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
      ((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ)
  · have hmeas (r : ℝ) : AEStronglyMeasurable (fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
        (f (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) : ℝ)) μ :=
      ((NNReal.continuous_coe.comp hf).measurable.comp
        (hm.comp measurable_prodMk_left)).aestronglyMeasurable
    have h_eq (r : ℝ) : ∫⁻ x, (f x : ℝ≥0∞) ∂sphereKernel μ k r =
        ENNReal.ofReal (sphereDensityReal κ r *
          ∫ h, (f (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) : ℝ) ∂μ) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : κ → ℂ) (√(max r 0))).exists_bound_of_continuousOn
        (NNReal.continuous_coe.comp hf).continuousOn
      have hint : Integrable (fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
          (f (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) : ℝ)) μ :=
        (integrable_const M).mono' (hmeas r)
          (ae_of_all _ fun h ↦ hM _ (mulVec_single_mem_closedBall k le_rfl h))
      rw [ENNReal.ofReal_mul (sphereDensityReal_nonneg κ r),
        ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _),
        sphereKernel_apply_of_measurable μ k hm r, lintegral_smul_measure,
        lintegral_map (f := fun x ↦ (f x : ℝ≥0∞)) (ENNReal.continuous_coe.comp hf).measurable
          (g := fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
            ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ))
          (hm.comp measurable_prodMk_left), smul_eq_mul]
      simp only [sphereDensityReal, ENNReal.ofReal_coe_nnreal]
    simp_rw [h_eq]
    have hcont_d : Continuous (sphereDensityReal κ) := by unfold sphereDensityReal; fun_prop
    refine ENNReal.continuous_ofReal.comp
      (hcont_d.mul <| continuous_iff_continuousAt.mpr fun r₀ ↦ ?_)
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : κ → ℂ) (√(max (r₀ + 1) 0))).exists_bound_of_continuousOn
        (NNReal.continuous_coe.comp hf).continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ M) (Filter.Eventually.of_forall hmeas)
      ?_ (integrable_const M) (ae_of_all _ fun h ↦ ?_)
    · filter_upwards [Metric.ball_mem_nhds r₀ zero_lt_one] with r hr
      have hr_le : r ≤ r₀ + 1 := by
        linarith [(abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hr)).2]
      exact ae_of_all _ fun h ↦ hM _ (mulVec_single_mem_closedBall k hr_le h)
    · have hcont_pt : Continuous fun r : ℝ ↦
          ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ) :=
        (Matrix.mulVecLin ((h : GL κ ℂ) : Matrix κ κ ℂ)).continuous_of_finiteDimensional.comp
          ((continuous_single k).comp (Complex.continuous_ofReal.comp Real.continuous_sqrt))
      exact ((NNReal.continuous_coe.comp hf).comp hcont_pt).continuousAt
  · simp [sphereKernel_of_not_measurable μ k hm, continuous_const]

/-- **Box mass bound for `sphereKernel`.** For any sub-probability measure `μ` on `U(κ)`
(`μ Set.univ ≤ 1`), every sphere fibre `sphereKernel μ k r` gives the coordinate box
`{ω | ∀ i, ‖ω i‖ ≤ R}` mass at most `π ^ m (m R²) ^ (m - 1) / (m - 1)!`, where
`m = Fintype.card κ`. -/
theorem sphereKernel_box_le (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))
    (hμ : μ Set.univ ≤ 1) (k : κ) (r R : ℝ) :
    sphereKernel μ k r {ω : κ → ℂ | ∀ i : κ, ‖ω i‖ ≤ R} ≤
      ENNReal.ofReal (π ^ Fintype.card κ * (Fintype.card κ * R ^ 2) ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)!) := by
  by_cases hm : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
      ((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ)
  · have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ ENNReal.one_lt_top⟩
    have hbox_meas : MeasurableSet {ω : κ → ℂ | ∀ i : κ, ‖ω i‖ ≤ R} := by
      have : {ω : κ → ℂ | ∀ i : κ, ‖ω i‖ ≤ R} = ⋂ i : κ, {ω : κ → ℂ | ‖ω i‖ ≤ R} := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
    rw [sphereKernel_apply_of_measurable μ k hm r, smul_apply, smul_eq_mul,
      Measure.map_apply (f := fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
        ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ))
        (hm.comp measurable_prodMk_left) hbox_meas]
    have hμ_le (s : Set (unitaryGroupOf (1 : Matrix κ κ ℂ))) : μ s ≤ 1 :=
      (measure_mono (subset_univ s)).trans hμ
    obtain h1 | h1 := Nat.eq_zero_or_pos (Fintype.card κ - 1)
    · rw [h1, pow_zero, pow_zero]
      exact mul_le_of_le_one_right zero_le (hμ_le _)
    obtain hempty | ⟨h, hh⟩ :=
      ((fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
        ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ⁻¹'
          {ω : κ → ℂ | ∀ i : κ, ‖ω i‖ ≤ R}).eq_empty_or_nonempty
    · rw [hempty, measure_empty, mul_zero]; exact zero_le
    obtain hr | hr := le_total r 0
    · rw [max_eq_right hr, zero_pow h1.ne', mul_zero, zero_div, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
    have hr_le : r ≤ Fintype.card κ * R ^ 2 := by
      calc r = ∑ i : κ, ‖(((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) i‖ ^ 2 :=
              (sum_norm_sq_mulVec_single k hr h).symm
        _ ≤ ∑ _i : κ, R ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hh i) 2
        _ = Fintype.card κ * R ^ 2 := by simp
    calc ENNReal.ofReal (π ^ Fintype.card κ * (max r 0) ^ (Fintype.card κ - 1) /
            (Fintype.card κ - 1)!) *
          μ ((fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
            ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ⁻¹'
              {ω : κ → ℂ | ∀ i : κ, ‖ω i‖ ≤ R})
        ≤ ENNReal.ofReal (π ^ Fintype.card κ * (max r 0) ^ (Fintype.card κ - 1) /
            (Fintype.card κ - 1)!) * 1 := by gcongr; exact hμ_le _
      _ = ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) /
            (Fintype.card κ - 1)!) := by rw [mul_one, max_eq_left hr]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  · simp [sphereKernel_of_not_measurable μ k hm]

variable [OpensMeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]

private theorem measurable_spherePoint (k : κ) :
    Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
      ((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ) :=
  measurable_mulVec_uncurry.comp (measurable_snd.prodMk <|
    ((continuous_single k).comp (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp continuous_fst))).measurable)

/-- Explicit formula for `sphereKernel μ k r` as a scaled pushforward of `μ`. -/
theorem sphereKernel_apply (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) [SFinite μ] (k : κ)
    (r : ℝ) :
    sphereKernel μ k r =
      ENNReal.ofReal (π ^ Fintype.card κ * (max r 0) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!) •
        μ.map fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
          ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ) :=
  sphereKernel_apply_of_measurable μ k (measurable_spherePoint k) r

/-- Integrating an a.e. measurable function `g : (κ → ℂ) → ℝ≥0∞` against `sphereKernel μ k r`. -/
theorem lintegral_sphereKernel (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) [SFinite μ]
    (k : κ) (r : ℝ) {g : (κ → ℂ) → ℝ≥0∞} (hg : AEMeasurable g (sphereKernel μ k r)) :
    ∫⁻ x, g x ∂sphereKernel μ k r =
      ENNReal.ofReal (π ^ Fintype.card κ * (max r 0) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!) *
        ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  rw [sphereKernel_apply] at hg ⊢
  rcases eq_or_ne (ENNReal.ofReal (π ^ Fintype.card κ * (max r 0) ^ (Fintype.card κ - 1) /
      (Fintype.card κ - 1)!)) 0 with hc0 | hc0
  · simp [hc0]
  · rw [lintegral_smul_measure,
      lintegral_map' (hg.mono_ac (Measure.absolutelyContinuous_smul hc0))
        (g := fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
          ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ))
        ((measurable_spherePoint k).comp measurable_prodMk_left).aemeasurable, smul_eq_mul]

/-- **Sphere-fibre disintegration of Lebesgue measure on `ℂ^κ`.** For `1 < Fintype.card κ` and a
right-invariant probability measure `μ` on `U(κ)`, integrating `F (∑ i, ‖ω i‖ ^ 2, ω)` over `ℂ^κ`
equals iterating the integral against `sphereKernel μ k r` and Lebesgue measure in `r : ℝ`. -/
theorem lintegral_eq_lintegral_sphereKernel
    [MeasurableMul (unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (hκ : 1 < Fintype.card κ) (k : κ)
    {F : ℝ × (κ → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω : κ → ℂ, F (∑ i, ‖ω i‖ ^ 2, ω) =
      ∫⁻ r : ℝ, ∫⁻ ω : κ → ℂ, F (r, ω) ∂sphereKernel μ k r := by
  have hmeas_g : Measurable fun ω : κ → ℂ ↦ F (∑ i, ‖ω i‖ ^ 2, ω) := by fun_prop
  rw [lintegral_eq_lintegral_Ioi_lintegral_mulVec_single μ k hmeas_g.aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r ↦ ?_
  rw [lintegral_sphereKernel μ k r (g := fun ω ↦ F (r, ω))
    (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  obtain hr | hr := le_or_gt r 0
  · rw [indicator_of_notMem (notMem_Ioi.mpr hr), max_eq_right hr,
      zero_pow (Nat.sub_ne_zero_of_lt hκ), mul_zero, zero_div, ENNReal.ofReal_zero, zero_mul]
  · rw [indicator_of_mem (mem_Ioi.mpr hr), max_eq_left hr.le]
    congr 1
    exact lintegral_congr fun h ↦ by rw [sum_norm_sq_mulVec_single k hr.le h]

end SphereKernel

end Matrix.unitaryGroupOf
