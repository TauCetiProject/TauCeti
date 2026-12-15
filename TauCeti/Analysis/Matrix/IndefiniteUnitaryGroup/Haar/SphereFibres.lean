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
`Matrix.unitaryGroupOf.sphereKernel μ k : ProbabilityTheory.Kernel ℝ (κ → ℂ)`. When `μ` is
s-finite and `U(κ)` is opens-measurable, it sends a squared radius `r : ℝ` to the pushforward of
`μ` along `h ↦ h (√r e_k)` scaled by the radial density `π ^ m (r⁺) ^ (m - 1) / (m - 1)!`, where
`m = Fintype.card κ`; otherwise the kernel may be `0`.

For `m ≥ 2` and a right-invariant probability measure `μ` on `U(κ)`, this kernel disintegrates
Lebesgue measure on `ℂ^κ` along the squared norm `ω ↦ ∑ i, ‖ω i‖ ^ 2`, depends continuously on `r`
against every continuous function `(κ → ℂ) → ℝ≥0`. For every measure `μ`, it assigns to the
sup-norm closed ball of radius `R` (the polydisc `{ω | ∀ i, ‖ω i‖ ≤ R}`) mass at most
`π ^ m (m R²) ^ (m - 1) / (m - 1)! * μ univ`.

## Main definitions and results

* `Matrix.unitaryGroupOf.sphereKernel`: the s-finite kernel `ℝ → Measure (κ → ℂ)` of scaled sphere
  measures.
* `Matrix.unitaryGroupOf.sphereKernel_ae_sum_norm_sq_eq`: for `0 ≤ r`, `sphereKernel μ k r` is
  concentrated on the sphere `{ω | ∑ i, ‖ω i‖ ^ 2 = r}`.
* `Matrix.unitaryGroupOf.sphereKernel_of_nonpos`: for `1 < Fintype.card κ`, the kernel vanishes at
  every `r ≤ 0`.
* `Matrix.unitaryGroupOf.lintegral_sphereKernel`: formula for integrating an a.e. measurable
  function against `sphereKernel μ k r`.
* `Matrix.unitaryGroupOf.continuous_lintegral_sphereKernel`: continuity in `r` of
  `r ↦ ∫⁻ x, (f x : ℝ≥0∞) ∂(sphereKernel μ k r)` for any finite measure `μ` and continuous
  `f : (κ → ℂ) → ℝ≥0`.
* `Matrix.unitaryGroupOf.lintegral_eq_lintegral_sphereKernel`: for `1 < Fintype.card κ` and a
  right-invariant probability measure `μ`, `sphereKernel μ k` disintegrates Lebesgue measure on
  `ℂ^κ` along `ω ↦ ∑ i, ‖ω i‖ ^ 2`.
* `Matrix.unitaryGroupOf.sphereKernel_closedBall_le`: upper bound on the mass of a sup-norm closed
  ball under `sphereKernel μ k r`, proportional to `μ univ`.

## Provenance

Adapted from `New.Floors.exists_isDisintegration_le_sphereDensity` in
`src/Lib/DiscreteSeries/Bruhat/SphereFibres.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
Haar measure and compactly supported tests to arbitrary right-invariant probability (resp. finite,
or arbitrary) measures on `U(κ)` and arbitrary continuous nonnegative functions.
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

private theorem continuous_sphereDensityReal (κ : Type*) [Fintype κ] :
    Continuous (sphereDensityReal κ) := by
  unfold sphereDensityReal; fun_prop

private theorem measurable_uncurry_sphereDensity (κ α : Type*) [Fintype κ] [MeasurableSpace α] :
    Measurable (Function.uncurry fun (r : ℝ) (_ : α) ↦ ENNReal.ofReal (sphereDensityReal κ r)) :=
  (ENNReal.measurable_ofReal.comp (continuous_sphereDensityReal κ).measurable).comp measurable_fst

section SphereKernel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The point `h (√r e_k)` of the sphere of squared radius `r⁺` in `ℂ^κ`. -/
private noncomputable def spherePoint (k : κ) (r : ℝ) (h : unitaryGroupOf (1 : Matrix κ κ ℂ)) :
    κ → ℂ :=
  ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)

private theorem sum_norm_sq_spherePoint (k : κ) {r : ℝ} (hr : 0 ≤ r)
    (h : unitaryGroupOf (1 : Matrix κ κ ℂ)) : ∑ i, ‖spherePoint k r h i‖ ^ 2 = r := by
  rw [spherePoint, sum_norm_sq_mulVec_of_mem_unitaryGroupOf_one h.property,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun i _ hi ↦ by simp [hi]]
  simp [Real.sq_sqrt hr]

private theorem spherePoint_mem_closedBall (k : κ) {r R : ℝ} (hrR : r ≤ R)
    (h : unitaryGroupOf (1 : Matrix κ κ ℂ)) :
    spherePoint k r h ∈ Metric.closedBall (0 : κ → ℂ) (√(max R 0)) := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  refine Real.le_sqrt_of_sq_le ?_
  obtain hr0 | hr0 := le_total 0 r
  · calc ‖spherePoint k r h i‖ ^ 2 ≤ ∑ j, ‖spherePoint k r h j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ ‖spherePoint k r h j‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = r := sum_norm_sq_spherePoint k hr0 h
      _ ≤ max R 0 := hrR.trans (le_max_left R 0)
  · simp [spherePoint, Real.sqrt_eq_zero_of_nonpos hr0]

private theorem continuous_spherePoint_left (k : κ) (h : unitaryGroupOf (1 : Matrix κ κ ℂ)) :
    Continuous fun r ↦ spherePoint k r h :=
  (Matrix.mulVecLin ((h : GL κ ℂ) : Matrix κ κ ℂ)).continuous_of_finiteDimensional.comp
    ((continuous_single k).comp (Complex.continuous_ofReal.comp Real.continuous_sqrt))

variable [MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]

private theorem measurable_spherePoint_fibre {k : κ}
    (hm : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ spherePoint k p.1 p.2)
    (r : ℝ) : Measurable (spherePoint k r) :=
  hm.comp measurable_prodMk_left

/-- The kernel `ℝ → Measure (κ → ℂ)` of scaled sphere measures. When `μ` is s-finite and `U(κ)` is
opens-measurable (see `Matrix.unitaryGroupOf.sphereKernel_apply`), it sends `r` to the pushforward
of `μ` along `h ↦ h (√r e_k)` scaled by `π ^ m (r⁺) ^ (m - 1) / (m - 1)!`, where
`m = Fintype.card κ`. Otherwise (for `μ` not s-finite, or a non-measurable orbit map) the kernel
may be `0`. -/
noncomputable def sphereKernel (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) :
    Kernel ℝ (κ → ℂ) :=
  ((Kernel.id ×ₖ Kernel.const ℝ μ).map fun p ↦ spherePoint k p.1 p.2).withDensity
    fun r _ ↦ ENNReal.ofReal (sphereDensityReal κ r)

instance isSFiniteKernel_sphereKernel (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) :
    IsSFiniteKernel (sphereKernel μ k) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top

private theorem sphereKernel_apply_of_measurable (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))
    [SFinite μ] (k : κ)
    (hm : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ spherePoint k p.1 p.2)
    (r : ℝ) :
    sphereKernel μ k r = ENNReal.ofReal (sphereDensityReal κ r) • μ.map (spherePoint k r) := by
  rw [sphereKernel, Kernel.withDensity_apply _ (measurable_uncurry_sphereDensity κ _),
    withDensity_const, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left,
    Function.comp_def]

private theorem sphereKernel_of_not_measurable (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))
    (k : κ)
    (hm : ¬ Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ spherePoint k p.1 p.2)
    (r : ℝ) :
    sphereKernel μ k r = 0 := by
  rw [sphereKernel, Kernel.withDensity_apply _ (measurable_uncurry_sphereDensity κ _),
    Kernel.map_of_not_measurable _ hm, zero_apply, withDensity_const, smul_zero]

private theorem sphereKernel_of_not_sFinite (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))
    (k : κ) (hμ : ¬ SFinite μ) (r : ℝ) : sphereKernel μ k r = 0 := by
  rw [sphereKernel, Kernel.withDensity_apply _ (measurable_uncurry_sphereDensity κ _),
    Kernel.prod_of_not_isSFiniteKernel_right _ (by rwa [Kernel.isSFiniteKernel_const])]
  simp

/-- **Fibre support of `sphereKernel`.** For `0 ≤ r`, the measure `sphereKernel μ k r` is
concentrated on the sphere `{ω | ∑ i, ‖ω i‖ ^ 2 = r}` of squared radius `r` in `κ → ℂ`. -/
theorem sphereKernel_ae_sum_norm_sq_eq (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ)
    {r : ℝ} (hr : 0 ≤ r) : ∀ᵐ ω ∂sphereKernel μ k r, ∑ i, ‖ω i‖ ^ 2 = r := by
  by_cases hμ : SFinite μ; swap
  · simp [sphereKernel_of_not_sFinite μ k hμ]
  by_cases hm : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ spherePoint k p.1 p.2
  · have hS : MeasurableSet {ω : κ → ℂ | ∑ i, ‖ω i‖ ^ 2 = r} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [sphereKernel_apply_of_measurable μ k hm r]
    refine Measure.ae_smul_measure ?_ _
    exact (ae_map_iff (measurable_spherePoint_fibre hm r).aemeasurable hS).2
      (ae_of_all _ fun h ↦ sum_norm_sq_spherePoint k hr h)
  · simp [sphereKernel_of_not_measurable μ k hm]

/-- For `1 < Fintype.card κ`, the kernel `sphereKernel μ k` vanishes at every nonpositive squared
radius. -/
theorem sphereKernel_of_nonpos (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ)
    (hκ : 1 < Fintype.card κ) {r : ℝ} (hr : r ≤ 0) : sphereKernel μ k r = 0 := by
  by_cases hμ : SFinite μ; swap
  · exact sphereKernel_of_not_sFinite μ k hμ r
  by_cases hm : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ spherePoint k p.1 p.2
  · rw [sphereKernel_apply_of_measurable μ k hm r, sphereDensityReal, max_eq_right hr,
      zero_pow (Nat.sub_ne_zero_of_lt hκ), mul_zero, zero_div, ENNReal.ofReal_zero, zero_smul]
  · exact sphereKernel_of_not_measurable μ k hm r

/-- For any finite measure `μ` on `U(κ)` and any continuous `f : (κ → ℂ) → ℝ≥0`, the lower integral
of `f` against `sphereKernel μ k r` depends continuously on `r : ℝ`. -/
theorem continuous_lintegral_sphereKernel (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))
    [IsFiniteMeasure μ] (k : κ) {f : (κ → ℂ) → ℝ≥0} (hf : Continuous f) :
    Continuous fun r : ℝ ↦ ∫⁻ x, (f x : ℝ≥0∞) ∂sphereKernel μ k r := by
  by_cases hm : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ spherePoint k p.1 p.2
  · have hfr : Continuous fun x ↦ (f x : ℝ) := NNReal.continuous_coe.comp hf
    have hmeas (r : ℝ) : AEStronglyMeasurable (fun h ↦ (f (spherePoint k r h) : ℝ)) μ :=
      (hfr.measurable.comp (measurable_spherePoint_fibre hm r)).aestronglyMeasurable
    have h_eq (r : ℝ) : ∫⁻ x, (f x : ℝ≥0∞) ∂sphereKernel μ k r =
        ENNReal.ofReal (sphereDensityReal κ r * ∫ h, (f (spherePoint k r h) : ℝ) ∂μ) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : κ → ℂ) (√(max r 0))).exists_bound_of_continuousOn
        hfr.continuousOn
      have hint : Integrable (fun h ↦ (f (spherePoint k r h) : ℝ)) μ :=
        (integrable_const M).mono' (hmeas r)
          (ae_of_all _ fun h ↦ hM _ (spherePoint_mem_closedBall k le_rfl h))
      rw [ENNReal.ofReal_mul (sphereDensityReal_nonneg κ r),
        ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _),
        sphereKernel_apply_of_measurable μ k hm r, lintegral_smul_measure,
        lintegral_map (f := fun x ↦ (f x : ℝ≥0∞)) (ENNReal.continuous_coe.comp hf).measurable
          (measurable_spherePoint_fibre hm r), smul_eq_mul]
      simp only [ENNReal.ofReal_coe_nnreal]
    simp_rw [h_eq]
    refine ENNReal.continuous_ofReal.comp
      ((continuous_sphereDensityReal κ).mul <| continuous_iff_continuousAt.mpr fun r₀ ↦ ?_)
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : κ → ℂ) (√(max (r₀ + 1) 0))).exists_bound_of_continuousOn
        hfr.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ M) (Filter.Eventually.of_forall hmeas)
      ?_ (integrable_const M)
      (ae_of_all _ fun h ↦ (hfr.comp (continuous_spherePoint_left k h)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds r₀ zero_lt_one] with r hr
    have hr_le : r ≤ r₀ + 1 := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hr)).2]
    exact ae_of_all _ fun h ↦ hM _ (spherePoint_mem_closedBall k hr_le h)
  · simp [sphereKernel_of_not_measurable μ k hm, continuous_const]

/-- **Closed-ball mass bound for `sphereKernel`.** For any measure `μ` on `U(κ)`, every sphere fibre
`sphereKernel μ k r` gives the sup-norm closed ball of radius `R` in `κ → ℂ` (the polydisc
`{ω | ∀ i, ‖ω i‖ ≤ R}`) mass at most `π ^ m (m R²) ^ (m - 1) / (m - 1)! * μ univ`, where
`m = Fintype.card κ`. -/
theorem sphereKernel_closedBall_le (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ)
    (r R : ℝ) :
    sphereKernel μ k r (Metric.closedBall 0 R) ≤
      ENNReal.ofReal (π ^ Fintype.card κ * (Fintype.card κ * R ^ 2) ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)!) * μ univ := by
  by_cases hμ : SFinite μ; swap
  · simp [sphereKernel_of_not_sFinite μ k hμ]
  by_cases hm : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ spherePoint k p.1 p.2
  · rw [sphereKernel_apply_of_measurable μ k hm r, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_spherePoint_fibre hm r) measurableSet_closedBall]
    obtain hempty | ⟨h, hh⟩ := (spherePoint k r ⁻¹' Metric.closedBall 0 R).eq_empty_or_nonempty
    · rw [hempty, measure_empty, mul_zero]; exact zero_le
    rw [mem_preimage, mem_closedBall_zero_iff] at hh
    have hr_le : max r 0 ≤ Fintype.card κ * R ^ 2 := by
      refine max_le ?_ (by positivity)
      obtain hr | hr := le_total r 0
      · exact hr.trans (by positivity)
      calc r = ∑ i, ‖spherePoint k r h i‖ ^ 2 := (sum_norm_sq_spherePoint k hr h).symm
        _ ≤ ∑ _i : κ, R ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hh) 2
        _ = Fintype.card κ * R ^ 2 := by simp
    rw [sphereDensityReal]
    gcongr
    exact subset_univ _
  · simp [sphereKernel_of_not_measurable μ k hm]

variable [OpensMeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]

private theorem measurable_spherePoint (k : κ) :
    Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ spherePoint k p.1 p.2 :=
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
          ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ) := by
  rw [sphereKernel_apply_of_measurable μ k (measurable_spherePoint k) r, sphereDensityReal]
  -- After unfolding `spherePoint` the two sides agree up to the elaborated form of the matrix
  -- coercions, so `rfl` closes the goal.
  unfold spherePoint
  rfl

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
        (measurable_spherePoint_fibre (measurable_spherePoint k) r).aemeasurable, smul_eq_mul]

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
    exact lintegral_congr fun h ↦ by rw [← spherePoint, sum_norm_sq_spherePoint k hr.le h]

end SphereKernel

end Matrix.unitaryGroupOf
