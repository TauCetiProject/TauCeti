/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration by parts for vector measures

The cumulative function `x ↦ ν (Iic x)` of a vector measure of finite variation has
measure-valued distributional derivative `ν`. We express this through integration by parts
against compactly supported continuously differentiable scalar functions. Atoms are included:
no continuity of the cumulative function or absolute continuity of `ν` is required.

The proof combines Mathlib's `VectorMeasure.integral_integral_smul_swap` with its
`HasCompactSupport.integral_Ioi_deriv_eq` fundamental theorem of calculus on a half-line.
This is the bridge between cumulative measures and weak derivatives for one-dimensional
functions of bounded variation.

The second result is the product rule on an interval `(c, d]` for two vector measures of finite
variation on `(c, d]` (`MeasureTheory.VectorMeasure.setIntegral_Ioc_eq_sub_of_apply`): if the masses
of `ν` on `(c, x]`, for `x ∈ (c, d]`, are the increments `g x - g c`, and `μ` has mass `e - f y` on
`[y, d]`, for `y ∈ (c, d]`, and mass `e - e'` on `(c, d]`, then `∫ f dν + ∫ g dμ` over `(c, d]` is
`B e (g d) - B e' (g c)`. The endpoint values `e` and `e'` need not be `f d` and `f c`, so the
integrand `f` may be the left-value path of a path with jumps. The order may have gaps, as in `ℕ`.

## Provenance

`MeasureTheory.VectorMeasure.setIntegral_Ioc_eq_sub_of_apply` follows the proof of Mathlib's
`BoundedVariationOn.setIntegral_Icc_rightLim_sub_leftLim_eq`, in
`Mathlib/MeasureTheory/VectorMeasure/IntegrationByParts.lean` (Copyright (c) 2026 Sébastien Gouëzel,
author Sébastien Gouëzel, Apache 2.0): Fubini's theorem applied to the indicator of a triangle.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (functions of one variable).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.VectorMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integration by parts for the cumulative function of a vector measure of finite variation.
The measure may have atoms or a singular continuous part. -/
theorem integral_deriv_smul_apply_Iic_eq_neg_integral
    (ν : VectorMeasure ℝ E) [IsFiniteMeasure ν.variation] {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    ∫ x, deriv φ x • ν (Iic x) = -∫ᵛ x, φ x ∂•ν := by
  -- Restrict Lebesgue measure to the derivative's support to apply finite-measure Fubini.
  let K := tsupport (deriv φ)
  let μ := volume.restrict K
  have hK : IsCompact K := hcφ.deriv.isCompact
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have : IsFiniteMeasure μ.toSignedMeasure.variation := by
    rw [Measure.variation_toSignedMeasure]
    infer_instance
  have hdφ : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcφ.deriv
  have hkernel : Integrable (Function.uncurry fun x y : ℝ ↦
      (Iic x).indicator (fun _ ↦ deriv φ x) y) (μ.prod ν.variation) := by
    convert (hdφ.integrableOn.comp_fst ν.variation).indicator
      (measurableSet_le measurable_snd measurable_fst) using 1
    ext p
    simp [Function.uncurry, indicator]
  have hswap := VectorMeasure.integral_integral_smul_swap
    (μ := μ.toSignedMeasure) (ν := ν) (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E))
    (f := fun x y : ℝ ↦ (Iic x).indicator (fun _ ↦ deriv φ x) y)
    (by simpa using hkernel)
  have hscalar : ContinuousLinearMap.lsmul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    ext
    simp
  have hinner (y : ℝ) :
      ∫ᵛ x, (Iic x).indicator (fun _ ↦ deriv φ x) y ∂•μ.toSignedMeasure = -φ y := by
    rw [hscalar, VectorMeasure.integral_toSignedMeasure]
    have heq : (fun x ↦ (Iic x).indicator (fun _ ↦ deriv φ x) y) =
        (Ici y).indicator (deriv φ) := by
      ext x
      simp only [indicator, mem_Iic, mem_Ici]
    rw [heq]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]),
      MeasureTheory.integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi]
    exact hcφ.integral_Ioi_deriv_eq hφ y
  simp only [VectorMeasure.integral_toSignedMeasure, hinner,
    VectorMeasure.integral_fun_neg] at hswap
  simp only [VectorMeasure.integral_indicator_const _ measurableSet_Iic,
    ContinuousLinearMap.lsmul_apply] at hswap
  rw [← hswap]
  exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]).symm

/-- Fubini's theorem on the triangle `{(x, y) | c < y ≤ x ≤ d}`, for the two paths of the product
rule: both are integrable, and the integrals of their increments agree. -/
private lemma integrableOn_and_setIntegral_sub_eq {α F G : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : VectorMeasure α E) (ν : VectorMeasure α F) (B : E →L[ℝ] F →L[ℝ] G) {f : α → E} {g : α → F}
    {e : E} {c d : α} [IsFiniteMeasure (μ.restrict (Ioc c d)).variation]
    [IsFiniteMeasure (ν.restrict (Ioc c d)).variation]
    (hμ : ∀ y ∈ Ioc c d, μ (Icc y d) = e - f y) (hν : ∀ x ∈ Ioc c d, ν (Ioc c x) = g x - g c) :
    μ.IntegrableOn g (Ioc c d) ∧ ν.IntegrableOn f (Ioc c d) ∧
      ∫ᵛ x in Ioc c d, (g x - g c) ∂[B.flip; μ] = ∫ᵛ y in Ioc c d, (e - f y) ∂[B; ν] := by
  -- The indicator of the triangle, and its two partial integrals.
  have hk : Integrable (Function.uncurry fun x y : α ↦ (Iic x).indicator (1 : α → ℝ) y)
      ((μ.restrict (Ioc c d)).variation.prod (ν.restrict (Ioc c d)).variation) := by
    refine ((MeasureTheory.integrable_const (1 : ℝ)).indicator
      (measurableSet_le measurable_snd measurable_fst)).congr (.of_forall fun p ↦ ?_)
    simp [Function.uncurry, indicator_apply]
  have hx : EqOn (fun x ↦ ∫ᵛ y in Ioc c d, (Iic x).indicator 1 y ∂•ν) (fun x ↦ g x - g c)
      (Ioc c d) := fun x hx ↦ by
    beta_reduce
    rw [Pi.one_def, integral_indicator_const _ measurableSet_Iic,
      restrict_apply _ measurableSet_Ioc measurableSet_Iic, Iic_inter_Ioc_of_le hx.2, hν x hx]
    simp
  have hy : EqOn (fun y ↦ ∫ᵛ x in Ioc c d, (Iic x).indicator 1 y ∂•μ) (fun y ↦ e - f y)
      (Ioc c d) := fun y hy ↦ by
    have h_ind : (fun x ↦ (Iic x).indicator (1 : α → ℝ) y) = (Ici y).indicator fun _ ↦ (1 : ℝ) :=
      funext fun x ↦ by simp [indicator_apply]
    have h_inter : Ici y ∩ Ioc c d = Icc y d := by
      ext x
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hy.1.trans_le h.1, h.2⟩⟩
    beta_reduce
    rw [h_ind, integral_indicator_const _ measurableSet_Ici,
      restrict_apply _ measurableSet_Ioc measurableSet_Ici, h_inter, hμ y hy]
    simp
  -- Both paths are integrable because these partial integrals are.
  have hgi : μ.IntegrableOn g (Ioc c d) := by
    refine ((hk.integral_vectorMeasure_prod_left
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F))).add
      (MeasureTheory.integrable_const (g c))).congr ?_
    rw [variation_restrict measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hxm
    simp only [Pi.add_apply, Function.uncurry_apply_pair, hx hxm, sub_add_cancel]
  have hfi : ν.IntegrableOn f (Ioc c d) := by
    refine ((MeasureTheory.integrable_const e).sub (hk.swap.integral_vectorMeasure_prod_left
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)))).congr ?_
    rw [variation_restrict measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hym
    simp only [Pi.sub_apply, Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair,
      hy hym, sub_sub_cancel]
  refine ⟨hgi, hfi, ?_⟩
  rw [← setIntegral_congr_fun hx, ← setIntegral_congr_fun hy]
  exact integral_integral_smul_swap hk

/-- The product rule on an interval `(c, d]` for two vector measures `μ` and `ν` of finite
variation on `(c, d]`. Suppose that `μ` has mass `e - f y` on `[y, d]`, for `y ∈ (c, d]`, and mass
`e - e'` on `(c, d]`, and that `ν` has mass `g x - g c` on `(c, x]`, for `x ∈ (c, d]`. Then the
integral of `f` against `ν` over `(c, d]` is `B e (g d) - B e' (g c)` minus the integral of `g`
against `μ` over `(c, d]`. With `e = f d` and `e' = f c`, these conditions on `μ` say that
`μ (Ioo c x) = f x - f c` for `x ∈ (c, d]` and that `μ (Ioc c d) = f d - f c`. If `f` is the
left-value path of a path with values `e` at `d` and `e'` at `c`, this is the product rule with
jumps. The integrability of `f` and `g` follows from these conditions. -/
theorem setIntegral_Ioc_eq_sub_of_apply {α F G : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (μ : VectorMeasure α E) (ν : VectorMeasure α F) (B : E →L[ℝ] F →L[ℝ] G) {f : α → E} {g : α → F}
    {e e' : E} {c d : α} (hμv : μ.variation (Ioc c d) ≠ ∞) (hνv : ν.variation (Ioc c d) ≠ ∞)
    (hcd : c ≤ d) (hμ : ∀ y ∈ Ioc c d, μ (Icc y d) = e - f y)
    (hν : ∀ x ∈ Ioc c d, ν (Ioc c x) = g x - g c) (hμd : μ (Ioc c d) = e - e') :
    ∫ᵛ x in Ioc c d, f x ∂[B; ν] =
      B e (g d) - B e' (g c) - ∫ᵛ x in Ioc c d, g x ∂[B.flip; μ] := by
  rcases hcd.eq_or_lt with rfl | hcd
  · simp [show e = e' from sub_eq_zero.1 (by simpa using hμd.symm)]
  have : IsFiniteMeasure (μ.variation.restrict (Ioc c d)) := isFiniteMeasure_restrict.2 hμv
  have : IsFiniteMeasure (ν.variation.restrict (Ioc c d)) := isFiniteMeasure_restrict.2 hνv
  have : IsFiniteMeasure (μ.restrict (Ioc c d)).variation := by
    rwa [variation_restrict measurableSet_Ioc]
  have : IsFiniteMeasure (ν.restrict (Ioc c d)).variation := by
    rwa [variation_restrict measurableSet_Ioc]
  obtain ⟨hgi, hfi, hswap⟩ := integrableOn_and_setIntegral_sub_eq μ ν B hμ hν
  have hgc : ∫ᵛ x in Ioc c d, (g x - g c) ∂[B.flip; μ] =
      ∫ᵛ x in Ioc c d, g x ∂[B.flip; μ] - B (e - e') (g c) := by
    rw [integral_fun_sub hgi (MeasureTheory.integrable_const _), setIntegral_const, hμd,
      ContinuousLinearMap.flip_apply]
  have hef : ∫ᵛ y in Ioc c d, (e - f y) ∂[B; ν] =
      B e (g d - g c) - ∫ᵛ y in Ioc c d, f y ∂[B; ν] := by
    rw [integral_fun_sub (MeasureTheory.integrable_const _) hfi, setIntegral_const,
      hν d (right_mem_Ioc.2 hcd)]
  rw [hgc, hef] at hswap
  simp only [map_sub, sub_apply] at hswap
  linear_combination (norm := abel) hswap

end MeasureTheory.VectorMeasure
