/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.StarConvex
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Tightness
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.IntegrableOn

/-!
# Sobolev functions on a boundary layer

Let `U` be a bounded measurable set in a finite-dimensional real normed space of dimension `n`,
contained in the closed ball of radius `H` about `x₀` and star-convex with respect to every point of
the open ball of radius `ρ` about `x₀`, for example a convex set containing that ball. The boundary
layer of width `t` is the set `U ∩ thickening t Uᶜ` of the points of `U` at distance less than `t`
from the complement. This file bounds integrals over the layer by the relative width `t / ρ`:

* for a continuously differentiable function `f` on the whole space with values in a normed space,
  `∫_layer ‖f‖ ≤ 2ⁿ (n + 2) (t / ρ) (∫_U ‖f‖ + H ∫_U ‖Df‖)`
  (`TauCeti.setIntegral_norm_inter_thickening_compl_le`);
* for `U` open in an inner product space and `u ∈ W^{1,2}(U)`,
  `∫_layer u² ≤ 2ⁿ⁺¹ (n + 2) (t / ρ) (‖u‖² + H ‖u‖ ‖∇u‖)`
  (`TauCeti.W1p.setIntegral_value_sq_inter_thickening_compl_le`).

So the `L²` norm on a layer is small like the square root of its width, which is what a function in
`H¹` gains over a function in `L²`. In domain decomposition methods the estimate is applied to the
region where neighbouring subdomains overlap.

The proof compares `f` with its dilates about `x₀`. The dilate of `U` by the factor `1 - t / ρ`
does not meet the layer, so the integral of `‖f‖` over the layer is at most the difference of its
integrals over `U` and over the dilate. That difference is of order `t / ρ` by the change of
variables formula and the fundamental theorem of calculus on the segments towards `x₀`. The bound
for Sobolev functions follows by density of the test functions of the whole space.

## References

* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Lemma 3.10.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.4.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Dilates of a star-shaped set -/

section Smooth

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {x₀ : E} {H : ℝ}

/-- The integral of a continuous function over the part of `U` outside its dilate by the factor
`r`, in the coordinates of `U`. -/
private theorem setIntegral_sdiff_dilate_eq (hUb : Bornology.IsBounded U) (hU : MeasurableSet U)
    (hstar : StarConvex ℝ x₀ U) {g : E → ℝ} (hg : Continuous g) {r : ℝ} (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) :
    ∫ x in U \ (fun x ↦ x₀ + r • (x - x₀)) '' U, g x ∂μ =
      ∫ x in U, g x ∂μ - r ^ finrank ℝ E * ∫ x in U, g (x₀ + r • (x - x₀)) ∂μ := by
  have h (x : E) : x₀ + r • (x - x₀) = (x₀ - r • x₀) + r • x := by module
  have hemb : MeasurableEmbedding fun x : E ↦ x₀ + r • (x - x₀) := by
    simp only [h]
    exact (measurableEmbedding_addLeft _).comp (measurableEmbedding_const_smul₀ hr₀.ne')
  have hsub : (fun x ↦ x₀ + r • (x - x₀)) '' U ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hstar.add_smul_sub_mem hx hr₀.le hr₁
  rw [setIntegral_sdiff (hemb.measurableSet_image.2 hU) (hg.integrableOn_of_isBounded hUb) hsub]
  have hT := (r • LinearMap.id : E →ₗ[ℝ] E).integral_image_affine (x₀ - r • x₀) g U μ
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.det_smul, LinearMap.det_id,
    mul_one, abs_of_pos (pow_pos hr₀ _), smul_eq_mul, integral_const_mul] at hT
  simp only [h, hT]

/-- The integral of a nonnegative continuous function over a dilate of `U` by a factor in
`[1/2, 1]`, in the coordinates of `U`. -/
private theorem setIntegral_comp_dilate_le (hUb : Bornology.IsBounded U) (hU : MeasurableSet U)
    (hstar : StarConvex ℝ x₀ U) {g : E → ℝ} (hg : Continuous g)
    (hg₀ : ∀ x, 0 ≤ g x) {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1) :
    ∫ x in U, g (x₀ + r • (x - x₀)) ∂μ ≤ 2 ^ finrank ℝ E * ∫ x in U, g x ∂μ := by
  have hr₀ : 0 < r := by linarith [hr.1]
  have h := setIntegral_sdiff_dilate_eq (μ := μ) hUb hU hstar hg hr₀ hr.2
  have h₀ : 0 ≤ ∫ x in U \ (fun x ↦ x₀ + r • (x - x₀)) '' U, g x ∂μ := integral_nonneg hg₀
  calc ∫ x in U, g (x₀ + r • (x - x₀)) ∂μ
      ≤ (2 * r) ^ finrank ℝ E * ∫ x in U, g (x₀ + r • (x - x₀)) ∂μ :=
        le_mul_of_one_le_left (integral_nonneg fun _ ↦ hg₀ _)
          (one_le_pow₀ (by linarith [hr.1]))
    _ = 2 ^ finrank ℝ E * (r ^ finrank ℝ E * ∫ x in U, g (x₀ + r • (x - x₀)) ∂μ) := by
        rw [mul_pow, mul_assoc]
    _ ≤ _ := by
        gcongr
        linarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The displacement bound on the segment from `x₀ + s (x - x₀)` to `x`. -/
private theorem norm_le_norm_comp_dilate_add {f : E → F} (hf : ContDiff ℝ 1 f) {s : ℝ} (hs : s ≤ 1)
    {x : E} (hx : ‖x - x₀‖ ≤ H) : ‖f x‖ ≤ ‖f (x₀ + s • (x - x₀))‖ +
      ∫ r in s..1, H * ‖fderiv ℝ f (x₀ + r • (x - x₀))‖ := by
  have _ : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hline : Differentiable ℝ fun r : ℝ ↦ f (x₀ + r • (x - x₀)) := by fun_prop
  have hle := norm_sub_le_integral_of_norm_deriv_le_of_le
    (B := fun r ↦ H * ‖fderiv ℝ f (x₀ + r • (x - x₀))‖) hs
    hline.continuous.continuousOn hline.differentiableOn (ae_of_all _ fun r _ ↦ by
      rw [(hfd _).deriv_comp_add_smul, mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [one_smul, add_sub_cancel] at hle
  linarith [norm_le_norm_add_norm_sub' (f x) (f (x₀ + s • (x - x₀)))]

/-- A continuously differentiable function differs from its dilate by the integral of its gradient
along the segments towards the centre. -/
private theorem integral_norm_le_integral_norm_comp_dilate_add (hUb : Bornology.IsBounded U)
    (hUm : MeasurableSet U) (hstar : StarConvex ℝ x₀ U) (hH : U ⊆ closedBall x₀ H) {f : E → F}
    (hf : ContDiff ℝ 1 f) {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    ∫ x in U, ‖f x‖ ∂μ ≤ ∫ x in U, ‖f (x₀ + s • (x - x₀))‖ ∂μ +
      (1 - s) * (2 ^ finrank ℝ E * (H * ∫ x in U, ‖fderiv ℝ f x‖ ∂μ)) := by
  have _ : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hfc := hf.continuous
  rcases U.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  have hH₀ : 0 ≤ H := dist_nonneg.trans (mem_closedBall.1 (hH hy))
  have hint : Integrable (Function.uncurry fun (r : ℝ) (x : E) ↦
      H * ‖fderiv ℝ f (x₀ + r • (x - x₀))‖) ((volume.restrict (uIoc s 1)).prod (μ.restrict U)) := by
    rw [Measure.prod_restrict]
    refine (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_uIcc.prod hUb.isCompact_closure) |>.mono_set
        (prod_mono uIoc_subset_uIcc subset_closure)
  have hswap := intervalIntegral_integral_swap hint
  have hint' : IntegrableOn (fun x ↦ ∫ r in s..1, H * ‖fderiv ℝ f (x₀ + r • (x - x₀))‖) U μ := by
    refine Continuous.integrableOn_of_isBounded ?_ hUb
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  calc ∫ x in U, ‖f x‖ ∂μ
      ≤ ∫ x in U, (‖f (x₀ + s • (x - x₀))‖ +
          ∫ r in s..1, H * ‖fderiv ℝ f (x₀ + r • (x - x₀))‖) ∂μ :=
        setIntegral_mono_on (Continuous.integrableOn_of_isBounded (by fun_prop) hUb)
          ((Continuous.integrableOn_of_isBounded (by fun_prop) hUb).add hint') hUm
          fun x hx ↦ norm_le_norm_comp_dilate_add hf hs.2 (mem_closedBall_iff_norm.1 (hH hx))
    _ = ∫ x in U, ‖f (x₀ + s • (x - x₀))‖ ∂μ +
          ∫ r in s..1, ∫ x in U, H * ‖fderiv ℝ f (x₀ + r • (x - x₀))‖ ∂μ := by
        rw [integral_add (Continuous.integrableOn_of_isBounded (by fun_prop) hUb) hint', hswap]
    _ ≤ _ := by
        gcongr
        refine (intervalIntegral.integral_mono_on hs.2 ?_ intervalIntegrable_const
          (g := fun _ ↦ 2 ^ finrank ℝ E * (H * ∫ x in U, ‖fderiv ℝ f x‖ ∂μ)) fun r hr ↦ ?_).trans_eq
            (by simp; ring)
        · rw [intervalIntegrable_iff]
          exact hint.integral_prod_left
        · rw [← integral_const_mul]
          exact setIntegral_comp_dilate_le hUb hUm hstar (g := fun x ↦ H * ‖fderiv ℝ f x‖)
            (by fun_prop) (fun _ ↦ by positivity) ⟨hs.1.trans hr.1, hr.2⟩

/-- The integral of `‖f‖` over the part of `U` outside its dilate by the factor `s`. -/
private theorem setIntegral_norm_sdiff_dilate_le (hU : MeasurableSet U) (hH : U ⊆ closedBall x₀ H)
    (hstar : StarConvex ℝ x₀ U) {f : E → F} (hf : ContDiff ℝ 1 f) {s : ℝ}
    (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    ∫ x in U \ (fun x ↦ x₀ + s • (x - x₀)) '' U, ‖f x‖ ∂μ ≤ 2 ^ finrank ℝ E * (1 - s) *
      (finrank ℝ E * ∫ x in U, ‖f x‖ ∂μ + H * ∫ x in U, ‖fderiv ℝ f x‖ ∂μ) := by
  have hUb : Bornology.IsBounded U := isBounded_closedBall.subset hH
  have hs₀ : 0 < s := by linarith [hs.1]
  set P := ∫ x in U, ‖f (x₀ + s • (x - x₀))‖ ∂μ
  have hP : P ≤ 2 ^ finrank ℝ E * ∫ x in U, ‖f x‖ ∂μ :=
    setIntegral_comp_dilate_le hUb hU hstar hf.continuous.norm (fun _ ↦ norm_nonneg _) hs
  have hbern : 1 - s ^ finrank ℝ E ≤ finrank ℝ E * (1 - s) := by
    have := one_add_mul_le_pow (a := s - 1) (by linarith) (finrank ℝ E)
    rw [add_sub_cancel] at this
    linarith
  rw [setIntegral_sdiff_dilate_eq hUb hU hstar hf.continuous.norm hs₀ hs.2]
  calc _ ≤ (1 - s ^ finrank ℝ E) * P +
        (1 - s) * (2 ^ finrank ℝ E * (H * ∫ x in U, ‖fderiv ℝ f x‖ ∂μ)) := by
        linarith [integral_norm_le_integral_norm_comp_dilate_add (μ := μ) hUb hU
          hstar hH hf hs]
    _ ≤ finrank ℝ E * (1 - s) * (2 ^ finrank ℝ E * ∫ x in U, ‖f x‖ ∂μ) +
        (1 - s) * (2 ^ finrank ℝ E * (H * ∫ x in U, ‖fderiv ℝ f x‖ ∂μ)) := by
        have hP₀ : 0 ≤ P := integral_nonneg fun _ ↦ norm_nonneg _
        have hs₁ : 0 ≤ finrank ℝ E * (1 - s) :=
          mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hs.2)
        exact add_le_add_left (mul_le_mul hbern hP hP₀ hs₁) _
    _ = _ := by ring

end Smooth

section Estimate

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {x₀ : E} {ρ H t : ℝ}

/-- **Integrals over a boundary layer.** Let the measurable set `U` lie in the closed ball of radius
`H` about `x₀` and be star-convex with respect to every point of the open ball of radius `ρ > 0`
about `x₀`. Then for a continuously differentiable function `f` with values in a normed space, the
integral of `‖f‖` over the points of `U` at distance less than `t` from the complement of `U` is at
most `2ⁿ (n + 2) (t / ρ) (∫_U ‖f‖ + H ∫_U ‖Df‖)`, where `n` is the dimension of the space. -/
theorem setIntegral_norm_inter_thickening_compl_le (hU : MeasurableSet U)
    (hH : U ⊆ closedBall x₀ H) (hρ : 0 < ρ) (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y U)
    (ht : 0 ≤ t) {f : E → F} (hf : ContDiff ℝ 1 f) :
    ∫ x in U ∩ thickening t Uᶜ, ‖f x‖ ∂μ ≤ 2 ^ finrank ℝ E * (finrank ℝ E + 2) * (t / ρ) *
      (∫ x in U, ‖f x‖ ∂μ + H * ∫ x in U, ‖fderiv ℝ f x‖ ∂μ) := by
  have hUb : Bornology.IsBounded U := isBounded_closedBall.subset hH
  rcases U.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  have hH₀ : 0 ≤ H := dist_nonneg.trans (mem_closedBall.1 (hH hy))
  have hfi : IntegrableOn (fun x ↦ ‖f x‖) U μ :=
    hf.continuous.norm.integrableOn_of_isBounded hUb
  set n := finrank ℝ E
  set I := ∫ x in U, ‖f x‖ ∂μ
  set B := ∫ x in U, ‖fderiv ℝ f x‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have _ : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have htρ : 0 ≤ t / ρ := by positivity
  rcases lt_or_ge (1 / 2) (t / ρ) with hlarge | hsmall
  · -- On a wide layer the integral over all of `U` suffices.
    calc ∫ x in U ∩ thickening t Uᶜ, ‖f x‖ ∂μ ≤ I :=
          setIntegral_mono_set hfi (ae_of_all _ fun _ ↦ norm_nonneg _)
            (ae_of_all _ inter_subset_left)
      _ ≤ (1 * 2 * (t / ρ)) * I := le_mul_of_one_le_left hI (by linarith)
      _ ≤ 2 ^ n * (n + 2) * (t / ρ) * (I + H * B) := by
          gcongr
          · linarith [n.cast_nonneg (α := ℝ)]
          · exact le_add_of_nonneg_right (by positivity)
  -- A narrow layer lies outside the dilate of `U` by the factor `1 - t / ρ`.
  have hlayer : U ∩ thickening t Uᶜ ⊆ U \ (fun x ↦ x₀ + (1 - t / ρ) • (x - x₀)) '' U := by
    rintro x ⟨hxU, hx⟩
    refine ⟨hxU, ?_⟩
    rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hzU, hz⟩ := mem_thickening_iff.1 hx
    refine hzU (interior_subset (ball_add_smul_sub_subset_interior_of_forall_starConvex
      (t := 1 - t / ρ) hstar (subset_closure hy) (by linarith) (by linarith) ?_))
    rwa [sub_sub_cancel, div_mul_cancel₀ _ hρ.ne', mem_ball']
  calc ∫ x in U ∩ thickening t Uᶜ, ‖f x‖ ∂μ
      ≤ ∫ x in U \ (fun x ↦ x₀ + (1 - t / ρ) • (x - x₀)) '' U, ‖f x‖ ∂μ :=
        setIntegral_mono_set (hfi.mono_set sdiff_subset) (ae_of_all _ fun _ ↦ norm_nonneg _)
          (ae_of_all _ hlayer)
    _ ≤ 2 ^ n * (1 - (1 - t / ρ)) * (n * I + H * B) :=
        setIntegral_norm_sdiff_dilate_le hU hH (hstar x₀ (mem_ball_self hρ)) hf
          ⟨by linarith, by linarith⟩
    _ = 2 ^ n * (t / ρ) * (n * I + H * B) := by rw [sub_sub_cancel]
    _ ≤ 2 ^ n * (t / ρ) * ((n + 2) * (I + H * B)) := by
        have h₁ : 0 ≤ H * B := by positivity
        have h₂ : 0 ≤ n * (H * B) := by positivity
        gcongr
        linarith
    _ = _ := by ring

end Estimate

/-! ### Sobolev functions -/

section Sobolev

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Opens E} {x₀ : E} {ρ H t : ℝ}

/-- The estimate for the restriction of a test function `φ` of the whole space, from the estimate
for smooth functions applied to `φ²`. -/
private theorem setIntegral_value_sq_restrictL_ofTestFunctionₗ_le
    (hH : (U : Set E) ⊆ closedBall x₀ H) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (U : Set E)) (ht : 0 ≤ t)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    let w := W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ μ ⊤ 2 φ)
    ∫ x in U ∩ thickening t (U : Set E)ᶜ, W1p.value w x ^ 2 ∂μ ≤
      2 ^ (finrank ℝ E + 1) * (finrank ℝ E + 2) * (t / ρ) *
        (‖W1p.value w‖ ^ 2 + H * (‖W1p.value w‖ * ‖W1p.gradient w‖)) := by
  intro w
  have hw : W1p.value w =ᵐ[μ.restrict (U : Set E)] φ :=
    W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
  have hw' : W1p.gradient w =ᵐ[μ.restrict (U : Set E)] ∇ (φ : E → ℝ) :=
    W1p.gradient_restrictL_ofTestFunctionₗ_ae le_top φ
  have hφ : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have h := setIntegral_norm_inter_thickening_compl_le (μ := μ) U.isOpen.measurableSet hH hρ hstar
    ht (hφ.pow 2)
  have hval : ∫ x in U, ‖φ x ^ 2‖ ∂μ = ‖W1p.value w‖ ^ 2 := by
    simp only [norm_pow]
    exact (Lp.norm_sq_eq_integral_of_ae_eq hw).symm
  have hgrad : ∫ x in U, ‖fderiv ℝ (fun x ↦ φ x ^ 2) x‖ ∂μ ≤
      2 * (‖W1p.value w‖ * ‖W1p.gradient w‖) := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
      (Lp.integral_norm_mul_norm_le (W1p.value w) (W1p.gradient w)) two_pos.le)
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hw, hw'] with x hx hx'
    rw [hx, hx', norm_gradient_eq_norm_fderiv, fderiv_fun_pow _ (hφ.differentiable one_ne_zero x)]
    simp [norm_smul, mul_assoc]
  have hlayer : ∫ x in U ∩ thickening t (U : Set E)ᶜ, ‖φ x ^ 2‖ ∂μ =
      ∫ x in U ∩ thickening t (U : Set E)ᶜ, W1p.value w x ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hw] with x hx
    rw [hx, norm_pow, Real.norm_eq_abs, sq_abs]
  rw [hlayer, hval] at h
  rcases (U : Set E).eq_empty_or_nonempty with hU | ⟨y, hy⟩
  · have h₀ : ‖W1p.value w‖ = 0 := by simpa [hU] using hval.symm
    simp [hU, h₀]
  have hH₀ : 0 ≤ H := dist_nonneg.trans (mem_closedBall.1 (hH hy))
  refine h.trans ?_
  calc _ ≤ 2 ^ finrank ℝ E * (finrank ℝ E + 2) * (t / ρ) *
        (2 * ‖W1p.value w‖ ^ 2 + H * (2 * (‖W1p.value w‖ * ‖W1p.gradient w‖))) := by
        gcongr
        linarith [sq_nonneg ‖W1p.value w‖]
    _ = _ := by ring

/-- **Square-integrals of Sobolev functions over a boundary layer.** Let the bounded open set `U`
lie in the closed ball of radius `H` about `x₀` and be star-convex with respect to every point of
the open ball of radius `ρ > 0` about `x₀`. Then for `u ∈ W^{1,2}(U)`, the integral of `u²` over the
points of `U` at distance less than `t` from the complement of `U` is at most
`2ⁿ⁺¹ (n + 2) (t / ρ) (‖u‖² + H ‖u‖ ‖∇u‖)`, with norms in `L²(U)` and `n` the dimension of the
space. -/
theorem W1p.setIntegral_value_sq_inter_thickening_compl_le (hH : (U : Set E) ⊆ closedBall x₀ H)
    (hρ : 0 < ρ) (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (U : Set E)) (ht : 0 ≤ t)
    (u : W1p μ U 2) :
    ∫ x in U ∩ thickening t (U : Set E)ᶜ, W1p.value u x ^ 2 ∂μ ≤
      2 ^ (finrank ℝ E + 1) * (finrank ℝ E + 2) * (t / ρ) *
        (‖W1p.value u‖ ^ 2 + H * (‖W1p.value u‖ * ‖W1p.gradient u‖)) := by
  set S := (U : Set E) ∩ thickening t (U : Set E)ᶜ
  have hrestrict : (μ.restrict (U : Set E)).restrict S = μ.restrict S :=
    Measure.restrict_restrict_of_subset inter_subset_left
  -- The integral over the layer is a squared norm, so it depends continuously on `u`.
  have hnorm (v : W1p μ U 2) : ∫ x in S, W1p.value v x ^ 2 ∂μ =
      ‖LpToLpRestrictCLM E ℝ ℝ (μ.restrict U) 2 S (W1p.value v)‖ ^ 2 := by
    rw [Lp.norm_LpToLpRestrictCLM_sq, hrestrict]
    simp only [Real.norm_eq_abs, sq_abs]
  have hdense : DenseRange fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
      W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ μ ⊤ 2 φ) := by
    have h := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_forall_starConvex (mu := μ)
      (p := 2) ENNReal.ofNat_ne_top 1 hρ hstar
    simp only [Wkp.restrictL_one, Wkp.ofTestFunctionₗ_one] at h
    exact h
  refine hdense.induction_on u ?_ fun φ ↦ ?_
  · simp only [hnorm]
    apply isClosed_le <;> fun_prop
  · exact setIntegral_value_sq_restrictL_ofTestFunctionₗ_le hH hρ hstar ht φ

end Sobolev

end TauCeti
