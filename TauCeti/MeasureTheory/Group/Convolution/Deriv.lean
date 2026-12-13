/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Right differentiation of group convolutions

Convolving a bounded continuous function with an integrable kernel transfers a right derivative
of the kernel to the convolution. The derivative kernel need only be continuous and integrable;
there is no compact support condition or integrable pointwise majorant for its nearby translates.
This lets differentiated reproducing kernels compute the derivatives of functions they reproduce.

The derivative transfer is the convolution step in `New.exists_derivative_kernels` in
`New/Spanning/Bessel/SchurBound.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`).
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

namespace BoundedContinuousFunction

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

/-- Along a continuous path of right translates, the convolution with a bounded continuous
function differentiates by replacing the kernel with its derivative. Both the kernel and its
continuous derivative are integrable. The derivative identity for the kernel only needs to
hold on a common neighborhood of `t` for all starting points `z`. -/
theorem hasDerivAt_integral_smul_comp_inv_mul_mul [SFinite μ]
    (F : G →ᵇ E) {k k' : G → 𝕜} (hk : Integrable k μ) (hk' : Integrable k' μ)
    (hc' : Continuous k') {γ : ℝ → G} (hγ : Continuous γ) {t : ℝ}
    (hd : ∀ᶠ u in 𝓝 t, ∀ z, HasDerivAt (fun s : ℝ ↦ k (z * γ s)) (k' (z * γ u)) u)
    (x : G) :
    HasDerivAt (fun s : ℝ ↦ ∫ y, k (y⁻¹ * (x * γ s)) • F y ∂μ)
      (∫ y, k' (y⁻¹ * (x * γ t)) • F y ∂μ) t := by
  by_cases hE : CompleteSpace E
  case neg => simpa only [integral_of_not_completeSpace hE] using hasDerivAt_const t (0 : E)
  let A (j : G → 𝕜) (s : ℝ) (y : G) := j (y⁻¹ * (x * γ s)) • F y
  have hmp (s : ℝ) : MeasurePreserving (fun y : G ↦ y⁻¹ * (x * γ s)) μ μ := by
    simpa only [mul_inv_rev, inv_inv] using Measure.measurePreserving_mul_right_inv μ (x * γ s)⁻¹
  have hint (j : G → 𝕜) (hj : Integrable j μ) (s : ℝ) : Integrable (A j s) μ :=
    ((hmp s).integrable_comp_of_integrable hj).smul_bdd ‖F‖
      F.continuous.stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall F.norm_coe_le_norm)
  have hbound (a : 𝕜) (y : G) : ‖a • F y‖ ≤ ‖a‖ * ‖F‖ :=
    (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (F.norm_coe_le_norm y) (norm_nonneg _))
  -- Fix the kernel by a change of variables before applying dominated convergence.
  have hcont : Continuous fun s ↦ ∫ y, A k' s y ∂μ := by
    have heq (s : ℝ) : (∫ y, A k' s y ∂μ) = ∫ y, k' y • F (x * γ s * y⁻¹) ∂μ := by
      simpa [A, div_eq_mul_inv, ← mul_assoc] using
        (integral_div_left_eq_self (A k' s) μ (x * γ s)).symm
    simp_rw [heq]
    exact continuous_of_dominated (fun s ↦ (hk'.smul_bdd ‖F‖
      (F.continuous.comp (continuous_const.mul continuous_inv)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ F.norm_coe_le_norm (x * γ s * y⁻¹))).aestronglyMeasurable)
      (fun s ↦ Eventually.of_forall fun y ↦ hbound (k' y) (x * γ s * y⁻¹))
      (hk'.norm.mul_const _) (Eventually.of_forall fun y ↦ by fun_prop)
  -- Integrate the pointwise fundamental theorem on intervals staying in the neighborhood.
  have hFTC : ∀ᶠ s in 𝓝 t, (∫ u in t..s, ∫ y, A k' u y ∂μ) =
      (∫ y, A k s y ∂μ) - ∫ y, A k t y ∂μ := by
    obtain ⟨a, b, ht, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hd
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    let ν := volume.restrict (uIoc t s)
    have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hm : Continuous (Function.uncurry (A k')) := by unfold Function.uncurry A; fun_prop
    have hmeas := hm.stronglyMeasurable.aestronglyMeasurable (μ := ν.prod μ)
    have hprod : Integrable (Function.uncurry (A k')) (ν.prod μ) := by
      refine (integrable_prod_iff hmeas).2 ⟨Eventually.of_forall (hint k' hk'), ?_⟩
      refine (integrable_const (∫ y, ‖k' y‖ * ‖F‖ ∂μ)).mono'
        hmeas.norm.integral_prod_right' (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        ← (hmp u).integral_comp' (f := (MeasurableEquiv.inv G).trans
          (MeasurableEquiv.mulRight (x * γ u)))
          (fun y ↦ ‖k' y‖ * ‖F‖)]
      exact integral_mono (hint k' hk' u).norm
        ((hmp u).integrable_comp_of_integrable (hk'.norm.mul_const _)) fun y ↦ hbound _ y
    rw [intervalIntegral_integral_swap hprod, ← integral_sub (hint k hk s) (hint k hk t)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u hu
      simpa only [A, ← mul_assoc] using
        (hab (ordConnected_Ioo.uIcc_subset ht hs hu) (y⁻¹ * x)).smul_const (F y)
    · exact (by unfold A; fun_prop : Continuous fun u ↦ A k' u y).intervalIntegrable t s
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  exact (hasDerivAt_sub_const_iff _).1 (hderiv.congr_of_eventuallyEq (EventuallyEq.symm hFTC))

/-- The right derivative of a kernel reproduced by convolution with `F` is still reproduced by
that same convolution. It suffices that the kernel derivative identity holds near a single
parameter `t`. In particular, this applies to successive derivatives of a bounded idempotent
kernel, with the undifferentiated kernel on the left. -/
theorem integral_mul_inv_mul_of_hasDerivAt [SFinite μ] (F : G →ᵇ 𝕜)
    {k k' : G → 𝕜} (hk : Integrable k μ) (hk' : Integrable k' μ) (hc' : Continuous k')
    {γ : ℝ → G} (hγ : Continuous γ) {t : ℝ}
    (hd : ∀ᶠ u in 𝓝 t, ∀ z, HasDerivAt (fun s : ℝ ↦ k (z * γ s)) (k' (z * γ u)) u)
    (h : ∀ x, ∫ y, F y * k (y⁻¹ * x) ∂μ = k x) (x : G) :
    ∫ y, F y * k' (y⁻¹ * x) ∂μ = k' x := by
  let z := x * (γ t)⁻¹
  have hconv := F.hasDerivAt_integral_smul_comp_inv_mul_mul hk hk' hc' hγ hd z
  simp only [smul_eq_mul, mul_comm _ (F _), h] at hconv
  simpa [z, mul_assoc] using hconv.unique (hd.self_of_nhds z)

end BoundedContinuousFunction
