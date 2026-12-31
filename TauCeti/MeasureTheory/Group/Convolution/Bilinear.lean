/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Holder

/-!
# Convolution with an integrable function for a bilinear map

Let `G` be a topological group with a measure `μ` and `L` a continuous bilinear map. For an
integrable function `a` and a bounded continuous function `b` on `G`, the integrand of the
convolution `x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ` is integrable for every `x`. The convolution
depends on `a` continuously, from the `L¹` seminorm to uniform convergence on `G`. The measure is
arbitrary and the functions have values in normed spaces.

## Main results

* `ContinuousLinearMap.integrable_apply_apply_inv_mul`: the integrand is integrable.
* `ContinuousLinearMap.tendstoUniformly_integral_inv_mul`: if `a' i` converges to `a` in `L¹`, the
  convolutions of `a' i` with `b` converge uniformly.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

variable {G E₁ E₂ F : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure G} (L : E₁ →L[ℝ] E₂ →L[ℝ] F)
  {a : G → E₁} {b : G → E₂}

/-- The convolution integrand of an integrable function and a bounded continuous function is
integrable. -/
theorem _root_.ContinuousLinearMap.integrable_apply_apply_inv_mul (ha : Integrable a μ)
    (hb : Continuous b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (x : G) :
    Integrable (fun y ↦ L (a y) (b (y⁻¹ * x))) μ :=
  L.integrable_of_bilin_of_bdd_right B ha
    (hb.comp (by fun_prop : Continuous fun y : G ↦ y⁻¹ * x)).aestronglyMeasurable
    (.of_forall fun y ↦ hB _)

/-- If the integrable functions `a' i` converge to `a` in `L¹`, their convolutions with a bounded
continuous function `b` converge uniformly to the convolution of `a` with `b`. -/
theorem _root_.ContinuousLinearMap.tendstoUniformly_integral_inv_mul {ι : Type*} {l : Filter ι}
    {a' : ι → G → E₁} (ha' : ∀ i, Integrable (a' i) μ) (ha : Integrable a μ)
    (h : Tendsto (fun i ↦ ∫ y, ‖a y - a' i y‖ ∂μ) l (𝓝 0)) (hb : Continuous b) {B : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) :
    TendstoUniformly (fun i x ↦ ∫ y, L (a' i y) (b (y⁻¹ * x)) ∂μ)
      (fun x ↦ ∫ y, L (a y) (b (y⁻¹ * x)) ∂μ) l := by
  have ht : Tendsto (fun i ↦ ‖L‖ * (∫ y, ‖a y - a' i y‖ ∂μ) * B) l (𝓝 0) := by
    simpa using (h.const_mul ‖L‖).mul_const B
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with i hi x
  rw [dist_eq_norm, ← integral_sub (L.integrable_apply_apply_inv_mul ha hb hB x)
    (L.integrable_apply_apply_inv_mul (ha' i) hb hB x)]
  refine (norm_integral_le_of_norm_le (g := fun y ↦ ‖L‖ * ‖a y - a' i y‖ * B)
    (((ha.sub (ha' i)).norm.const_mul _).mul_const _) (.of_forall fun y ↦ ?_)).trans_lt ?_
  · rw [← Pi.sub_apply, ← FunLike.coe_sub, ← map_sub]
    exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hB _) (by positivity))
  · rwa [integral_mul_const, integral_const_mul]

end TauCeti
