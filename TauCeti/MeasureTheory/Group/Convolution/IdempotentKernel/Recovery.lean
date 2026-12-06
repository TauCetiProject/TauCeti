/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recovering a function from its smoothed translates

On the image of the right integral operator of an idempotent kernel `e`, applying that operator
again after smoothing against another kernel acts by a scalar. The scalar is the pairing of the
smoothing kernel with the normalized conjugate of `e`. Thus a bound on the smoothed translates of
a point controls the original value whenever the scalar pairing is nonzero. A majorant may grow
with the translating element, as long as it is integrable against `‖e‖`.

This is the convolution step in `New.Exchange.norm_le_half_of_le_firstMinimum` in
[grh-lean, `New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean
-/

public section

open MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti.IsIdempotentKernel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] {e k : G → ℂ}

/-- Compressing the right integral operator of `k` by the idempotent kernel `e` gives
multiplication by the integral pairing of `k` with `g ↦ conj (e g) / e 1` on the image of `e`. -/
theorem rightRegularIntegral_rightRegularIntegral_rightRegularIntegral_eq_integral_smul
    (he : IsIdempotentKernel e μ) (hk : Integrable k μ) (f : G →ᵇ ℂ) :
    rightRegularIntegral e μ (rightRegularIntegral k μ (rightRegularIntegral e μ f)) =
      (∫ h, k h * (conj (e h) / e 1) ∂μ) • rightRegularIntegral e μ f := by
  set F := rightRegularIntegral e μ f
  have hF : rightRegularIntegral e μ F = F :=
    DFunLike.congr_fun he.isIdempotentElem_rightRegularIntegral.eq f
  ext x
  have hprod : Integrable (fun z : G × G ↦ (e z.1 * k z.2) * F (x * z.1 * z.2)) (μ.prod μ) :=
    (he.integrable.mul_prod hk).mul_bdd
      ((F.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable)
      (.of_forall fun z ↦ F.norm_coe_le_norm (x * z.1 * z.2))
  have hsandwich (h : G) :
      (∫ g, e g * F (x * g * h) ∂μ) = (conj (e h) / e 1) * F x := by
    have htranslate := congrFun (congrArg DFunLike.coe
      (he.rightRegularIntegral_compContinuous_mulRight_rightRegularIntegral F h)) x
    rw [hF] at htranslate
    simpa only [rightRegularIntegral_apply he.integrable,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mulRight,
      smul_apply, smul_eq_mul, he.apply_inv] using htranslate
  -- Integrate the compression of each right translate against `k`.
  rw [rightRegularIntegral_apply he.integrable, smul_apply, smul_eq_mul]
  calc
    (∫ g, e g * rightRegularIntegral k μ F (x * g) ∂μ) =
        ∫ g, ∫ h, (e g * k h) * F (x * g * h) ∂μ ∂μ := by
      simp only [rightRegularIntegral_apply hk, ← integral_const_mul, mul_assoc]
    _ = ∫ h, ∫ g, (e g * k h) * F (x * g * h) ∂μ ∂μ := integral_integral_swap hprod
    _ = (∫ h, k h * (conj (e h) / e 1) ∂μ) * F x := by
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun h ↦ ?_)
      calc
        (∫ g, (e g * k h) * F (x * g * h) ∂μ) = k h * ∫ g, e g * F (x * g * h) ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun g ↦ by ring)
        _ = _ := by rw [hsandwich]; ring

/-- A bound on the smoothed translates `rightRegularIntegral k μ F (x * g)` controls the
unsmoothed value at `x` times the modulus of the kernel pairing. The error is integrated against
`‖e‖`; no uniform bound on the smoothed translates is required. -/
theorem norm_integral_mul_norm_le_integral_of_norm_rightRegularIntegral_le
    (he : IsIdempotentKernel e μ)
    (hk : Integrable k μ) {F : G →ᵇ ℂ} (hF : rightRegularIntegral e μ F = F) (x : G)
    {B : G → ℝ} (hB : Integrable (fun g ↦ ‖e g‖ * B g) μ)
    (htest : ∀ᵐ g ∂μ, ‖rightRegularIntegral k μ F (x * g)‖ ≤ B g) :
    ‖∫ h, k h * (conj (e h) / e 1) ∂μ‖ * ‖F x‖ ≤ ∫ g, ‖e g‖ * B g ∂μ := by
  have h := congrFun (congrArg DFunLike.coe
    (he.rightRegularIntegral_rightRegularIntegral_rightRegularIntegral_eq_integral_smul hk F)) x
  rw [hF, smul_apply, smul_eq_mul] at h
  rw [← norm_mul, ← h, rightRegularIntegral_apply he.integrable]
  refine norm_integral_le_of_norm_le hB ?_
  filter_upwards [htest] with g hg
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)

end TauCeti.IsIdempotentKernel
