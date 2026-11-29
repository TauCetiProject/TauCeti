/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Normed.Group.Peak
import TauCeti.MeasureTheory.Integral.Bochner.WeightedOrthogonality

/-!
# Isolation estimates for theta kernels

A peak of a nonzero bounded normed-group-valued function has norm greater than half the supremum
norm. An averaged family of orthogonality identities and a reproducing formula bound a kernel at
the basepoint. The average and reproduction are retained explicitly; a single zero integral does
not carry this estimate. A normalized kernel average gives the sharper constant, while the
factor-two bound supplied by a peak gives the `(4 * B + 1) * δ` constant needed for the isolation
argument.

## Main results

* `TauCeti.ThetaLift.norm_apply_le_of_isolation_family`: general scaled isolation estimate.
* `TauCeti.ThetaLift.norm_apply_le_of_normalized_isolation_family`:
  normalized `(2 * B + w e) * δ` estimate.
* `TauCeti.ThetaLift.norm_apply_le_of_factor_two_bound_of_weight_le_one`:
  `(4 * B + 1) * δ` estimate.
* `TauCeti.ThetaLift.norm_apply_le_of_isPeak_of_act`: peak-orbit isolation corollary.

## References

The arguments follow [ShortProof](https://github.com/lsernau/grh-lean), `lsernau/grh-lean` at
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, file
`grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean`. The abstract formulation makes
the averaged orthogonality and reproducing hypotheses explicit. The proofs are independent.
-/

public noncomputable section

open scoped ComplexConjugate
open MeasureTheory

namespace TauCeti.ThetaLift

/-- Averaged orthogonality and reproduction give the scaled isolation bound. -/
theorem norm_apply_le_of_isolation_family
    {X G Θ : Type*} [MeasurableSpace G] [MeasurableSpace Θ]
    {μ : Measure G} {ν : Measure Θ} [SFinite μ] [IsProbabilityMeasure ν]
    {F : X → ℂ} {x : X} {e : G} {m m' : G → ℂ} {w : G → ℝ}
    {K K₀ : G → ℂ} {K' : Θ → G → ℂ} {W : Θ → G → ℂ} {B δ I r : ℝ}
    (hI : 0 < I) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hFx : F x ≠ 0)
    (hq : Integrable (fun h ↦ ‖m' h‖ * w h) μ)
    (hq_le : (∫ h, ‖m' h‖ * w h ∂μ) ≤ B * I)
    (hK : ∀ h, ‖K h - K₀ h‖ ≤ δ * w h)
    (hK' : ∀ θ h, ‖K' θ h - K₀ h‖ ≤ δ * w h)
    (hW_le : ∀ θ h, ‖W θ h‖ ≤ r * ‖F x‖)
    (hW_mean : ∀ h, ∫ θ, W θ h ∂ν = starRingEnd ℂ (m h * F x))
    (hW_int : Integrable (Function.uncurry fun θ h ↦ W θ h * K h * m' h) (ν.prod μ))
    (hint' : ∀ θ, Integrable (fun h ↦ W θ h * K' θ h * m' h) μ)
    (horth : ∀ θ, ∫ h, W θ h * K' θ h * m' h ∂μ = 0)
    (hrepr : (∫ h, (K h * m' h) * starRingEnd ℂ (m h * F x) ∂μ) =
      (I : ℂ) * (K e * m' e) * starRingEnd ℂ (F x))
    (hm' : m' e = 1) : ‖K₀ e‖ ≤ (2 * r * B + w e) * δ := by
  have hslice (θ : Θ) (hθ : Integrable (fun h ↦ W θ h * K h * m' h) μ) :
      ‖∫ h, W θ h * K h * m' h ∂μ‖ ≤ (2 * δ * (r * ‖F x‖)) * (B * I) := by
    calc
      _ ≤ 2 * δ * (r * ‖F x‖) * ∫ h, ‖m' h‖ * w h ∂μ :=
        norm_integral_mul_le_of_orth (mul_nonneg hr (norm_nonneg _)) (hW_le θ) hK
          (hK' θ) hq hθ (hint' θ) (horth θ)
      _ ≤ (2 * δ * (r * ‖F x‖)) * (B * I) := by gcongr
  have havg : ‖∫ θ, ∫ h, W θ h * K h * m' h ∂μ ∂ν‖ ≤
      (2 * δ * (r * ‖F x‖)) * (B * I) := by
    simpa [Measure.real] using
      norm_integral_le_of_norm_le_const (hW_int.prod_right_ae.mono hslice)
  have hmean (h : G) : ∫ θ, W θ h * K h * m' h ∂ν =
      (K h * m' h) * starRingEnd ℂ (m h * F x) := by
    calc
      _ = ∫ θ, (K h * m' h) * W θ h ∂ν := by congr with θ; ring
      _ = _ := by rw [integral_const_mul, hW_mean]
  have hrepr' : ∫ h, ∫ θ, W θ h * K h * m' h ∂ν ∂μ =
      (I : ℂ) * (K e * m' e) * starRingEnd ℂ (F x) := by
    simpa only [hmean] using hrepr
  have hmain : I * ‖K e‖ * ‖F x‖ ≤ (2 * δ * (r * ‖F x‖)) * (B * I) := by
    calc
      _ = ‖(I : ℂ) * (K e * m' e) * starRingEnd ℂ (F x)‖ := by
        simp [hm', Real.norm_eq_abs, abs_of_pos hI]
      _ = ‖∫ θ, ∫ h, W θ h * K h * m' h ∂μ ∂ν‖ := by
        rw [integral_integral_swap hW_int, hrepr']
      _ ≤ _ := havg
  have hKe : ‖K e‖ ≤ 2 * r * B * δ := by
    apply le_of_mul_le_mul_right ?_ (mul_pos hI (norm_pos_iff.mpr hFx))
    calc
      _ = I * ‖K e‖ * ‖F x‖ := by ring
      _ ≤ (2 * δ * (r * ‖F x‖)) * (B * I) := hmain
      _ = (2 * r * B * δ) * (I * ‖F x‖) := by ring
  calc
    ‖K₀ e‖ ≤ ‖K e‖ + ‖K e - K₀ e‖ := norm_le_insert _ _
    _ ≤ 2 * r * B * δ + δ * w e := add_le_add hKe (hK e)
    _ = (2 * r * B + w e) * δ := by ring

/-- The normalized isolation family gives the sharp `(2 * B + w e) * δ` isolation estimate. -/
theorem norm_apply_le_of_normalized_isolation_family
    {X G Θ : Type*} [MeasurableSpace G] [MeasurableSpace Θ]
    {μ : Measure G} {ν : Measure Θ} [SFinite μ] [IsProbabilityMeasure ν]
    {F : X → ℂ} {x : X} {e : G} {m m' : G → ℂ} {w : G → ℝ}
    {K K₀ : G → ℂ} {K' : Θ → G → ℂ} {W : Θ → G → ℂ} {B δ : ℝ}
    (hFx : F x ≠ 0) (hδ : 0 ≤ δ) (hI : 0 < ∫ h, ‖m h‖ ^ 2 ∂μ)
    (hq : Integrable (fun h ↦ ‖m' h‖ * w h) μ)
    (hq_le : (∫ h, ‖m' h‖ * w h ∂μ) ≤ B * ∫ h, ‖m h‖ ^ 2 ∂μ)
    (hK : ∀ h, ‖K h - K₀ h‖ ≤ δ * w h)
    (hK' : ∀ θ h, ‖K' θ h - K₀ h‖ ≤ δ * w h)
    (hW_le : ∀ θ h, ‖W θ h‖ ≤ ‖F x‖)
    (hW_mean : ∀ h, ∫ θ, W θ h ∂ν = starRingEnd ℂ (m h * F x))
    (hW_int : Integrable (Function.uncurry fun θ h ↦ W θ h * K h * m' h) (ν.prod μ))
    (hint' : ∀ θ, Integrable (fun h ↦ W θ h * K' θ h * m' h) μ)
    (horth : ∀ θ, ∫ h, W θ h * K' θ h * m' h ∂μ = 0)
    (hrepr : (∫ h, (K h * m' h) * starRingEnd ℂ (m h * F x) ∂μ) =
      ((∫ h, ‖m h‖ ^ 2 ∂μ : ℝ) : ℂ) * (K e * m' e) * starRingEnd ℂ (F x))
    (hm' : m' e = 1) : ‖K₀ e‖ ≤ (2 * B + w e) * δ := by
  simpa using norm_apply_le_of_isolation_family (I := ∫ h, ‖m h‖ ^ 2 ∂μ) (r := 1)
    hI hδ zero_le_one hFx hq hq_le
    hK hK' (by simpa using hW_le) hW_mean hW_int hint' horth hrepr hm'

/-- A factor-two bound on the kernel family with `w e ≤ 1` gives the `(4 * B + 1) * δ` corollary. -/
theorem norm_apply_le_of_factor_two_bound_of_weight_le_one
    {X G Θ : Type*} [MeasurableSpace G] [MeasurableSpace Θ]
    {μ : Measure G} {ν : Measure Θ} [SFinite μ] [IsProbabilityMeasure ν]
    {F : X → ℂ} {x : X} {e : G} {m m' : G → ℂ} {w : G → ℝ}
    {K K₀ : G → ℂ} {K' : Θ → G → ℂ} {W : Θ → G → ℂ} {B δ : ℝ}
    (hFx : F x ≠ 0) (hδ : 0 ≤ δ) (hI : 0 < ∫ h, ‖m h‖ ^ 2 ∂μ) (hwe : w e ≤ 1)
    (hq : Integrable (fun h ↦ ‖m' h‖ * w h) μ)
    (hq_le : (∫ h, ‖m' h‖ * w h ∂μ) ≤ B * ∫ h, ‖m h‖ ^ 2 ∂μ)
    (hK : ∀ h, ‖K h - K₀ h‖ ≤ δ * w h)
    (hK' : ∀ θ h, ‖K' θ h - K₀ h‖ ≤ δ * w h)
    (hW_le : ∀ θ h, ‖W θ h‖ ≤ 2 * ‖F x‖)
    (hW_mean : ∀ h, ∫ θ, W θ h ∂ν = starRingEnd ℂ (m h * F x))
    (hW_int : Integrable (Function.uncurry fun θ h ↦ W θ h * K h * m' h) (ν.prod μ))
    (hint' : ∀ θ, Integrable (fun h ↦ W θ h * K' θ h * m' h) μ)
    (horth : ∀ θ, ∫ h, W θ h * K' θ h * m' h ∂μ = 0)
    (hrepr : (∫ h, (K h * m' h) * starRingEnd ℂ (m h * F x) ∂μ) =
      ((∫ h, ‖m h‖ ^ 2 ∂μ : ℝ) : ℂ) * (K e * m' e) * starRingEnd ℂ (F x))
    (hm' : m' e = 1) : ‖K₀ e‖ ≤ (4 * B + 1) * δ := by
  have hbound := norm_apply_le_of_isolation_family
    (I := ∫ h, ‖m h‖ ^ 2 ∂μ) (r := 2) hI hδ (by positivity) hFx hq hq_le
    hK hK' hW_le hW_mean hW_int hint' horth hrepr hm'
  calc
    _ ≤ (2 * 2 * B + w e) * δ := hbound
    _ ≤ (4 * B + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ

/-- The peak bound for normalized conjugates on a group orbit gives the `(4 * B + 1) * δ`
isolation estimate. -/
theorem norm_apply_le_of_isPeak_of_act
    {X G Θ : Type*} [MeasurableSpace G] [MeasurableSpace Θ]
    {μ : Measure G} {ν : Measure Θ} [SFinite μ] [IsProbabilityMeasure ν]
    {F : X → ℂ} {x : X} {e : G} {m m' : G → ℂ} {w : G → ℝ}
    {K K₀ : G → ℂ} {K' : Θ → G → ℂ} {W : Θ → G → ℂ} {B δ : ℝ}
    (act : X → G → X) (rot : Θ → X) (a : Θ → ℂ)
    (hx : IsPeak F x) (hδ : 0 ≤ δ) (hI : 0 < ∫ h, ‖m h‖ ^ 2 ∂μ) (hwe : w e ≤ 1)
    (hq : Integrable (fun h ↦ ‖m' h‖ * w h) μ)
    (hq_le : (∫ h, ‖m' h‖ * w h ∂μ) ≤ B * ∫ h, ‖m h‖ ^ 2 ∂μ)
    (hK : ∀ h, ‖K h - K₀ h‖ ≤ δ * w h)
    (hK' : ∀ θ h, ‖K' θ h - K₀ h‖ ≤ δ * w h)
    (ha : ∀ θ, ‖a θ‖ = 1)
    (hW : ∀ θ h, W θ h = starRingEnd ℂ (F (act (rot θ) h) * a θ))
    (hW_mean : ∀ h, ∫ θ, W θ h ∂ν = starRingEnd ℂ (m h * F x))
    (hW_int : Integrable (Function.uncurry fun θ h ↦ W θ h * K h * m' h) (ν.prod μ))
    (hint' : ∀ θ, Integrable (fun h ↦ W θ h * K' θ h * m' h) μ)
    (horth : ∀ θ, ∫ h, W θ h * K' θ h * m' h ∂μ = 0)
    (hrepr : (∫ h, (K h * m' h) * starRingEnd ℂ (m h * F x) ∂μ) =
      ((∫ h, ‖m h‖ ^ 2 ∂μ : ℝ) : ℂ) * (K e * m' e) * starRingEnd ℂ (F x))
    (hm' : m' e = 1) : ‖K₀ e‖ ≤ (4 * B + 1) * δ := by
  have hW_le (θ : Θ) (h : G) : ‖W θ h‖ ≤ 2 * ‖F x‖ := by
    rw [hW θ h]
    simpa [ha θ] using hx.norm_le (act (rot θ) h)
  exact norm_apply_le_of_factor_two_bound_of_weight_le_one hx.ne_zero hδ hI hwe hq hq_le
    hK hK' hW_le hW_mean hW_int hint' horth hrepr hm'

end TauCeti.ThetaLift
