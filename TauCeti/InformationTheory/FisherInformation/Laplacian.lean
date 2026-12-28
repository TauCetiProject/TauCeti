/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Fisher information and the Laplacian of a density

The integral of the Laplacian of `p log p` vanishes when both are integrable. The chain rule
then identifies the integral of `(1 + log p) Δp` with the negative Fisher information, the
spatial integration step in de Bruijn's identity. The nonnegative Fisher information density
in the chain rule means that only a one-sided estimate on the Laplacian is needed to justify
this argument, via `TauCeti.integrable_laplacian_of_integrable_of_le`.
-/

public section

open MeasureTheory Real
open scoped Gradient Laplacian

namespace TauCeti

/-- For a positive `C²` function with `p log p` and `(log p + 1) Δp` integrable, the location
Fisher information is finite and equals `-∫ (log p + 1) Δp`. No normalization of `p` or decay
assumption on its gradient is required. -/
theorem locationFisherInformation_eq_neg_integral_mul_laplacian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {p : E → ℝ} (hp : ContDiff ℝ 2 p) (hp₀ : ∀ x, 0 < p x)
    (hi : Integrable fun x ↦ p x * log (p x))
    (hΔ : Integrable fun x ↦ (log (p x) + 1) * Δ p x) :
    (locationFisherInformation p : EReal) =
      ((-(∫ x, (log (p x) + 1) * Δ p x) : ℝ) : EReal) := by
  let F : ℝ → ℝ := fun r ↦ r * log r
  have hF (x : E) : ContDiffAt ℝ 2 F (p x) :=
    contDiffAt_id.mul (Real.contDiffAt_log.mpr (hp₀ x).ne')
  have hcomp : ContDiff ℝ 2 (F ∘ p) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ (hF x).comp x hp.contDiffAt
  have hchain (x : E) : Δ (F ∘ p) x =
      ‖∇ p x‖ ^ 2 / p x + (log (p x) + 1) * Δ p x := by
    have h₂ : deriv (deriv F) (p x) = (p x)⁻¹ := Real.deriv2_mul_log _
    rw [(hF x).laplacian_comp hp.contDiffAt, h₂, inv_mul_eq_div]
    unfold F
    rw [Real.deriv_mul_log (hp₀ x).ne']
  have hnn (x : E) := div_nonneg (sq_nonneg ‖∇ p x‖) (hp₀ x).le
  have hL : Integrable (Δ (F ∘ p)) := by
    refine integrable_laplacian_of_integrable_of_le hcomp hi hΔ.neg fun x ↦ ?_
    rw [Pi.neg_apply, neg_neg, hchain]
    exact le_add_of_nonneg_left (hnn x)
  have he (x : E) : ‖∇ p x‖ ^ 2 / p x = Δ (F ∘ p) x - (log (p x) + 1) * Δ p x := by
    rw [hchain, add_sub_cancel_right]
  have hJ : Integrable fun x ↦ ‖∇ p x‖ ^ 2 / p x :=
    (hL.sub hΔ).congr (.of_forall fun x ↦ (he x).symm)
  rw [locationFisherInformation_def, ← ofReal_integral_eq_lintegral_ofReal hJ (.of_forall hnn),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hnn),
    integral_congr_ae (.of_forall he), integral_sub hL hΔ,
    integral_laplacian_eq_zero_of_integrable hcomp hi, zero_sub]

end TauCeti
