/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.FDeriv.Norm.Monotone

/-!
# The increment along a ray of a function that is monotone in the norm

The bounds of a function along a ray by the integral of the norm of its derivative
(`TauCeti.enorm_apply_smul_le_lintegral_Ici`, `TauCeti.enorm_apply_smul_le_lintegral_Ioc`, in the
module `TauCeti.Analysis.Calculus.SegmentIncrement`) are equalities for a real function that is
monotone in the norm, continuous along the closed segment or half-line of integration and
differentiable at its interior points. Differentiability at the origin is not needed, so the results
apply to functions such as `exp (-‖x‖)` on the line. The result for nonincreasing functions does not
restrict the value at the origin, so away from it that result applies to singular functions such as
`exp (-‖x‖) / ‖x‖`.

## Main results

* `TauCeti.enorm_apply_smul_eq_lintegral_Ici_of_antitone_norm`: for functions nonincreasing in the
  norm away from the origin that tend to zero along the ray.
* `TauCeti.enorm_apply_smul_eq_lintegral_Ioc_of_monotone_norm`: for functions nondecreasing in the
  norm that vanish at the origin.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : E}

/-- Let `u` be a real function that is nonincreasing in the norm away from the origin and tends to
zero along a unit vector `ω`, and let `r ≥ 0`. If `u` is differentiable at `t ω` for `t > r` and
`t ↦ u (t ω)` is continuous from the right at `r`, then `‖u (r ω)‖` is the integral over `t ≥ r` of
the norm of the derivative of `u` at `t ω`. This is the equality case of
`TauCeti.enorm_apply_smul_le_lintegral_Ici`. -/
theorem enorm_apply_smul_eq_lintegral_Ici_of_antitone_norm {u : E → ℝ}
    (hanti : ∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → u y ≤ u x) (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (hc : ContinuousWithinAt (fun t : ℝ ↦ u (t • ω)) (Ici r) r)
    (hd : ∀ t ∈ Ioi r, DifferentiableAt ℝ u (t • ω))
    (hlim : Tendsto (fun t : ℝ ↦ u (t • ω)) atTop (𝓝 0)) :
    ‖u (r • ω)‖ₑ = ∫⁻ t in Ici r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  have hnorm {t : ℝ} (ht : t ∈ Ioi r) : ‖fderiv ℝ u (t • ω)‖ = -fderiv ℝ u (t • ω) ω := by
    rw [norm_fderiv_eq_neg_fderiv_of_antitone_norm hanti,
      NormedSpace.normalize_smul_of_pos (hr.trans_lt ht),
      NormedSpace.normalize_eq_self_of_norm_eq_one hω]
  have hneg (t : ℝ) (ht : t ∈ Ioi r) : fderiv ℝ u (t • ω) ω ≤ 0 :=
    neg_nonneg.1 ((norm_nonneg _).trans_eq (hnorm ht))
  have hderiv (t : ℝ) (ht : t ∈ Ioi r) :
      HasDerivAt (fun s : ℝ ↦ u (s • ω)) (fderiv ℝ u (t • ω) ω) t := by
    simpa [Function.comp_def] using
      (hd t ht).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const ω)
  have hint := integrableOn_Ioi_deriv_of_nonpos hc hderiv hneg hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonpos hc hderiv hneg hlim
  have hu0 : 0 ≤ u (r • ω) := by
    linarith [setIntegral_nonpos (μ := volume) measurableSet_Ioi hneg]
  calc ‖u (r • ω)‖ₑ = ENNReal.ofReal (∫ t in Ioi r, -fderiv ℝ u (t • ω) ω) := by
        rw [integral_neg, hval, zero_sub, neg_neg, Real.eNorm_of_nonneg hu0]
    _ = ∫⁻ t in Ioi r, ENNReal.ofReal (-fderiv ℝ u (t • ω) ω) :=
        ofReal_integral_eq_lintegral_ofReal hint.neg
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ neg_nonneg.2 (hneg t ht))
    _ = ∫⁻ t in Ioi r, ‖fderiv ℝ u (t • ω)‖ₑ :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [← ofReal_norm, hnorm ht]
    _ = _ := by rw [restrict_Ioi_eq_restrict_Ici]

/-- Let `u` be a real function that is nondecreasing in the norm and vanishes at the origin, `ω` a
unit vector and `r ≥ 0`. If `t ↦ u (t ω)` is continuous on `[0, r]` and `u` is differentiable at
`t ω` for `0 < t < r`, then `‖u (r ω)‖` is the integral over `(0, r]` of the norm of the derivative
of `u` at `t ω`. This is the equality case of `TauCeti.enorm_apply_smul_le_lintegral_Ioc`. -/
theorem enorm_apply_smul_eq_lintegral_Ioc_of_monotone_norm {u : E → ℝ}
    (hmono : ∀ x y, ‖x‖ ≤ ‖y‖ → u x ≤ u y) (h0 : u 0 = 0) (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (hc : ContinuousOn (fun t : ℝ ↦ u (t • ω)) (Icc 0 r))
    (hd : ∀ t ∈ Ioo 0 r, DifferentiableAt ℝ u (t • ω)) :
    ‖u (r • ω)‖ₑ = ∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  have hnorm {t : ℝ} (ht : 0 < t) : ‖fderiv ℝ u (t • ω)‖ = fderiv ℝ u (t • ω) ω := by
    rw [norm_fderiv_eq_fderiv_of_monotone_norm fun x y _ ↦ hmono x y,
      NormedSpace.normalize_smul_of_pos ht, NormedSpace.normalize_eq_self_of_norm_eq_one hω]
  have hpos {t : ℝ} (ht : 0 < t) : 0 ≤ fderiv ℝ u (t • ω) ω := (norm_nonneg _).trans_eq (hnorm ht)
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 r) :
      HasDerivAt (fun s : ℝ ↦ u (s • ω)) (fderiv ℝ u (t • ω) ω) t := by
    simpa [Function.comp_def] using
      (hd t ht).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const ω)
  have hint : IntegrableOn (fun t : ℝ ↦ fderiv ℝ u (t • ω) ω) (Ioc 0 r) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc hderiv fun t ht ↦ hpos ht.1
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).2 hint)
  calc ‖u (r • ω)‖ₑ = ENNReal.ofReal (∫ t in Ioc 0 r, fderiv ℝ u (t • ω) ω) := by
        rw [← intervalIntegral.integral_of_le hr, hval, zero_smul, h0, sub_zero,
          Real.eNorm_of_nonneg (h0.symm.trans_le (hmono _ _ (by simp)))]
    _ = ∫⁻ t in Ioc 0 r, ENNReal.ofReal (fderiv ℝ u (t • ω) ω) :=
        ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hpos ht.1)
    _ = _ := setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [← ofReal_norm, hnorm ht.1]

end TauCeti
