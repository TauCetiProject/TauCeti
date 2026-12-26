/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Bounds
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Function

/-!
# The nontangential maximal bound for Hardy functions on the upper half-plane

For `1 < p < ∞`, the nontangential maximal function `M^α_k F(x) = sup_{z ∈ Γ^α_k(x)} |F(z)|` of
`F ∈ H^p(ℂ₊)` is in `L^p(ℝ)`, with norm at most a constant, depending only on `p` and the aperture
`α`, times `‖F‖_p`. The function `F` is the Poisson integral of its boundary function `f`, and
`‖f‖_{L^p} = ‖F‖_p`, so this is the strong-type bound for Poisson integrals
(`TauCeti.lintegral_rpow_nontangentialMaximalFunction_upperHalfPlanePoissonIntegralFun_le`).

## References

* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022), Lemma 6.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

namespace MemUpperHalfPlaneHardy

variable {p : ℝ} {F : ℂ → ℂ}

/-- **The nontangential maximal bound for `H^p(ℂ₊)`**, `1 < p < ∞`, for cones of aperture `α` and
any height `k`: `∫ (M^α_k F)^p ≤ A^{2p} K_p ‖F‖_p^p` with `A² = max 2 (1 + 2 α ^ 2)` and `K_p` the
constant of the strong-type maximal inequality on `ℝ`. -/
theorem lintegral_rpow_nontangentialMaximalFunction_le
    (hF : MemUpperHalfPlaneHardy (ENNReal.ofReal p) F) (hp : 1 < p) (α : ℝ) (k : ℝ≥0∞) :
    ∫⁻ x, nontangentialMaximalFunction α k F x ^ p ≤
      ENNReal.ofReal (max 2 (1 + 2 * α ^ 2)) ^ p * maximalFunctionConst 1 p *
        upperHalfPlaneHardyNorm (ENNReal.ofReal p) F ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨f, hFf, -, hnorm⟩ :=
    hF.exists_eqOn_upperHalfPlanePoissonIntegralFun_and_tendsto_nontangentialFilter
      (by simpa using hp) ENNReal.ofReal_ne_top
  have hf : AEMeasurable fun x ↦ ‖f x‖ₑ := (Lp.aestronglyMeasurable f).eNorm
  rw [hnorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp0.le, one_div,
    ENNReal.rpow_inv_rpow hp0.ne']
  refine le_trans (lintegral_mono fun x ↦ ?_)
    (lintegral_rpow_nontangentialMaximalFunction_upperHalfPlanePoissonIntegralFun_le α k hf hp)
  exact ENNReal.rpow_le_rpow (nontangentialMaximalFunction_mono_fun fun z hz ↦
    (congrArg _ (hFf (mem_nontangentialCone.1 hz).1)).le) hp0.le

/-- **The nontangential maximal bound for `H^p(ℂ₊)`, aperture one**:
`∫ (M_k F)^p ≤ 3^p K_p ‖F‖_p^p` for `1 < p < ∞` and any height `k`. -/
theorem lintegral_rpow_nontangentialMaximalFunction_one_le
    (hF : MemUpperHalfPlaneHardy (ENNReal.ofReal p) F) (hp : 1 < p) (k : ℝ≥0∞) :
    ∫⁻ x, nontangentialMaximalFunction 1 k F x ^ p ≤
      3 ^ p * maximalFunctionConst 1 p * upperHalfPlaneHardyNorm (ENNReal.ofReal p) F ^ p :=
  (hF.lintegral_rpow_nontangentialMaximalFunction_le hp 1 k).trans_eq (by norm_num)

end MemUpperHalfPlaneHardy

end TauCeti
