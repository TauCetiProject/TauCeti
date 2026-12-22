/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Normalized
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# The normalized outer function of finite-time Dirac scattering

On the open upper half-plane, the finite-time scattering function is recovered as the outer
function whose data is its logarithmic modulus on the real axis, normalized to tend to one at
infinity.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-- For `0 ≤ t` and a complex potential square-integrable on `[0, t]`, the scattering function
agrees on the open upper half-plane with the normalized outer function of its logarithmic
modulus on the real axis. -/
theorem eqOn_diracScatteringA_upperHalfPlaneOuterNormalized {q : ℝ → ℂ} {t : ℝ}
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    EqOn (diracScatteringA q t)
      (upperHalfPlaneOuterNormalized (fun x : ℝ ↦ Real.log ‖diracScatteringA q t x‖))
      upperHalfPlaneSet := by
  have hqI : IntegrableOn q (Icc 0 t) := hq.integrable (by norm_num)
  have h := tendsto_diracScatteringA_diracScatteringB_cocompact hqI ht
  have hF := h.fst_nhds
  have hpath : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) atTop
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_ofReal_mul_I_cobounded_inf_principal_upperHalfPlaneSet.mono_right
      (inf_le_inf_left _ (principal_mono.2 (ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)))
  apply eqOn_upperHalfPlaneOuterNormalized_of_log (integrable_log_norm_diracScatteringA hq ht)
    (differentiable_diracScatteringA (uIcc_of_le ht ▸ hqI)).differentiableOn
    (fun z hz ↦ by
      have hzIm : 0 < z.im := by simpa only [upperHalfPlaneSet, mem_ofPred_eq] using hz
      exact diracScatteringA_ne_zero_of_im_nonneg hqI ht hzIm.le)
    (fun _ hz ↦ log_norm_diracScatteringA_eq_integral_upperHalfPlanePoissonKernel_mul hqI ht hz)
    (l := (atTop : Filter ℝ)) (z := fun y : ℝ ↦ (y : ℂ) * I)
  · simp only [mul_I_im, ofReal_re]
    exact tendsto_id
  · exact hF.comp hpath

end TauCeti
