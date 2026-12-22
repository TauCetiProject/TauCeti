/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Fourier

/-!
# Fourier representation of upper half-plane Hardy slices

For a Hardy function with a measurable quadratic boundary trace, each positive-height slice is
the convolution of the trace with the Poisson kernel at that height. So its Fourier transform is
the Fourier transform of the trace multiplied by the Fourier transform of the kernel, the
exponential `exp (-2π y |ξ|)`.

## References

* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022), Lemma 1.
* J. B. Garnett, *Bounded Analytic Functions*, revised first edition, Springer (2007), Chapter II.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

/-- The Fourier transform of each positive Hardy slice is the boundary transform times
the Poisson exponential multiplier. Both Fourier transforms here are the `L²` transform. -/
theorem MemUpperHalfPlaneHardy.coeFn_fourier_slice_of_ae_tendsto
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : MemUpperHalfPlaneHardy 2 F) (hf : MemLp f 2 volume)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {y : ℝ} (hy : 0 < y) :
    ⇑(𝓕 ((hF.memLp_slice two_ne_zero hy).toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) •
        (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  have hk := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel ((y : ℂ) * I)
  rw [hF.toLp_slice_eq_convolutionLp ENNReal.one_lt_two ENNReal.ofNat_ne_top hf hlim hy]
  exact (coeFn_fourier_convolutionLp hk (hf.toLp f)).trans
    (.of_forall fun ξ ↦ by simp only [fourier_upperHalfPlanePoissonKernel_mul_I hy])

end TauCeti
