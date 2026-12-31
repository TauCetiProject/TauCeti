/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Convolution
public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.Analysis.Convolution.HalfLineIntegral

/-!
# The convolution theorem for the improper Laplace transform

The Laplace convolution of `f` and `g` is `(f ∗ g)(t) = ∫₀ᵗ L (f u) (g (t - u)) du` for `t > 0`,
with respect to a continuous bilinear map `L`. If the Laplace integrals of both factors converge
absolutely at `s`, the transform of `f ∗ g` at `s` is the product of the transforms
(`TauCeti.HasLaplace.posConvolution`). This file proves the extended theorem, in which only the
Laplace integral of `f` converges absolutely at `s`, and that of `g` converges as an improper
integral. The Laplace integral of `f ∗ g` then converges at `s` as an improper integral, to the
product.

Convergence of both improper integrals at `s` is not enough. The Laplace integral of the Bessel
function `J₀` converges conditionally at `s = 0`, while that of `J₀ ∗ J₀ = sin` diverges there.

The factor `e^{-st}` distributes over the convolution, so the theorem is the case `s = 0`, which is
`MeasureTheory.tendsto_intervalIntegral_posConvolution_atTop`, for the damped functions.

## Main results

* `TauCeti.HasImproperLaplace.posConvolution`: the extended convolution theorem.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 10.4, p. 50, and p. 56 for the counterexample.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E'] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F]

/-- **The extended convolution theorem** (Doetsch, Theorem 10.4). If the Laplace integral of `f`
converges absolutely at `s` to `a` and the improper Laplace integral of `g` converges at `s` to `b`,
then the improper Laplace integral of the convolution `(f ∗ g)(t) = ∫₀ᵗ L (f u) (g (t - u)) du`
converges at `s` to `L a b`. For scalar `f`, `L` can be scalar multiplication. -/
theorem HasImproperLaplace.posConvolution {f : ℝ → E} {g : ℝ → E'} {s : ℂ} {a : E} {b : E'}
    (hf : HasLaplace f s a) (hg : HasImproperLaplace g s b) (L : E →L[ℂ] E' →L[ℂ] F) :
    HasImproperLaplace (MeasureTheory.posConvolution f g (L.bilinearRestrictScalars ℝ ℝ)) s
      (L a b) := by
  have hgs : LocallyIntegrableOn (fun u : ℝ ↦ Complex.exp (-s * u) • g u) (Ici 0) :=
    hg.locallyIntegrableOn.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)
  refine hasImproperLaplace_iff.mpr
    ⟨(hf.hasImproperLaplace.locallyIntegrableOn.posConvolution hg.locallyIntegrableOn
      _).locallyIntegrableOn _, ?_⟩
  have h := tendsto_intervalIntegral_posConvolution_atTop hf.integrableOn hgs hg.tendsto
    (L.bilinearRestrictScalars ℝ ℝ)
  rw [hf.integral_eq, ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars'] at h
  simpa only [cexp_neg_mul_smul_posConvolution] using h

end TauCeti
