/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Conjugate
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.ElementaryPairs

/-!
# The Hilbert transform of the Poisson kernel

The Hilbert transform `H f (x) = π⁻¹ p.v. ∫ f(y) / (x - y) dy` of the Poisson kernel
`P_y = ProbabilityTheory.cauchyPDFReal 0 y` of the upper half-plane is the conjugate Poisson kernel
`Q_y = TauCeti.conjugatePoissonKernel y`, at every point and at every height `y > 0`
(`TauCeti.hasHilbertTransformAt_cauchyPDFReal`). Up to the factor `π⁻¹` this is the elementary pair
`H (b / (t² + b²)) = x / (x² + b²)` (`TauCeti.hasHilbertTransformAt_div_sq_add_sq`).

## Main results

* `TauCeti.hasHilbertTransformAt_cauchyPDFReal`: `H P_y = Q_y`.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Exercise 5.1.8, p. 331.
-/

public section

open ProbabilityTheory
open scoped NNReal Real

namespace TauCeti

/-- **The Hilbert transform of the Poisson kernel** of the upper half-plane is the conjugate
Poisson kernel: for `y > 0`, `H P_y = Q_y` at every point, where `P_y = cauchyPDFReal 0 y`. -/
theorem hasHilbertTransformAt_cauchyPDFReal {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    HasHilbertTransformAt (fun t ↦ cauchyPDFReal 0 y t) (conjugatePoissonKernel y x) x := by
  convert (hasHilbertTransformAt_div_sq_add_sq (NNReal.coe_pos.2 hy) x).const_smul π⁻¹ using 1
  · funext t
    simp [cauchyPDFReal_def, div_eq_mul_inv, mul_assoc]
  · simp [conjugatePoissonKernel_def]

end TauCeti
