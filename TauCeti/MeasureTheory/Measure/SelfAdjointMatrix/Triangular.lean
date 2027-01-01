/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosDef.Cone
public import TauCeti.Analysis.Matrix.LowerGram
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Triangular coordinates on the cone of positive definite matrices

Let `𝕜` be `ℝ` or `ℂ`, of real dimension `d`. Every positive definite `m × m` matrix over `𝕜` is
`T * Tᴴ` for exactly one lower triangular `T` with positive diagonal. With `T` coded by the
self-adjoint matrix `A` that has the same entries on and below the diagonal, so that
`T = lowerPart A`, this file proves the change of variables `X = T * Tᴴ`,

`dX = 2 ^ m * ∏ i, (t i i) ^ (1 + d * (m - 1 - i)) dA`, with `i` counted from `0`,

for every additive Haar measure on the self-adjoint matrices, the same one on both sides; the
trace-form `volume` is one of them.

The derivative of `lowerGram` and its determinant `lowerJacobian` are computed in
`TauCeti.Analysis.Matrix.LowerGram`.

## Main results

* `TauCeti.SelfAdjointMatrix.lintegral_posCone_eq_lowerChart`: the change of variables.

## References

The coordinate order and block-triangular determinant argument follow the real case in
Cholesky coordinates, formalized in `TauCeti.det_fderiv_choleskyReconstructionCoordinates`
and `TauCeti.setLIntegral_posDef_symmetricLebesgue`.

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem 2.1.9, p. 60.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, Theorems 1.6.7 and 1.6a.7, p. 47.
* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford University Press, 1994,
  Theorem VI.3.9, p. 114.
-/

public section

noncomputable section

open Matrix MeasureTheory Module
open scoped ComplexOrder ENNReal TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- **The triangular change of variables.** On the cone of positive definite `m × m` matrices,
under `X = T * Tᴴ` with `T` lower triangular of positive diagonal,
`dX = 2 ^ m * ∏ i, (t i i) ^ (1 + d * (m - 1 - i)) dT`, with `d` the real dimension of `𝕜` and `i`
counted from `0`. Here `dX` is an additive Haar measure `μ` on the self-adjoint matrices, and `dT`
is the same measure read on the self-adjoint `A` with `T = lowerPart A`. The integrand need not
be measurable. -/
theorem lintegral_posCone_eq_lowerChart [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure]
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X in posCone 𝕜 (Fin m), f X ∂μ =
      ∫⁻ A in lowerChart 𝕜 m, ENNReal.ofReal (lowerJacobian A) * f (lowerGram A) ∂μ := by
  have hmeas := (isOpen_lowerChart 𝕜 m).measurableSet
  rw [posCone_def, ← (bijOn_lowerGram 𝕜 m).image_eq,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hmeas
    (fun A _ ↦ (hasFDerivAt_lowerGram A).hasFDerivWithinAt) (bijOn_lowerGram 𝕜 m).injOn]
  refine setLIntegral_congr_fun hmeas fun A hA ↦ ?_
  simp only [det_lowerGramPolar, abs_of_pos (lowerJacobian_pos hA)]

end TauCeti.SelfAdjointMatrix
