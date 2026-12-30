/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.LowerGram
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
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
* `TauCeti.SelfAdjointMatrix.measurePreserving_lowerGram` gives the corresponding substitution
  for the invariant measure with density `TauCeti.SelfAdjointMatrix.chartWeight` on the chart.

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
    ∫⁻ X in {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}, f X ∂μ =
      ∫⁻ A in lowerChart 𝕜 m, ENNReal.ofReal (lowerJacobian A) * f (lowerGram A) ∂μ := by
  have hmeas := (isOpen_lowerChart 𝕜 m).measurableSet
  rw [← (bijOn_lowerGram 𝕜 m).image_eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hmeas
    (fun A _ ↦ (hasFDerivAt_lowerGram A).hasFDerivWithinAt) (bijOn_lowerGram 𝕜 m).injOn]
  refine setLIntegral_congr_fun hmeas fun A hA ↦ ?_
  simp only [det_lowerGramPolar, abs_of_pos (lowerJacobian_pos hA)]

/-- Density in triangular coordinates for the invariant measure on the cone.
It combines the triangular Jacobian with the determinant weight of `invMeasure`. -/
def chartWeight (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ≥0∞ :=
  ENNReal.ofReal (lowerJacobian A) *
    ENNReal.ofReal (RCLike.re (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).det ^ (-dimDivRank 𝕜 m))

/-- The two factors of the invariant density in triangular coordinates. -/
theorem chartWeight_def (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    chartWeight A = ENNReal.ofReal (lowerJacobian A) *
      ENNReal.ofReal (RCLike.re (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).det ^
        (-dimDivRank 𝕜 m)) := (rfl)

/-- The triangular density is finite everywhere. -/
@[simp] theorem chartWeight_lt_top (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    chartWeight A < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- On a triangular Gram matrix with nonzero diagonal in the triangular factor, the
determinant weight of the invariant measure shifts each exponent by `-dimDivRank 𝕜 m`. -/
theorem weighted_vectorPower_lowerGram
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hd : ∀ i, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ≠ 0) (s : Fin m → ℂ) :
    (ENNReal.ofReal (RCLike.re (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).det ^
      (-dimDivRank 𝕜 m))).toReal • vectorPower s (lowerGram A) =
      ∏ i, Complex.exp (2 * (s i + ↑(-dimDivRank 𝕜 m)) *
        Real.log (RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i))) := by
  have hpos : 0 < RCLike.re (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).det := by
    rw [← leadingMinor_last]
    exact leadingMinor_pos (posDef_lowerGram hd) _
  have hw : (↑(RCLike.re (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).det ^
      (-dimDivRank 𝕜 m) : ℝ) : ℂ) =
      vectorPower (fun _ ↦ ↑(-dimDivRank 𝕜 m)) (lowerGram A) := by
    rw [vectorPower_const, Real.rpow_def_of_pos hpos, Complex.ofReal_exp, Complex.ofReal_mul,
      mul_comm]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hpos.le _), Complex.real_smul, hw,
    mul_comm, ← vectorPower_add, vectorPower_lowerGram hd]
  simp only [Pi.add_apply]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- For fixed complex exponents, the generalized power is Borel measurable on the
whole self-adjoint space. -/
@[fun_prop] theorem measurable_vectorPower (s : Fin m → ℂ) :
    Measurable (vectorPower (𝕜 := 𝕜) s) := by
  change Measurable fun X ↦ vectorPower s X
  simp only [vectorPower_def, leadingMinor_def, Matrix.leadingBlock_eq_submatrix]
  fun_prop

/-- The invariant density in triangular coordinates is measurable. -/
@[fun_prop] theorem measurable_chartWeight :
    Measurable (chartWeight (𝕜 := 𝕜) (m := m)) := by
  unfold chartWeight
  fun_prop

/-- On the positive-diagonal chart, `lowerGram` pushes coordinate volume weighted by
`chartWeight` forward to the invariant measure on the positive definite cone. -/
theorem measurePreserving_lowerGram :
    MeasurePreserving lowerGram
      (((coordVolume 𝕜 m).restrict (lowerChart 𝕜 m)).withDensity chartWeight) (invMeasure 𝕜 m) := by
  have hg : Measurable (lowerGram (𝕜 := 𝕜) (m := m)) :=
    continuous_lowerGram.measurable
  refine ⟨hg, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hg, lintegral_withDensity_eq_lintegral_mul _
    (g := fun A ↦ f (lowerGram A)) measurable_chartWeight (hf.comp hg),
    lintegral_invMeasure, lintegral_posCone_eq_lowerChart]
  simp only [Pi.mul_apply, chartWeight, mul_assoc]

end TauCeti.SelfAdjointMatrix
