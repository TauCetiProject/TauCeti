/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Matrix
import TauCeti.Analysis.Matrix.Hermitian.Congruence
import TauCeti.Analysis.Matrix.PosDef.Measurable
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Topology.Instances.Matrix

/-!
# The ratio of two positive definite matrices

For two positive definite matrices `A` and `B` over `ℝ` or `ℂ`, the ratio
`U = (A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` satisfies `0 < U < 1`, and `(A, B)` is determined by
`U` and the sum `S = A + B`.

## Main definition

* `TauCeti.SelfAdjointMatrix.betaRatio`: the ratio `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`.

## Main results

* `Matrix.PosDef.posDef_betaRatio`, `Matrix.PosDef.one_sub_coe_betaRatio`: for positive definite `A`
  and `B` the ratio `U` is positive definite, and `1 - U` is the ratio of `B` and `A`.
* `Matrix.PosDef.betaRatio_selfAdjointConjugate_sqrt`: the ratio of `S ^ (1/2) * U * S ^ (1/2)` to
  the sum `S` is `U`.
* `Matrix.PosDef.selfAdjointConjugate_sqrt_betaRatio`: if `S = A + B` is positive definite, then
  `S ^ (1/2) * U * S ^ (1/2) = A`.
* `TauCeti.SelfAdjointMatrix.measurable_betaRatio`: the ratio is jointly measurable.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The **ratio** `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` of two self-adjoint matrices, as a
self-adjoint matrix. The inverse square root is Lean's totalized one, which is `0` when `A + B` is
not positive definite. -/
def betaRatio (A B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) :=
  Matrix.relativeHermitianMatrix (A + B : Matrix ι ι 𝕜) A

/-- The defining formula of `betaRatio`: it is `A` relative to the metric `A + B`. -/
theorem betaRatio_def (A B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    betaRatio A B = Matrix.relativeHermitianMatrix (A + B : Matrix ι ι 𝕜) A :=
  (rfl)

/-- The underlying matrix of `betaRatio A B` is `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`. -/
@[simp]
theorem coe_betaRatio (A B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    (betaRatio A B : Matrix ι ι 𝕜) =
      (CFC.sqrt (A + B : Matrix ι ι 𝕜))⁻¹ * A * (CFC.sqrt (A + B : Matrix ι ι 𝕜))⁻¹ := by
  rw [betaRatio_def, Matrix.coe_relativeHermitianMatrix, (Matrix.isHermitian_inv_sqrt _).eq]

/-- `betaRatio A B` is the congruence of `A` by `(A + B) ^ (-1/2)`. -/
theorem betaRatio_eq_selfAdjointConjugate (A B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    betaRatio A B = Matrix.selfAdjointConjugate ℝ (CFC.sqrt (A + B : Matrix ι ι 𝕜))⁻¹ A :=
  Subtype.ext <| by
    rw [coe_betaRatio, Matrix.coe_selfAdjointConjugate_apply, (Matrix.isHermitian_inv_sqrt _).eq]

/-- If `A` and `A + B` are positive definite, then the ratio of `A` and `B` is positive definite. -/
theorem _root_.Matrix.PosDef.posDef_betaRatio {A B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)}
    (hA : (A : Matrix ι ι 𝕜).PosDef) (hAB : (A + B : Matrix ι ι 𝕜).PosDef) :
    (betaRatio A B : Matrix ι ι 𝕜).PosDef := by
  rw [coe_betaRatio]
  exact hAB.posDef_inv_sqrt_mul_mul_inv_sqrt hA

/-- Exchanging the two matrices replaces the ratio `U` by `1 - U`. With
`Matrix.PosDef.posDef_betaRatio` this gives `U < 1` for positive definite `A` and `B`. -/
theorem _root_.Matrix.PosDef.one_sub_coe_betaRatio {A B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)}
    (hAB : (A + B : Matrix ι ι 𝕜).PosDef) :
    (1 - betaRatio A B : Matrix ι ι 𝕜) = betaRatio B A := by
  rw [coe_betaRatio, coe_betaRatio, add_comm (B : Matrix ι ι 𝕜), sub_eq_iff_eq_add',
    ← Matrix.add_mul, ← Matrix.mul_add]
  exact ((hAB.inv_sqrt_mul_mul_inv_sqrt_eq_one_iff _).2 rfl).symm

/-- If the sum `S` is positive definite, the ratio of `S ^ (1/2) * U * S ^ (1/2)` to `S` is `U`. -/
theorem _root_.Matrix.PosDef.betaRatio_selfAdjointConjugate_sqrt
    {S : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)} (hS : (S : Matrix ι ι 𝕜).PosDef)
    (U : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    betaRatio (Matrix.selfAdjointConjugate ℝ (CFC.sqrt (S : Matrix ι ι 𝕜)) U)
      (S - Matrix.selfAdjointConjugate ℝ (CFC.sqrt (S : Matrix ι ι 𝕜)) U) = U := by
  rw [betaRatio_eq_selfAdjointConjugate, ← Submodule.coe_add, add_sub_cancel,
    Matrix.selfAdjointConjugate_inv_selfAdjointConjugate hS.isUnit_det_sqrt]

/-- If the sum `S = A + B` is positive definite, then the ratio `U` of `A` and `B` determines `A` as
`S ^ (1/2) * U * S ^ (1/2)`. -/
theorem _root_.Matrix.PosDef.selfAdjointConjugate_sqrt_betaRatio
    {A B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)} (hAB : (A + B : Matrix ι ι 𝕜).PosDef) :
    Matrix.selfAdjointConjugate ℝ (CFC.sqrt (A + B : Matrix ι ι 𝕜)) (betaRatio A B) = A := by
  have h := Matrix.selfAdjointConjugate_inv_selfAdjointConjugate
    (Matrix.isUnit_nonsing_inv_det _ hAB.isUnit_det_sqrt) A
  rwa [Matrix.nonsing_inv_nonsing_inv _ hAB.isUnit_det_sqrt,
    ← betaRatio_eq_selfAdjointConjugate] at h

/-- The ratio is jointly measurable. -/
@[fun_prop]
theorem measurable_betaRatio [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable fun p : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ×
      selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ↦ betaRatio p.1 p.2 := by
  simp only [betaRatio_eq_selfAdjointConjugate, ← Submodule.coe_add]
  exact Matrix.continuous_selfAdjointConjugate_apply.measurable.comp
    ((Matrix.measurable_inv_sqrt.comp
      (measurable_subtypeVal.comp (measurable_fst.add measurable_snd))).prodMk measurable_fst)

end TauCeti.SelfAdjointMatrix
