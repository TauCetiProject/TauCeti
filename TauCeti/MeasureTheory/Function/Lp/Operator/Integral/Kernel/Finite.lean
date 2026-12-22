/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.FiniteDimensional
public import TauCeti.MeasureTheory.Function.Lp.CountEuclidean
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Matrix

/-!
# Hilbert–Schmidt operators on finite sets are matrices

Let `ι` and `κ` be finite types with counting measure, so that `L²(ι)` and `L²(κ)` are the
Euclidean spaces `𝕜^ι` and `𝕜^κ` (`MeasureTheory.L2.countEuclideanEquiv`). Then the
Hilbert–Schmidt class `S₂(L²(κ), L²(ι))` is the space of all `ι × κ` matrices:
`TauCeti.SchattenClass.toMatrix` is the linear equivalence that sends an operator to its matrix.

* The matrix of `A` is its kernel: `k_A (i, j) = A i j`
  (`TauCeti.SchattenClass.kernel_apply_eq_toMatrix`).
* The matrix acts through `Matrix.toEuclideanLin`
  (`TauCeti.SchattenClass.toEuclideanLin_toMatrix_apply`), which for `ι = κ` is
  `Matrix.toEuclideanCLM` (`TauCeti.SchattenClass.toEuclideanCLM_toMatrix_apply`).
* For every exponent `1 ≤ p ≤ ∞`, the Schatten gauge of `A` is the Schatten seminorm
  `TauCeti.UnitarilyInvariantSeminorm.schatten` of its matrix
  (`TauCeti.SchattenClass.schattenGauge_eq_ofReal_schatten_toMatrix`).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.L2 Matrix
open scoped ENNReal InnerProductSpace

namespace TauCeti.SchattenClass

variable {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- The operator `L²(κ) → L²(ι)` with a given matrix. -/
private def ofMatrix (A : Matrix ι κ 𝕜) :
    SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ)) (Lp 𝕜 2 (Measure.count : Measure ι)) :=
  ⟨((countEuclideanEquiv ι 𝕜).symm : EuclideanSpace 𝕜 ι →L[𝕜] _) ∘L
      LinearMap.toContinuousLinearMap (toEuclideanLin A) ∘L
      (countEuclideanEquiv κ 𝕜 : _ →L[𝕜] EuclideanSpace 𝕜 κ),
    mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional 2 _⟩

variable (ι κ 𝕜) in
/-- **Hilbert–Schmidt operators on finite sets are matrices.** For counting measures on finite
types, every matrix is the matrix `(⟪δ_i, A δ_j⟫)_{i, j}` of exactly one Hilbert–Schmidt operator
`A : L²(κ) → L²(ι)`. -/
def toMatrix : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι)) ≃ₗ[𝕜] Matrix ι κ 𝕜 where
  toFun A := .of fun i j ↦
    ⟪countHilbertBasis 𝕜 ι i, A.toContinuousLinearMap (countHilbertBasis 𝕜 κ j)⟫_𝕜
  map_add' A B := by
    ext i j
    simp [-inner_countHilbertBasis_left, inner_add_right]
  map_smul' c A := by
    ext i j
    simp [-inner_countHilbertBasis_left, inner_smul_right]
  invFun := ofMatrix
  left_inv A := ext_inner_countHilbertBasis fun i j ↦ by
    simp [ofMatrix]
  right_inv A := by
    ext i j
    simp [ofMatrix]

theorem toMatrix_apply (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))) (i : ι) (j : κ) :
    toMatrix ι κ 𝕜 A i j =
      ⟪countHilbertBasis 𝕜 ι i, A.toContinuousLinearMap (countHilbertBasis 𝕜 κ j)⟫_𝕜 :=
  (rfl)

/-- **The kernel is the matrix**: `k_A (i, j) = A i j`. -/
theorem kernel_apply_eq_toMatrix (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))) (i : ι) (j : κ) :
    kernel A (i, j) = toMatrix ι κ 𝕜 A i j := by
  rw [kernel_apply_eq_inner, toMatrix_apply]

/-- The operator with matrix `A` is `Matrix.toEuclideanLin A`, read on `L²` through
`MeasureTheory.L2.countEuclideanEquiv`. -/
theorem toContinuousLinearMap_toMatrix_symm (A : Matrix ι κ 𝕜) :
    ((toMatrix ι κ 𝕜).symm A).toContinuousLinearMap =
      ((countEuclideanEquiv ι 𝕜).symm : EuclideanSpace 𝕜 ι →L[𝕜] _) ∘L
        LinearMap.toContinuousLinearMap (toEuclideanLin A) ∘L
        (countEuclideanEquiv κ 𝕜 : _ →L[𝕜] EuclideanSpace 𝕜 κ) :=
  (rfl)

/-- **The matrix acts through `Matrix.toEuclideanLin`.** -/
theorem toEuclideanLin_toMatrix_apply (A : SchattenClass 𝕜 2
      (Lp 𝕜 2 (Measure.count : Measure κ)) (Lp 𝕜 2 (Measure.count : Measure ι)))
    (f : Lp 𝕜 2 (Measure.count : Measure κ)) :
    toEuclideanLin (toMatrix ι κ 𝕜 A) (countEuclideanEquiv κ 𝕜 f) =
      countEuclideanEquiv ι 𝕜 (A.toContinuousLinearMap f) := by
  obtain ⟨B, rfl⟩ := (toMatrix ι κ 𝕜).symm.surjective A
  simp [toContinuousLinearMap_toMatrix_symm]

/-- For `ι = κ`, the matrix acts through `Matrix.toEuclideanCLM`. -/
theorem toEuclideanCLM_toMatrix_apply (A : SchattenClass 𝕜 2
      (Lp 𝕜 2 (Measure.count : Measure κ)) (Lp 𝕜 2 (Measure.count : Measure κ)))
    (f : Lp 𝕜 2 (Measure.count : Measure κ)) :
    toEuclideanCLM (𝕜 := 𝕜) (toMatrix κ κ 𝕜 A) (countEuclideanEquiv κ 𝕜 f) =
      countEuclideanEquiv κ 𝕜 (A.toContinuousLinearMap f) := by
  rw [← toEuclideanLin_toMatrix_apply, ← coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

/-- **The Schatten gauges are the Schatten seminorms of the matrix**, for every exponent
`1 ≤ p ≤ ∞`. -/
theorem schattenGauge_eq_ofReal_schatten_toMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))) :
    schattenGauge p A.toContinuousLinearMap = ENNReal.ofReal
      (UnitarilyInvariantSeminorm.schatten 𝕜 _ _ p (toEuclideanLin (toMatrix ι κ 𝕜 A))) := by
  obtain ⟨B, rfl⟩ := (toMatrix ι κ 𝕜).symm.surjective A
  have h := schattenGauge_linearIsometry_comp_comp_adjoint p
    (countEuclideanEquiv ι 𝕜).symm.toLinearIsometry
    (LinearMap.toContinuousLinearMap (toEuclideanLin B))
    (countEuclideanEquiv κ 𝕜).symm.toLinearIsometry
  have hadj : ContinuousLinearMap.adjoint
      (countEuclideanEquiv κ 𝕜).symm.toLinearIsometry.toContinuousLinearMap =
        (countEuclideanEquiv κ 𝕜 : _ →L[𝕜] EuclideanSpace 𝕜 κ) :=
    (countEuclideanEquiv κ 𝕜).symm.adjoint_eq_symm
  rw [hadj, schattenGauge_eq_ofReal_schatten p
    (LinearMap.toContinuousLinearMap (toEuclideanLin B))] at h
  rw [LinearEquiv.apply_symm_apply, toContinuousLinearMap_toMatrix_symm]
  exact h

end TauCeti.SchattenClass
