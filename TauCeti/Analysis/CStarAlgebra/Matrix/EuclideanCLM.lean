/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Scalar C⋆-matrices as operators on `EuclideanSpace`

`CStarMatrix.toEuclideanCLM` is the star algebra isomorphism between `CStarMatrix n n ℂ` and the
operators on `EuclideanSpace ℂ n`, through Mathlib's `Matrix.toEuclideanCLM`. It preserves norms
(`CStarMatrix.norm_toEuclideanCLM`), traces (`CStarMatrix.trace_toEuclideanCLM`), operator-range
dimensions (`CStarMatrix.finrank_range_toEuclideanCLM`), and the order
(`CStarMatrix.toEuclideanCLM_le_toEuclideanCLM_iff`), and sends the matrix product `x⋆y` to the
composition `x† ∘L y` of operators (`CStarMatrix.toEuclideanCLM_symm_adjoint_comp`), together with
the rank-one Gram identity `CStarMatrix.star_toEuclideanCLM_symm_rankOne_mul_self`.

`CompletelyPositiveMap.compToEuclideanCLM` reads the values of a completely positive map into
`CStarMatrix m m ℂ` as operators on `EuclideanSpace ℂ m`, the form of a completely positive map
into `B(H)` to which Stinespring's theorem applies.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace CStarMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The star algebra isomorphism between `CStarMatrix n n ℂ` and the operators on
`EuclideanSpace ℂ n`, through `Matrix.toEuclideanCLM`. -/
def toEuclideanCLM : CStarMatrix n n ℂ ≃⋆ₐ[ℂ]
    (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  (ofMatrixStarAlgEquiv (n := n) (A := ℂ)).symm.trans Matrix.toEuclideanCLM

/-- `toEuclideanCLM` is `Matrix.toEuclideanCLM` on the underlying matrix. -/
theorem toEuclideanCLM_apply (x : CStarMatrix n n ℂ) :
    toEuclideanCLM x = Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (ofMatrix.symm x) :=
  (rfl)

/-- `toEuclideanCLM.symm` is `Matrix.toEuclideanCLM.symm`, as a `CStarMatrix`. -/
theorem toEuclideanCLM_symm_apply (Z : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    toEuclideanCLM.symm Z = ofMatrix ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm Z) :=
  (rfl)

/-- The linear map underlying `CStarMatrix.toEuclideanCLM x` is
`Matrix.toEuclideanLin (ofMatrix.symm x)`. -/
theorem coe_toEuclideanCLM_eq_toEuclideanLin (x : CStarMatrix n n ℂ) :
    (toEuclideanCLM x).toLinearMap = Matrix.toEuclideanLin (ofMatrix.symm x) := by
  rw [toEuclideanCLM_apply, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]

/-- The dimension of the range of `CStarMatrix.toEuclideanCLM x` equals
`Matrix.rank (ofMatrix.symm x)`. -/
theorem finrank_range_toEuclideanCLM (x : CStarMatrix n n ℂ) :
    Module.finrank ℂ (LinearMap.range (toEuclideanCLM x).toLinearMap) =
      Matrix.rank (ofMatrix.symm x) := by
  rw [coe_toEuclideanCLM_eq_toEuclideanLin, ← Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- The entries of a matrix are the matrix coefficients of its operator in the standard basis. -/
theorem inner_single_toEuclideanCLM_single (x : CStarMatrix n n ℂ) (i j : n) :
    ⟪EuclideanSpace.single i 1, toEuclideanCLM x (EuclideanSpace.single j 1)⟫_ℂ = x i j := by
  simp [toEuclideanCLM_apply, EuclideanSpace.inner_single_left]

/-- The trace of the operator of a matrix is the trace of the matrix. -/
@[simp]
theorem trace_toEuclideanCLM (x : CStarMatrix n n ℂ) :
    LinearMap.trace ℂ _ (toEuclideanCLM x).toLinearMap = (ofMatrix.symm x).trace := by
  rw [toEuclideanCLM_apply, Matrix.trace_toEuclideanCLM]

/-- `toEuclideanCLM` preserves norms. -/
@[simp]
theorem norm_toEuclideanCLM (x : CStarMatrix n n ℂ) : ‖toEuclideanCLM x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map toEuclideanCLM toEuclideanCLM.injective x

/-- `toEuclideanCLM` preserves and reflects the order. -/
@[simp]
theorem toEuclideanCLM_le_toEuclideanCLM_iff {x y : CStarMatrix n n ℂ} :
    toEuclideanCLM x ≤ toEuclideanCLM y ↔ x ≤ y :=
  NonUnitalStarAlgHom.map_le_map_iff toEuclideanCLM toEuclideanCLM.injective

/-- `toEuclideanCLM` turns adjoints of operators into adjoints of matrices. -/
theorem toEuclideanCLM_symm_adjoint_comp (U W : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    toEuclideanCLM.symm (U.adjoint ∘L W) =
      star (toEuclideanCLM.symm U) * toEuclideanCLM.symm W := by
  rw [StarAlgEquiv.symm_apply_eq, map_mul, map_star, StarAlgEquiv.apply_symm_apply,
    StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def]

/-- **Rank-one Gram identity** in `CStarMatrix`:
`star (rankOne ℂ η ξ) * rankOne ℂ η ξ = (‖η‖ ^ 2) • rankOne ℂ ξ ξ` under `toEuclideanCLM`. -/
theorem star_toEuclideanCLM_symm_rankOne_mul_self (η ξ : EuclideanSpace ℂ n) :
    star (toEuclideanCLM.symm (InnerProductSpace.rankOne ℂ η ξ)) *
      toEuclideanCLM.symm (InnerProductSpace.rankOne ℂ η ξ) =
      (‖η‖ ^ 2) • toEuclideanCLM.symm (InnerProductSpace.rankOne ℂ ξ ξ) := by
  refine EquivLike.injective toEuclideanCLM ?_
  rw [map_mul, map_star, ← algebraMap_smul ℂ (‖η‖ ^ 2), map_smul]
  simp [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne,
    ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne]

end CStarMatrix

namespace CompletelyPositiveMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {m : Type*} [Fintype m] [DecidableEq m]

/-- A completely positive map into `M_m(ℂ)`, with its values read as operators on `ℂ^m` through
`CStarMatrix.toEuclideanCLM`. -/
def compToEuclideanCLM (φ : A →CP CStarMatrix m m ℂ) :
    A →CP (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :=
  (CompletelyPositiveMap.ofClass CStarMatrix.toEuclideanCLM).comp φ

/-- `φ.compToEuclideanCLM a` is the operator of the matrix `φ a`. -/
@[simp]
theorem compToEuclideanCLM_apply (φ : A →CP CStarMatrix m m ℂ) (a : A) :
    φ.compToEuclideanCLM a = CStarMatrix.toEuclideanCLM (φ a) := by
  rw [compToEuclideanCLM, comp_apply, CompletelyPositiveMap.coe_ofClass]

end CompletelyPositiveMap
