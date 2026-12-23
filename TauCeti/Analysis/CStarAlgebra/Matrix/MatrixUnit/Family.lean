/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Matrix.Units
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic

/-!
# The standard matrix units of `M_n(ℂ)` as a star-closed family

The standard matrix units of `M_n(ℂ)` are a star-closed family of matrix units
(`TauCeti.IsStarMatrixUnits`, `CStarMatrix.isStarMatrixUnits_matrixUnit`). They are nonzero and
have dense linear span (`CStarMatrix.dense_span_range_matrixUnit`).
-/

public section

noncomputable section

namespace CStarMatrix

open TauCeti

variable (n : Type*) [DecidableEq n]

/-- The standard matrix units of `M_n(ℂ)` are a family of matrix units. -/
theorem isStarMatrixUnits_matrixUnit [Fintype n] :
    IsStarMatrixUnits (matrixUnit : n → n → CStarMatrix n n ℂ) where
  mul_same := matrixUnit_mul_matrixUnit
  mul_of_ne i _ _ l h := matrixUnit_mul_matrixUnit_of_ne i l h
  star_eq := star_matrixUnit

variable {n}

theorem matrixUnit_self_ne_zero (i : n) : (matrixUnit i i : CStarMatrix n n ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (α := ℂ) <| by simpa using congr_fun₂ h i i

/-- The standard matrix units span a dense subspace of `M_n(ℂ)`. -/
theorem dense_span_range_matrixUnit [Finite n] : Dense (Submodule.span ℂ
    (Set.range (Function.uncurry (matrixUnit : n → n → CStarMatrix n n ℂ))) :
      Set (CStarMatrix n n ℂ)) := by
  have := Fintype.ofFinite n
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun M ↦ subset_closure ?_)
  rw [SetLike.mem_coe, eq_sum_smul_ofMatrix_single_one M]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨(i, j), ofMatrix.symm_apply_eq.1 (ofMatrix_symm_matrixUnit i j)⟩

end CStarMatrix
