/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.LinearAlgebra.BilinearForm.DetRatio
public import TauCeti.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gram determinant ratios of compressed operators

The determinant of a compression to a finite-dimensional subspace is the Gram determinant
ratio of the restricted form relative to the subspace inner product.
-/

public noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- In the inner product on a finite-dimensional subspace, the Gram determinant ratio of a
restricted form is the determinant of its compression. -/
theorem detRatio_innerₗ_comp_eq_det_compression
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (S : Submodule ℝ E) [FiniteDimensional ℝ S] :
    LinearMap.BilinForm.detRatio (innerₗ S)
        (LinearMap.BilinForm.comp (innerₗ E) S.subtype (A.toLinearMap.comp S.subtype)) =
      (A.compression S.subtypeL).det := by
  let b := stdOrthonormalBasis ℝ S
  have hb : LinearMap.BilinForm.toMatrix b.toBasis (innerₗ S) = 1 := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, b.inner_eq_ite, Matrix.one_apply]
  rw [b.toBasis.bilinFormDetRatio_eq_det_bilinFormToMatrix_of_eq_one hb,
    ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, coe_coe,
    inner_compression_apply]
  simp [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply]

end ContinuousLinearMap
