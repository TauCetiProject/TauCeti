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
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Gram determinant ratios of compressed operators

The determinant of a compression to a finite-dimensional subspace is the Gram determinant
ratio of the restricted form relative to the subspace inner product.
-/

public noncomputable section

open scoped InnerProductSpace

namespace Submodule

/-- In the inner product on a finite-dimensional subspace, the Gram determinant ratio of a
restricted form is the determinant of its compression. -/
theorem detRatio_innerₗ_comp_eq_det_orthogonalCompression
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (A : Module.End ℝ E) :
    LinearMap.BilinForm.detRatio (innerₗ S)
        (LinearMap.BilinForm.comp (innerₗ E) S.subtype (A.comp S.subtype)) =
      LinearMap.det (S.orthogonalCompression A) := by
  let b := stdOrthonormalBasis ℝ S
  rw [b.toBasis.bilinFormDetRatio_eq_det_bilinFormToMatrix_of_eq_one
      (LinearMap.BilinForm.toMatrix_innerₗ_orthonormalBasis b),
    ← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_orthonormalBasis_apply, S.inner_orthogonalCompression_apply]
  simp [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply]

end Submodule
