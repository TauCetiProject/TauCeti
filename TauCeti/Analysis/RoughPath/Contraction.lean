/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.HolderRoughPath

/-!
# The contraction of bilinear maps with second-level tensors as a bounded bilinear map

`RoughPath.contract2 B A = ∑ᵢⱼ A (i, j) • B eᵢ eⱼ` is bounded and bilinear in `(B, A)`. This file
bundles it as a continuous bilinear map, so that it can be the integrand of a Young integral
against a path of second-level tensors, and records how it behaves under linear maps of the target
and under the transpose.

## Main declarations

* `TauCeti.RoughPath.contract2CLM`: `contract2` as a continuous bilinear map.
* `TauCeti.RoughPath.map_contract2`: a continuous linear map `L` commutes with the contraction.
* `TauCeti.RoughPath.contract2_transpose2`: `contract2 B Aᵀ` is the contraction of `A` with the
  bilinear map `B` with swapped arguments.
-/

public section

noncomputable section

namespace TauCeti.RoughPath

variable {d : ℕ} {W U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The contraction `contract2` as a continuous bilinear map. -/
def contract2CLM : (Vec d →L[ℝ] Vec d →L[ℝ] W) →L[ℝ] Ten2 d →L[ℝ] W :=
  LinearMap.mkContinuous₂ (E := Vec d →L[ℝ] Vec d →L[ℝ] W) (F := Ten2 d) (G := W)
    (LinearMap.mk₂ ℝ contract2 contract2_add_left contract2_smul_left contract2_add_right
      contract2_smul_right) (d ^ 2) norm_contract2_le

@[simp]
theorem contract2CLM_apply (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2CLM B A = contract2 B A := (rfl)

/-- A continuous linear map commutes with the contraction. -/
theorem map_contract2 (L : W →L[ℝ] U) (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    L (contract2 B A) = contract2 ((ContinuousLinearMap.compL ℝ (Vec d) W U L).comp B) A := by
  simp [contract2_def]

/-- The contraction with a transposed tensor is the contraction of the bilinear map with swapped
arguments. -/
theorem contract2_transpose2 (B : Vec d →L[ℝ] Vec d →L[ℝ] W) (A : Ten2 d) :
    contract2 B (transpose2 A) = contract2 B.flip A := by
  simp only [contract2_def, transpose2_apply, ContinuousLinearMap.flip_apply]
  exact Finset.sum_comm

end TauCeti.RoughPath
