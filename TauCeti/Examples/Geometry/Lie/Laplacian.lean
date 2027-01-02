/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Lie.Subgroup.Torus.Stabilizer
public import TauCeti.Geometry.Lie.Laplacian.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Checks: the determinant is harmonic on `O(2)`

On a disconnected compact Lie group the kernel of the Laplacian is larger than the constants
(`TauCeti.AdInvariantInner.laplacian_eq_zero_iff`). On the orthogonal group `O(2)`, with any
`Ad`-invariant inner product on its Lie algebra, both the constant function `1` and the determinant
are harmonic, and the determinant is not constant.
-/

public section

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.Examples.OrthogonalTwo

-- The Lie group structure of the unitary matrix group is built for the topology of the `L∞`
-- operator norm, which is the entrywise topology by `rfl` (`Matrix.linftyOpTopologicalSpace_eq`).
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- The determinant is locally constant on `O(2)`: it is continuous with values in `{1, -1}`. -/
private theorem isLocallyConstant_det :
    IsLocallyConstant fun U : unitarySubgroup (GL (Fin 2) ℝ) ↦
      ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  let d : unitarySubgroup (GL (Fin 2) ℝ) → ({1, -1} : Set ℝ) := fun U ↦
    ⟨((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det,
      GeneralLinearGroup.det_eq_one_or_neg_one_of_mem_unitarySubgroup U.property⟩
  have hd : Continuous d :=
    (Units.continuous_val.comp continuous_subtypeVal).matrix_det.subtype_mk _
  exact ((IsLocallyConstant.iff_continuous d).2 hd).comp Subtype.val

/-- **The determinant is harmonic on `O(2)`**, for every `Ad`-invariant inner product. -/
theorem laplacian_det (B : AdInvariantInner 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) :
    B.laplacian (fun U ↦ ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det) = 0 :=
  B.laplacian_eq_zero_of_isLocallyConstant isLocallyConstant_det

/-- The constant function `1` is harmonic on `O(2)`. -/
example (B : AdInvariantInner 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) :
    B.laplacian (fun _ ↦ (1 : ℝ)) = 0 :=
  B.laplacian_const 1

/-- The determinant takes the value `-1` on `O(2)`, at a reflection, so it is not constant. -/
theorem exists_det_eq_neg_one : ∃ U : unitarySubgroup (GL (Fin 2) ℝ),
    ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  let R := orthogonalDiagonalReflection ℝ (0 : Fin 2)
  have h : (R : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := det_orthogonalDiagonalReflection ℝ 0
  let M : GL (Fin 2) ℝ :=
    GeneralLinearGroup.mkOfDetNeZero (R : Matrix (Fin 2) (Fin 2) ℝ) (by rw [h]; norm_num)
  exact ⟨⟨M, GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup.2 R.property⟩, h⟩

end TauCeti.Examples.OrthogonalTwo
