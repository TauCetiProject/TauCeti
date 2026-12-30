/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The unitary group of Euclidean space in the general linear group

Over `𝕜 = ℝ` or `ℂ`, the matrix in the standard basis of a unitary operator on
`EuclideanSpace 𝕜 ι` is invertible. This gives an injective group homomorphism
`TauCeti.unitaryEuclideanToGL` from the unitary group of `EuclideanSpace 𝕜 ι` to `GL ι 𝕜`. It is a
closed embedding (`TauCeti.isClosedEmbedding_unitaryEuclideanToGL`), and its range is the group of
unitary matrices (`TauCeti.range_unitaryEuclideanToGL`).
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

namespace TauCeti

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

variable (ι 𝕜) in
/-- The inclusion of the unitary group of `EuclideanSpace 𝕜 ι` into `GL ι 𝕜`: the matrix of a
unitary operator in the standard basis. -/
def unitaryEuclideanToGL : unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) →* GL ι 𝕜 :=
  Unitary.toUnits.comp (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm.toMonoidHom

/-- The matrix of `unitaryEuclideanToGL ι 𝕜 u` is the matrix of `u` in the standard basis. -/
@[simp]
theorem coe_unitaryEuclideanToGL (u : unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) :
    (unitaryEuclideanToGL ι 𝕜 u : Matrix ι ι 𝕜) =
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm u :=
  coe_matrixUnitaryContinuousMulEquivEuclidean_symm u

/-- The matrix of a unitary operator acts on coordinate vectors as the operator. -/
theorem unitaryEuclideanToGL_mulVec
    (u : unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) (w : ι → 𝕜) :
    (unitaryEuclideanToGL ι 𝕜 u : Matrix ι ι 𝕜) *ᵥ w =
      ((u : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) (WithLp.toLp 2 w)).ofLp := by
  rw [coe_unitaryEuclideanToGL, ← Matrix.ofLp_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]

/-- A unitary operator is determined by its matrix. -/
theorem unitaryEuclideanToGL_injective : Function.Injective (unitaryEuclideanToGL ι 𝕜) :=
  Unitary.toUnits_injective.comp (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm.injective

/-- The matrix of a unitary operator depends continuously on the operator, as an invertible
matrix. -/
theorem continuous_unitaryEuclideanToGL : Continuous (unitaryEuclideanToGL ι 𝕜) := by
  have h : Continuous fun u ↦ ((matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm u :
      Matrix ι ι 𝕜) :=
    continuous_subtypeVal.comp (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm.continuous
  -- The inverse of a unitary matrix is its adjoint.
  exact Units.continuous_iff.2 ⟨h, h.star⟩

/-- The inclusion of the unitary group of `EuclideanSpace 𝕜 ι` into `GL ι 𝕜` is a closed
embedding. -/
theorem isClosedEmbedding_unitaryEuclideanToGL :
    Topology.IsClosedEmbedding (unitaryEuclideanToGL ι 𝕜) := by
  have : CompactSpace (unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) :=
    (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).toHomeomorph.compactSpace
  exact continuous_unitaryEuclideanToGL.isClosedEmbedding unitaryEuclideanToGL_injective

/-- The matrices of the unitary operators on `EuclideanSpace 𝕜 ι` are the unitary matrices. -/
theorem range_unitaryEuclideanToGL :
    (unitaryEuclideanToGL ι 𝕜).range = unitarySubgroup (GL ι 𝕜) := by
  ext g
  rw [mem_unitarySubgroup_iff, Unitary.mem_iff]
  constructor
  · rintro ⟨u, rfl⟩
    have h := ((matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm u).property
    exact ⟨Units.ext h.1, Units.ext h.2⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨matrixUnitaryContinuousMulEquivEuclidean ι 𝕜
      ⟨g, congrArg Units.val h₁, congrArg Units.val h₂⟩, Units.ext ?_⟩
    rw [coe_unitaryEuclideanToGL, coe_matrixUnitaryContinuousMulEquivEuclidean,
      StarAlgEquiv.symm_apply_apply]

end TauCeti
