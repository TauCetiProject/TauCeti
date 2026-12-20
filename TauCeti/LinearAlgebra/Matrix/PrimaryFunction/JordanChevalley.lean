/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.ScalarOn
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup

/-!
# Generalized-eigenspace evaluation and the multiplicative Jordan decomposition

Over a perfect field, an invertible matrix and its semisimple part share the same maximal
generalized eigenspaces (`Matrix.GeneralLinearGroup.maxGenEigenspace_semisimplePart`). Hence
`Matrix.scalarOn` takes the same value on both.
-/

public section

namespace Matrix.GeneralLinearGroup
open Module.End

/-- On a generalized eigenvector the semisimple part acts by the eigenvalue. -/
theorem semisimplePart_mulVec_eq_smul_of_mem_maxGenEigenspace {K n : Type*}
    [Field K] [PerfectField K] [Fintype n] [DecidableEq n] (C : GL n K) {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace (C : Matrix n n K).mulVecLin μ) :
    (C.semisimplePart : Matrix n n K) *ᵥ v = μ • v :=
  mem_eigenspace_iff.mp <| (isFinitelySemisimple_iff_isSemisimple.mpr
    (isSemisimple_semisimplePart C)).maxGenEigenspace_eq_eigenspace μ ▸
    ((maxGenEigenspace_semisimplePart C μ).symm ▸ hv)

/-- Transposition preserves the agreement of generalized eigenspaces of an invertible
matrix and its semisimple part. -/
theorem maxGenEigenspace_transpose_semisimplePart {K n : Type*} [Field K] [PerfectField K]
    [Fintype n] [DecidableEq n] (C : GL n K) (μ : K) :
    maxGenEigenspace (C.semisimplePart : Matrix n n K)ᵀ.mulVecLin μ =
      maxGenEigenspace (C : Matrix n n K)ᵀ.mulVecLin μ := by
  have h1 : (C.semisimplePart : Matrix n n K)ᵀ =
      ((((GeneralLinearGroup.inverseTranspose C).semisimplePart)⁻¹ : GL n K) : Matrix n n K) := by
    rw [GeneralLinearGroup.semisimplePart_inverseTranspose,
      GeneralLinearGroup.coe_inv_inverseTranspose]
  have h2 : (C : Matrix n n K)ᵀ =
      (((GeneralLinearGroup.inverseTranspose C)⁻¹ : GL n K) : Matrix n n K) :=
    (GeneralLinearGroup.coe_inv_inverseTranspose C).symm
  rw [h1, h2, maxGenEigenspace, maxGenEigenspace, ← GeneralLinearGroup.coe_toLin,
    ← GeneralLinearGroup.coe_toLin, map_inv, map_inv, ← inv_inv μ,
    LinearMap.GeneralLinearGroup.genEigenspace_inv,
    LinearMap.GeneralLinearGroup.genEigenspace_inv,
    GeneralLinearGroup.coe_toLin, GeneralLinearGroup.coe_toLin]
  exact GeneralLinearGroup.maxGenEigenspace_semisimplePart _ _


/-- Evaluating a function on the generalized eigenspaces of the semisimple part of an
invertible matrix agrees with evaluating it on those of the matrix itself. -/
@[simp]
theorem scalarOn_semisimplePart {K R n : Type*} [Field K] [PerfectField K] [CommSemiring R]
    [Algebra K R] [Fintype n] [DecidableEq n] (C : GL n K) (φ : K → R) :
    (semisimplePart C : Matrix n n K).scalarOn φ = (C : Matrix n n K).scalarOn φ := by
  have hspan :
      (⨆ μ, Module.End.maxGenEigenspace (semisimplePart C : Matrix n n K).mulVecLin μ) =
        ⨆ μ, Module.End.maxGenEigenspace (C : Matrix n n K).mulVecLin μ := by
    simp_rw [maxGenEigenspace_semisimplePart]
  by_cases hC : ⨆ μ, Module.End.maxGenEigenspace (C : Matrix n n K).mulVecLin μ = ⊤
  · have hCs : ⨆ μ, Module.End.maxGenEigenspace (semisimplePart C : Matrix n n K).mulVecLin μ =
        ⊤ := hspan.trans hC
    rw [Matrix.eq_scalarOn_iff hC]
    intro μ v hv
    exact Matrix.scalarOn_mulVec_of_mem_maxGenEigenspace hCs φ
      ((maxGenEigenspace_semisimplePart C μ).symm ▸ hv)
  · have hCs : ⨆ μ, Module.End.maxGenEigenspace (semisimplePart C : Matrix n n K).mulVecLin μ ≠
        ⊤ := by rwa [hspan]
    rw [Matrix.scalarOn_eq_zero hCs, Matrix.scalarOn_eq_zero hC]

end Matrix.GeneralLinearGroup
