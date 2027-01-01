/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semisimple
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.JordanChevalley.Prod
import TauCeti.LinearAlgebra.JordanChevalley.TensorProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.Basic

/-!
# The multiplicative Jordan–Chevalley decomposition of invertible matrices

For an invertible matrix `C : GL n K` over a perfect field `K`, this file transports the
multiplicative Jordan–Chevalley decomposition `LinearMap.GeneralLinearGroup.semisimplePart` /
`LinearMap.GeneralLinearGroup.unipotentPart` of `Matrix.GeneralLinearGroup.toLin C` back to
matrices, giving the commuting factorization `C = Cₛ Cᵤ` with `Cₛ` semisimple and `Cᵤ - 1`
nilpotent.

## Main definitions

* `Matrix.GeneralLinearGroup.semisimplePart`: the semisimple factor `Cₛ`.
* `Matrix.GeneralLinearGroup.unipotentPart`: the unipotent factor `Cᵤ`.

## Main results

* `Matrix.GeneralLinearGroup.semisimplePart_mul_unipotentPart`,
  `Matrix.GeneralLinearGroup.commute_semisimplePart_unipotentPart`,
  `Matrix.GeneralLinearGroup.isSemisimple_semisimplePart`,
  `Matrix.GeneralLinearGroup.isNilpotent_unipotentPart_sub_one`: the defining properties, and
  `Matrix.GeneralLinearGroup.eq_semisimplePart_and_eq_unipotentPart`: their uniqueness.
* `LinearMap.GeneralLinearGroup.unitsMap_toMatrixAlgEquiv_semisimplePart` and
  `.unitsMap_toMatrixAlgEquiv_unipotentPart`: the matrices of the two factors of an automorphism, in
  any basis, are the factors of its matrix.
* `Matrix.GeneralLinearGroup.charpoly_semisimplePart`: `Cₛ` and `C` have the same characteristic
  polynomial.
* `Matrix.GeneralLinearGroup.isSemisimple_conj_iff`: semisimplicity of an invertible matrix is
  invariant under conjugation.
* `Matrix.GeneralLinearGroup.maxGenEigenspace_semisimplePart`: `Cₛ` and `C` have the same
  maximal generalized eigenspaces.
* `Matrix.GeneralLinearGroup.semisimplePart_conj`, `semisimplePart_fromBlocksGL`,
  `semisimplePart_kroneckerHom`, `semisimplePart_inverseTranspose` and their unipotent
  counterparts: compatibility with conjugation, block-diagonal sums, Kronecker products and
  inverse transposes.

The block-diagonal and Kronecker compatibilities go through the transport lemmas
`Matrix.GeneralLinearGroup.toLin_fromBlocksGL` and `Matrix.GeneralLinearGroup.toLin_kroneckerHom`.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open Matrix

open scoped Kronecker TensorProduct

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

variable [PerfectField K]

/-- The semisimple factor `Cₛ` of the multiplicative Jordan–Chevalley decomposition `C = Cₛ Cᵤ`
of an invertible matrix. -/
noncomputable def semisimplePart (C : GL n K) : GL n K :=
  toLin.symm (LinearMap.GeneralLinearGroup.semisimplePart (toLin C))

/-- The unipotent factor `Cᵤ` of the multiplicative Jordan–Chevalley decomposition `C = Cₛ Cᵤ`
of an invertible matrix. -/
noncomputable def unipotentPart (C : GL n K) : GL n K :=
  toLin.symm (LinearMap.GeneralLinearGroup.unipotentPart (toLin C))

/-- `toLin` carries the matrix semisimple factor to the semisimple factor of `toLin C`. -/
@[simp]
theorem toLin_semisimplePart (C : GL n K) :
    toLin (semisimplePart C) = LinearMap.GeneralLinearGroup.semisimplePart (toLin C) :=
  toLin.apply_symm_apply _

/-- `toLin` carries the matrix unipotent factor to the unipotent factor of `toLin C`. -/
@[simp]
theorem toLin_unipotentPart (C : GL n K) :
    toLin (unipotentPart C) = LinearMap.GeneralLinearGroup.unipotentPart (toLin C) :=
  toLin.apply_symm_apply _

/-- **The matrix of the semisimple factor** of an automorphism, in any basis, is the semisimple
factor of the matrix. -/
theorem _root_.LinearMap.GeneralLinearGroup.unitsMap_toMatrixAlgEquiv_semisimplePart {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : Module.Basis n K V)
    (g : LinearMap.GeneralLinearGroup K V) :
    Units.map (LinearMap.toMatrixAlgEquiv b : Module.End K V →* Matrix n n K)
        (LinearMap.GeneralLinearGroup.semisimplePart g) =
      semisimplePart
        (Units.map (LinearMap.toMatrixAlgEquiv b : Module.End K V →* Matrix n n K) g) := by
  apply toLin.injective
  rw [toLin_semisimplePart]
  exact (LinearMap.GeneralLinearGroup.semisimplePart_unitsMap
    ((LinearMap.toMatrixAlgEquiv b).trans Matrix.toLinAlgEquiv').toAlgHom g).symm

/-- **The matrix of the unipotent factor** of an automorphism, in any basis, is the unipotent
factor of the matrix. -/
theorem _root_.LinearMap.GeneralLinearGroup.unitsMap_toMatrixAlgEquiv_unipotentPart {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : Module.Basis n K V)
    (g : LinearMap.GeneralLinearGroup K V) :
    Units.map (LinearMap.toMatrixAlgEquiv b : Module.End K V →* Matrix n n K)
        (LinearMap.GeneralLinearGroup.unipotentPart g) =
      unipotentPart
        (Units.map (LinearMap.toMatrixAlgEquiv b : Module.End K V →* Matrix n n K) g) := by
  apply toLin.injective
  rw [toLin_unipotentPart]
  exact (LinearMap.GeneralLinearGroup.unipotentPart_unitsMap
    ((LinearMap.toMatrixAlgEquiv b).trans Matrix.toLinAlgEquiv').toAlgHom g).symm

/-- The semisimple and unipotent factors multiply to the original matrix. -/
@[simp]
theorem semisimplePart_mul_unipotentPart (C : GL n K) :
    semisimplePart C * unipotentPart C = C := by
  simp only [semisimplePart, unipotentPart, ← map_mul,
    LinearMap.GeneralLinearGroup.semisimplePart_mul_unipotentPart, MulEquiv.symm_apply_apply]

/-- The semisimple and unipotent factors commute. -/
theorem commute_semisimplePart_unipotentPart (C : GL n K) :
    Commute (semisimplePart C) (unipotentPart C) :=
  (LinearMap.GeneralLinearGroup.commute_semisimplePart_unipotentPart (toLin C)).map
    toLin.symm.toMonoidHom

/-- The semisimple factor acts semisimply on column vectors. -/
@[simp] theorem isSemisimple_semisimplePart (C : GL n K) :
    Module.End.IsSemisimple (semisimplePart C : Matrix n n K).mulVecLin := by
  rw [← isSemisimple_toLin_iff, toLin_semisimplePart]
  exact LinearMap.GeneralLinearGroup.isSemisimple_semisimplePart _

/-- The unipotent factor minus the identity is nilpotent. -/
@[simp] theorem isNilpotent_unipotentPart_sub_one (C : GL n K) :
    IsNilpotent ((unipotentPart C : Matrix n n K) - 1) := by
  rw [← LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff, toLin_unipotentPart]
  exact LinearMap.GeneralLinearGroup.isUnipotent_unipotentPart _

/-- Uniqueness of the multiplicative Jordan–Chevalley decomposition: a commuting factorization
`C = s u` with `s` semisimple and `u - 1` nilpotent is `C = Cₛ Cᵤ`. -/
theorem eq_semisimplePart_and_eq_unipotentPart {C s u : GL n K}
    (hs : Module.End.IsSemisimple (s : Matrix n n K).mulVecLin)
    (hu : IsNilpotent ((u : Matrix n n K) - 1)) (hc : Commute s u) (hmul : s * u = C) :
    s = semisimplePart C ∧ u = unipotentPart C := by
  have hjd := (LinearMap.GeneralLinearGroup.eq_jordanDecomposition_iff (toLin C) (toLin s)
    (toLin u)).2 ⟨(isSemisimple_toLin_iff s).2 hs,
      (LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ u).2 hu,
      hc.map toLin.toMonoidHom, by rw [← map_mul, hmul]⟩
  refine ⟨toLin.injective ?_, toLin.injective ?_⟩
  · rw [toLin_semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_def, ← hjd]
  · rw [toLin_unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_def, ← hjd]

/-- An invertible matrix and its semisimple factor have the same characteristic polynomial. -/
@[simp]
theorem charpoly_semisimplePart (C : GL n K) :
    (semisimplePart C : Matrix n n K).charpoly = (C : Matrix n n K).charpoly := by
  rw [← Matrix.charpoly_mulVecLin, ← Matrix.charpoly_mulVecLin, ← coe_toLin, ← coe_toLin,
    toLin_semisimplePart, LinearMap.GeneralLinearGroup.charpoly_semisimplePart]

/-- A semisimple matrix is its own semisimple factor. -/
@[simp]
theorem semisimplePart_eq_self {C : GL n K}
    (hC : Module.End.IsSemisimple (C : Matrix n n K).mulVecLin) : semisimplePart C = C := by
  rw [semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_eq_self
    ((isSemisimple_toLin_iff C).2 hC), MulEquiv.symm_apply_apply]

/-- A semisimple matrix has trivial unipotent factor. -/
@[simp]
theorem unipotentPart_eq_one_of_isSemisimple {C : GL n K}
    (hC : Module.End.IsSemisimple (C : Matrix n n K).mulVecLin) : unipotentPart C = 1 := by
  rw [unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_eq_one_of_isSemisimple
    ((isSemisimple_toLin_iff C).2 hC), map_one]

theorem semisimplePart_one : semisimplePart (1 : GL n K) = 1 := by
  apply semisimplePart_eq_self
  rw [Units.val_one, Matrix.mulVecLin_one]
  exact Module.End.isSemisimple_id

theorem unipotentPart_one : unipotentPart (1 : GL n K) = 1 := by
  apply unipotentPart_eq_one_of_isSemisimple
  rw [Units.val_one, Matrix.mulVecLin_one]
  exact Module.End.isSemisimple_id

/-- A unipotent matrix has trivial semisimple factor. -/
@[simp]
theorem semisimplePart_eq_one_of_isUnipotent {C : GL n K}
    (hC : IsNilpotent ((C : Matrix n n K) - 1)) : semisimplePart C = 1 := by
  rw [semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_eq_one_of_isUnipotent
    ((LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ C).2 hC), map_one]

/-- A unipotent matrix is its own unipotent factor. -/
@[simp]
theorem unipotentPart_eq_self {C : GL n K}
    (hC : IsNilpotent ((C : Matrix n n K) - 1)) : unipotentPart C = C := by
  rw [unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_eq_self
    ((LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ C).2 hC), MulEquiv.symm_apply_apply]

/-! ### Conjugation -/

/-- Semisimplicity of an invertible matrix is invariant under conjugation. -/
theorem isSemisimple_conj_iff {R : Type*} [CommRing R] (P C : GL n R) :
    Module.End.IsSemisimple ((P * C * P⁻¹ : GL n R) : Matrix n n R).mulVecLin ↔
      Module.End.IsSemisimple (C : Matrix n n R).mulVecLin := by
  rw [← isSemisimple_toLin_iff, ← isSemisimple_toLin_iff, map_mul, map_mul, map_inv,
    LinearMap.GeneralLinearGroup.isSemisimple_conj_iff]

/-- The semisimple factor is conjugation-equivariant. -/
@[simp]
theorem semisimplePart_conj (P C : GL n K) :
    semisimplePart (P * C * P⁻¹) = P * semisimplePart C * P⁻¹ := by
  apply toLin.injective
  simp only [toLin_semisimplePart, map_mul, map_inv,
    ← LinearMap.GeneralLinearGroup.congrLinearEquiv_toLinearEquiv,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv]

/-- The unipotent factor is conjugation-equivariant. -/
@[simp]
theorem unipotentPart_conj (P C : GL n K) :
    unipotentPart (P * C * P⁻¹) = P * unipotentPart C * P⁻¹ := by
  apply toLin.injective
  simp only [toLin_unipotentPart, map_mul, map_inv,
    ← LinearMap.GeneralLinearGroup.congrLinearEquiv_toLinearEquiv,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.unipotentPart_congrLinearEquiv]

/-! ### Generalized eigenspaces -/

/-- An invertible matrix and its semisimple factor have the same maximal generalized
eigenspaces. -/
@[simp]
theorem maxGenEigenspace_semisimplePart (C : GL n K) (μ : K) :
    Module.End.maxGenEigenspace (semisimplePart C : Matrix n n K).mulVecLin μ =
      Module.End.maxGenEigenspace (C : Matrix n n K).mulVecLin μ := by
  rw [← coe_toLin, ← coe_toLin, toLin_semisimplePart]
  exact LinearMap.GeneralLinearGroup.maxGenEigenspace_semisimplePart _ _

/-! ### Block-diagonal sums -/

/-- The semisimple factor of a block-diagonal matrix is computed blockwise. -/
@[simp]
theorem semisimplePart_fromBlocksGL (g : GL n K) (h : GL m K) :
    semisimplePart (TauCeti.fromBlocksGL (g, h)) =
      TauCeti.fromBlocksGL (semisimplePart g, semisimplePart h) := by
  apply toLin.injective
  simp only [toLin_semisimplePart, toLin_fromBlocksGL,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.semisimplePart_prodMap]

/-- The unipotent factor of a block-diagonal matrix is computed blockwise. -/
@[simp]
theorem unipotentPart_fromBlocksGL (g : GL n K) (h : GL m K) :
    unipotentPart (TauCeti.fromBlocksGL (g, h)) =
      TauCeti.fromBlocksGL (unipotentPart g, unipotentPart h) := by
  apply toLin.injective
  simp only [toLin_unipotentPart, toLin_fromBlocksGL,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.unipotentPart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.unipotentPart_prodMap]

/-! ### Kronecker products -/

/-- The semisimple factor of a Kronecker product is the Kronecker product of the semisimple
factors. -/
@[simp]
theorem semisimplePart_kroneckerHom (g : GL n K) (h : GL m K) :
    semisimplePart (kroneckerHom (g, h)) = kroneckerHom (semisimplePart g, semisimplePart h) := by
  apply toLin.injective
  simp only [toLin_semisimplePart, toLin_kroneckerHom,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.semisimplePart_tensorProduct]

/-- The unipotent factor of a Kronecker product is the Kronecker product of the unipotent
factors. -/
@[simp]
theorem unipotentPart_kroneckerHom (g : GL n K) (h : GL m K) :
    unipotentPart (kroneckerHom (g, h)) = kroneckerHom (unipotentPart g, unipotentPart h) := by
  apply toLin.injective
  simp only [toLin_unipotentPart, toLin_kroneckerHom,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.unipotentPart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.unipotentPart_tensorProduct]

/-! ### Inverse transposes -/

private theorem jordanParts_inverseTranspose (C : GL n K) :
    inverseTranspose (semisimplePart C) = semisimplePart (inverseTranspose C) ∧
      inverseTranspose (unipotentPart C) = unipotentPart (inverseTranspose C) := by
  refine eq_semisimplePart_and_eq_unipotentPart
    (isSemisimple_inverseTranspose (isSemisimple_semisimplePart C)) ?_
    ((commute_semisimplePart_unipotentPart C).map inverseTranspose)
    (by rw [← map_mul, semisimplePart_mul_unipotentPart])
  rw [coe_inverseTranspose, ← Matrix.transpose_one, ← Matrix.transpose_sub,
    Matrix.isNilpotent_transpose_iff]
  exact (Units.isNilpotent_inv_sub_one_iff _).2 (isNilpotent_unipotentPart_sub_one C)

/-- The semisimple factor of an inverse transpose is the inverse transpose of the semisimple
factor. -/
@[simp]
theorem semisimplePart_inverseTranspose (C : GL n K) :
    semisimplePart (inverseTranspose C) = inverseTranspose (semisimplePart C) :=
  (jordanParts_inverseTranspose C).1.symm

/-- The unipotent factor of an inverse transpose is the inverse transpose of the unipotent
factor. -/
@[simp]
theorem unipotentPart_inverseTranspose (C : GL n K) :
    unipotentPart (inverseTranspose C) = inverseTranspose (unipotentPart C) :=
  (jordanParts_inverseTranspose C).2.symm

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

/-! ### Scalar multiples -/

private theorem jordanParts_scalar_mul (c : Kˣ) (C : GL n K) :
    scalar n c * semisimplePart C = semisimplePart (scalar n c * C) ∧
      unipotentPart C = unipotentPart (scalar n c * C) := by
  have hss : Module.End.IsSemisimple ((scalar n c * semisimplePart C : GL n K) :
      Matrix n n K).mulVecLin := by
    rw [mulVecLin_scalar_mul]
    exact Module.End.IsSemisimple_smul (c : K) (isSemisimple_semisimplePart C)
  have hcomm : Commute (scalar n c * semisimplePart C) (unipotentPart C) := by
    have hc : Commute (scalar n c) (unipotentPart C) := scalar_commute c _
    exact hc.mul_left (commute_semisimplePart_unipotentPart C)
  exact eq_semisimplePart_and_eq_unipotentPart hss (isNilpotent_unipotentPart_sub_one C) hcomm
    (by rw [mul_assoc, semisimplePart_mul_unipotentPart])

/-- Scaling an invertible matrix multiplies its semisimple factor by the same scalar. -/
@[simp]
theorem semisimplePart_scalar_mul (c : Kˣ) (C : GL n K) :
    semisimplePart (scalar n c * C) = scalar n c * semisimplePart C :=
  (jordanParts_scalar_mul c C).1.symm

/-- Scaling an invertible matrix preserves its unipotent factor. -/
@[simp]
theorem unipotentPart_scalar_mul (c : Kˣ) (C : GL n K) :
    unipotentPart (scalar n c * C) = unipotentPart C :=
  (jordanParts_scalar_mul c C).2.symm

end Matrix.GeneralLinearGroup
