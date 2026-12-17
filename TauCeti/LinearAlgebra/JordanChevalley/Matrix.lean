/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.LinearAlgebra.Eigenspace.Commute
import TauCeti.LinearAlgebra.Eigenspace.Unipotent
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.JordanChevalley.TensorProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent
import TauCeti.LinearAlgebra.Matrix.Transpose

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
* `Matrix.GeneralLinearGroup.maxGenEigenspace_semisimplePart`: `Cₛ` and `C` have the same
  maximal generalized eigenspaces.
* `Matrix.GeneralLinearGroup.semisimplePart_conj`, `semisimplePart_fromBlocksGL`,
  `semisimplePart_kroneckerHom`, `semisimplePart_inverseTranspose` and their unipotent
  counterparts: compatibility with conjugation, block-diagonal sums, Kronecker products and
  inverse transposes.
* `Matrix.GeneralLinearGroup.isSemisimple_inverseTranspose`: the inverse transpose of a semisimple
  invertible matrix is semisimple.

The block-diagonal and Kronecker compatibilities go through the transport lemmas
`Matrix.GeneralLinearGroup.toLin_fromBlocksGL` and `Matrix.GeneralLinearGroup.toLin_kroneckerHom`.
-/

public section

open Matrix

open scoped Kronecker TensorProduct

namespace LinearMap.GeneralLinearGroup

/-- An invertible matrix is semisimple in its natural representation exactly when its matrix
acts semisimply on column vectors. -/
theorem isSemisimple_toLin_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (g : GL m R) :
    IsSemisimple (Matrix.GeneralLinearGroup.toLin g) ↔
      Module.End.IsSemisimple (g : Matrix m m R).mulVecLin := by
  rw [isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin]

end LinearMap.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

/-- The inverse transpose of a semisimple invertible matrix is semisimple. -/
theorem isSemisimple_inverseTranspose {s : GL n K}
    (hs : Module.End.IsSemisimple (s : Matrix n n K).mulVecLin) :
    Module.End.IsSemisimple (inverseTranspose s : Matrix n n K).mulVecLin := by
  have hs_inv : Module.End.IsSemisimple ((s⁻¹ : GL n K) : Matrix n n K).mulVecLin := by
    rw [← LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff, map_inv]
    exact ((LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff s).2 hs).inv
  have hsq := hs_inv.minpoly_squarefree
  rw [Matrix.minpoly_mulVecLin, ← Matrix.minpoly_transpose, ← Matrix.minpoly_mulVecLin,
    ← coe_inverseTranspose] at hsq
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (minpoly.aeval _ _)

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
theorem toLin_semisimplePart (C : GL n K) :
    toLin (semisimplePart C) = LinearMap.GeneralLinearGroup.semisimplePart (toLin C) :=
  toLin.apply_symm_apply _

/-- `toLin` carries the matrix unipotent factor to the unipotent factor of `toLin C`. -/
theorem toLin_unipotentPart (C : GL n K) :
    toLin (unipotentPart C) = LinearMap.GeneralLinearGroup.unipotentPart (toLin C) :=
  toLin.apply_symm_apply _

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
theorem isSemisimple_semisimplePart (C : GL n K) :
    Module.End.IsSemisimple (semisimplePart C : Matrix n n K).mulVecLin := by
  rw [← LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff, toLin_semisimplePart]
  exact LinearMap.GeneralLinearGroup.isSemisimple_semisimplePart _

/-- The unipotent factor minus the identity is nilpotent. -/
theorem isNilpotent_unipotentPart_sub_one (C : GL n K) :
    IsNilpotent ((unipotentPart C : Matrix n n K) - 1) := by
  rw [← LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff, toLin_unipotentPart]
  exact LinearMap.GeneralLinearGroup.isUnipotent_unipotentPart _

/-- The inverse of the unipotent factor is unipotent. -/
theorem isNilpotent_inv_unipotentPart_sub_one (C : GL n K) :
    IsNilpotent ((((unipotentPart C)⁻¹ : GL n K) : Matrix n n K) - 1) := by
  rw [← LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff, map_inv, toLin_unipotentPart]
  exact (LinearMap.GeneralLinearGroup.isUnipotent_unipotentPart _).inv

/-- Uniqueness of the multiplicative Jordan–Chevalley decomposition: a commuting factorization
`C = s u` with `s` semisimple and `u - 1` nilpotent is `C = Cₛ Cᵤ`. -/
theorem eq_semisimplePart_and_eq_unipotentPart {C s u : GL n K}
    (hs : Module.End.IsSemisimple (s : Matrix n n K).mulVecLin)
    (hu : IsNilpotent ((u : Matrix n n K) - 1)) (hc : Commute s u) (hmul : s * u = C) :
    s = semisimplePart C ∧ u = unipotentPart C := by
  have hjd := (LinearMap.GeneralLinearGroup.eq_jordanDecomposition_iff (toLin C) (toLin s)
    (toLin u)).2 ⟨(LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff s).2 hs,
      (LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ u).2 hu,
      hc.map toLin.toMonoidHom, by rw [← map_mul, hmul]⟩
  refine ⟨toLin.injective ?_, toLin.injective ?_⟩
  · rw [toLin_semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_def, ← hjd]
  · rw [toLin_unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_def, ← hjd]

/-- A semisimple matrix is its own semisimple factor. -/
@[simp]
theorem semisimplePart_eq_self {C : GL n K}
    (hC : Module.End.IsSemisimple (C : Matrix n n K).mulVecLin) : semisimplePart C = C := by
  rw [semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_eq_self
    ((LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff C).2 hC), MulEquiv.symm_apply_apply]

/-- A semisimple matrix has trivial unipotent factor. -/
@[simp]
theorem unipotentPart_eq_one_of_isSemisimple {C : GL n K}
    (hC : Module.End.IsSemisimple (C : Matrix n n K).mulVecLin) : unipotentPart C = 1 := by
  rw [unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_eq_one_of_isSemisimple
    ((LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff C).2 hC), map_one]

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

/-- The logarithm of the unipotent factor stays nilpotent after mapping coefficients. -/
theorem isNilpotent_map_log_unipotentPart [CharZero K] {R : Type*} [CommRing R]
    (C : GL n K) (f : K →+* R) :
    IsNilpotent ((IsNilpotent.log (unipotentPart C : Matrix n n K)).map f) :=
  (IsNilpotent.isNilpotent_log (isNilpotent_unipotentPart_sub_one C)).map f.mapMatrix

/-- The semisimple factor commutes with the logarithm of the unipotent factor. -/
theorem commute_semisimplePart_log_unipotentPart [CharZero K] (C : GL n K) :
    Commute (semisimplePart C : Matrix n n K)
      (IsNilpotent.log (unipotentPart C : Matrix n n K)) := by
  have hsub : Commute (semisimplePart C : Matrix n n K) ((unipotentPart C : Matrix n n K) - 1) :=
    ((commute_semisimplePart_unipotentPart C).map (Units.coeHom _)).sub_right
      (Commute.one_right _)
  rw [IsNilpotent.log_def]
  exact Commute.sum_right _ _ _ fun i _ ↦ (hsub.pow_right i).smul_right _

/-! ### Conjugation -/

/-- The semisimple factor is conjugation-equivariant. -/
theorem semisimplePart_conj (P C : GL n K) :
    semisimplePart (P * C * P⁻¹) = P * semisimplePart C * P⁻¹ := by
  apply toLin.injective
  simp only [toLin_semisimplePart, map_mul, map_inv,
    ← LinearMap.GeneralLinearGroup.congrLinearEquiv_toLinearEquiv,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv]

/-- The unipotent factor is conjugation-equivariant. -/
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
theorem maxGenEigenspace_semisimplePart (C : GL n K) (μ : K) :
    Module.End.maxGenEigenspace (semisimplePart C : Matrix n n K).mulVecLin μ =
      Module.End.maxGenEigenspace (C : Matrix n n K).mulVecLin μ := by
  -- Multiplying by a commuting unipotent matrix does not shrink maximal generalized eigenspaces.
  have key {g u : GL n K} (hc : Commute g u) (hu : IsNilpotent ((u : Matrix n n K) - 1)) :
      Module.End.maxGenEigenspace (g : Matrix n n K).mulVecLin μ ≤
        Module.End.maxGenEigenspace ((g * u : GL n K) : Matrix n n K).mulVecLin μ := by
    rw [← coe_toLin, ← coe_toLin, map_mul, Units.val_mul]
    exact Module.End.maxGenEigenspace_le_mul_of_commute
      ((hc.map toLin.toMonoidHom).map (Units.coeHom _))
      ((LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ u).2 hu).maxGenEigenspace_one_eq_top
      μ
  have hc : Commute C (unipotentPart C)⁻¹ := by
    simpa only [semisimplePart_mul_unipotentPart] using
      ((commute_semisimplePart_unipotentPart C).mul_left (Commute.refl _)).inv_right
  refine le_antisymm ?_ ?_
  · simpa only [semisimplePart_mul_unipotentPart] using
      key (commute_semisimplePart_unipotentPart C) (isNilpotent_unipotentPart_sub_one C)
  · simpa only [mul_inv_eq_of_eq_mul (semisimplePart_mul_unipotentPart C).symm] using
      key hc (isNilpotent_inv_unipotentPart_sub_one C)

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
  exact isNilpotent_inv_unipotentPart_sub_one C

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

end Matrix.GeneralLinearGroup
