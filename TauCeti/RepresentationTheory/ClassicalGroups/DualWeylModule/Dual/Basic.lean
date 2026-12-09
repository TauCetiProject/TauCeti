/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.PEquiv
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.Order.Hom.PowersetCard
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Matrix.Compound
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Complement

/-!
# Duality of dual Weyl modules by complementary minors

Given two Young diagrams `μ` and `μ'` with the same number of columns `D = μ.rowLen 0 = μ'.rowLen 0`
whose column heights are complementary in `N` (that is,
`μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N` for every column `j : Fin (μ.rowLen 0)`),
replacing each column of a column-strict filling of `μ` in `N` letters by its complement in `Fin N`
defines a bijection `TauCeti.DualWeylModule.complFilling` between `ColumnStrictFilling N μ` and
`ColumnStrictFilling N μ'`.

The transpose of the signed tensor complement for this bijection, normalized by a constant
sign, gives the orthogonal integer matrix `TauCeti.DualWeylModule.dualTensorMatrix` on basis
tensors. By Jacobi's complementary-minor identity, `dualTensorMatrix` intertwines the tensor action
`tensorCompound μ' g` with `g.det ^ (μ.rowLen 0) • tensorCompound μ g⁻¹ᵀ` for every invertible
`N × N` matrix `g` over every commutative ring `R`, and intertwines the evaluation vectors of `y`
and `y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix`.

Restricting along `tensorEmbedding` produces an integer matrix
`TauCeti.DualWeylModule.dualIsometryMatrix` from `BoundedSSYT N μ'` to `BoundedSSYT N μ` that is
unimodular (admitting a two-sided integer inverse), isometric for `gramMatrix`, sends evaluation
vectors of invertible matrices `y` to `y.det ^ (μ.rowLen 0)` times those of
`y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix`, and intertwines `schurMatrix μ g⁻¹ᵀ` with
`schurRep μ' (-(μ.rowLen 0 : ℤ)) g` over every commutative ring `R`. Taking `Matrix.kroneckerPi`
over a finite family of places gives the multi-place dual isometry.

## Main definitions

* `TauCeti.DualWeylModule.complFilling`: the bijection between `ColumnStrictFilling N μ` and
  `ColumnStrictFilling N μ'` taking complementary row sets in reversed column order.
* `TauCeti.DualWeylModule.dualTensorMatrix`: the signed orthogonal integer matrix on basis tensors
  associated to `complFilling`.
* `TauCeti.DualWeylModule.dualIsometryMatrix`: the restriction of `dualTensorMatrix` to the dual
  Weyl lattice in the standard bideterminant basis.

## Main results

* `TauCeti.DualWeylModule.colLen_zero_le_of_compl`, `TauCeti.DualWeylModule.compl_colLen_symm`,
  `TauCeti.DualWeylModule.complFilling_apply`, `TauCeti.DualWeylModule.complFilling_apply_rev`,
  and `TauCeti.DualWeylModule.complFilling_symm`: column-height bound, symmetry, and
  characterizing equations of `complFilling`.
* `TauCeti.DualWeylModule.transpose_mul_dualTensorMatrix` and
  `TauCeti.DualWeylModule.dualTensorMatrix_mul_transpose`: `dualTensorMatrix` is orthogonal.
* `TauCeti.DualWeylModule.dualTensorMatrix_mul_tensorCompound`: `dualTensorMatrix` intertwines
  `tensorCompound μ' g` with `g.det ^ (μ.rowLen 0) • tensorCompound μ g⁻¹ᵀ`.
* `TauCeti.DualWeylModule.dualTensorMatrix_mulVec_tensorEmbedding_evalVector`: tensor-level
  evaluation compatibility for invertible `N × N` matrices.
* `TauCeti.DualWeylModule.dualIsometryMatrix_def`,
  `TauCeti.DualWeylModule.tensorEmbedding_mul_dualIsometryMatrix`, and
  `TauCeti.DualWeylModule.tensorEmbedding_mul_dualIsometryMatrix_map`: defining equation and
  intertwining `tensorEmbedding ℤ N μ * dualIsometryMatrix hrow hcol =
    dualTensorMatrix hrow hcol * tensorEmbedding ℤ N μ'` (and its base change to every `R`).
* `TauCeti.DualWeylModule.dualIsometryMatrix_transpose_mul_gramMatrix_mul`:
  `dualIsometryMatrix` is an isometry for `gramMatrix`.
* `TauCeti.DualWeylModule.dualIsometryMatrix_mulVec_evalVector`: action of `dualIsometryMatrix` on
  evaluation vectors of invertible matrices.
* `TauCeti.DualWeylModule.schurMatrix_mul_dualIsometryMatrix`: equivariance between
  `schurMatrix μ g⁻¹ᵀ` and `schurRep μ' (-(μ.rowLen 0 : ℤ)) g` over every commutative ring `R`.
* `TauCeti.DualWeylModule.exists_dualIsometryMatrix_mul_eq_one`: `dualIsometryMatrix` has a
  two-sided integer inverse.
* `TauCeti.DualWeylModule.exists_dualIsometry_pi`: multi-place dual isometry for a finite family
  of complementary diagrams and row permutations.

## Provenance

Adapted and generalized from `New.GL.exists_star_matrix`, `New.GL.exists_int_duality_matrix`,
`New.GL.IsDualIsometry`, `New.exists_isDualIsometry`, and `New.exists_dual_isometry` in
`src/Lib/GLn/Dual.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision `72fead1`,
and the published theory of duals of irreducible representations of `GL_N` via Jacobi's
complementary-minor identity (Fulton and Harris, *Representation Theory* (1991), §15.5; Jantzen,
*Representations of Algebraic Groups* (2003); Grinberg, *An Introduction to Algebraic
Combinatorics*, Theorem 6.4.48). Here the tensor intertwining uses `Matrix.higherAdjugate` and all
equivariance and evaluation identities hold over every commutative ring `R`.
-/

public section

namespace TauCeti.DualWeylModule

open Matrix Finset ColumnStrictFilling Set.powersetCard

section Basic

variable {N : ℕ} {μ μ' : YoungDiagram}

/-- Complementary column heights imply `μ.colLen 0 ≤ N`. -/
theorem colLen_zero_le_of_compl (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    μ.colLen 0 ≤ N := by
  by_cases h0 : 0 < μ.rowLen 0
  · have := hcol ⟨0, h0⟩
    dsimp only at this
    omega
  · have hbot : μ.colLen 0 = 0 := by
      by_contra hne
      have hmem : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
    omega

private lemma colLen_add_eq_card (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (j : Fin (μ.rowLen 0)) :
    μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = Fintype.card (Fin N) := by
  rw [Fintype.card_fin]
  exact hcol j

/-- The symmetric complementary-column relation obtained by swapping `μ` and `μ'`. -/
theorem compl_colLen_symm (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (j' : Fin (μ'.rowLen 0)) :
    μ.colLen (j'.rev.cast hrow) + μ'.colLen j' = N := by
  have h := hcol (j'.rev.cast hrow)
  simp only [← Fin.cast_rev, Fin.rev_rev, Fin.cast_cast, Fin.cast_eq_self] at h
  omega

/-- The bijection `ColumnStrictFilling N μ ≃ ColumnStrictFilling N μ'` replacing each column `S j`
by its complement in `Fin N`, placed at the reversed column index `j.rev.cast hrow.symm`. -/
noncomputable def complFilling (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    ColumnStrictFilling N μ ≃ ColumnStrictFilling N μ' :=
  ColumnStrictFilling.complEquiv (Fin.revPerm.trans (finCongr hrow.symm)) hcol

/-- `complFilling` is the matched-column complement for column reversal. -/
theorem complFilling_eq_complEquiv (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    complFilling hrow hcol = ColumnStrictFilling.complEquiv
      (Fin.revPerm.trans (finCongr hrow.symm)) hcol := (rfl)

/-- The row set at the reversed column is the complement of the original row set. -/
theorem complFilling_apply_rev (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S : ColumnStrictFilling N μ) (j : Fin (μ.rowLen 0)) :
    complFilling hrow hcol S (j.rev.cast hrow.symm) =
      Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S j) := by
  rw [complFilling_eq_complEquiv hrow hcol]
  exact ColumnStrictFilling.complEquiv_apply_apply (Fin.revPerm.trans (finCongr hrow.symm)) hcol S j

/-- The row set at a target column complements the row set at the reversed source column. -/
@[simp]
theorem complFilling_apply (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S : ColumnStrictFilling N μ) (j' : Fin (μ'.rowLen 0)) :
    complFilling hrow hcol S j' =
      Set.powersetCard.compl
        (by rw [Fintype.card_fin, Nat.add_comm]; exact compl_colLen_symm hrow hcol j')
        (S (j'.rev.cast hrow)) := by
  refine SetLike.ext fun x ↦ ?_
  rw [complFilling_eq_complEquiv hrow hcol, ColumnStrictFilling.mem_complEquiv_apply_iff
    (Fin.revPerm.trans (finCongr hrow.symm)) hcol, Set.powersetCard.mem_compl]
  have hj : (Fin.revPerm.trans (finCongr hrow.symm)).symm j' = j'.rev.cast hrow := by
    simp only [Equiv.symm_trans_apply, finCongr_symm_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.cast_rev]
  exact Iff.of_eq (congrArg (fun k ↦ x ∉ S k) hj)

/-- The inverse of `complFilling hrow hcol` is `complFilling` for the swapped diagrams. -/
@[simp]
theorem complFilling_symm (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    (complFilling hrow hcol).symm = complFilling hrow.symm (compl_colLen_symm hrow hcol) := by
  have he : (Fin.revPerm.trans (finCongr hrow.symm)).symm =
      Fin.revPerm.trans (finCongr hrow) := by
    ext j'
    simp only [Equiv.symm_trans_apply, Equiv.trans_apply, finCongr_symm_apply, finCongr_apply,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.cast_rev]
  rw [complFilling_eq_complEquiv hrow hcol,
    ColumnStrictFilling.complEquiv_symm (Fin.revPerm.trans (finCongr hrow.symm)) hcol,
    complFilling_eq_complEquiv hrow.symm (compl_colLen_symm hrow hcol)]
  congr 1

private theorem prod_col_rev (hrow : μ'.rowLen 0 = μ.rowLen 0) {M : Type*} [CommMonoid M]
    (f : Fin (μ'.rowLen 0) → M) :
    ∏ j' : Fin (μ'.rowLen 0), f j' = ∏ j : Fin (μ.rowLen 0), f (j.rev.cast hrow.symm) :=
  (Fintype.prod_equiv (Fin.revPerm.trans (finCongr hrow.symm))
    (fun j ↦ f (j.rev.cast hrow.symm)) f fun _ ↦ rfl).symm

private noncomputable def dualTensorSign (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S : ColumnStrictFilling N μ) : ℤˣ :=
  ∏ j : Fin (μ.rowLen 0),
    Set.powersetCard.sign (S j) *
      Set.powersetCard.sign (topBlock (hcol j)) *
      (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign

private theorem dualTensorSign_mul (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S S' : ColumnStrictFilling N μ) :
    dualTensorSign hrow hcol S * dualTensorSign hrow hcol S' = S.sign * S'.sign := by
  simp only [dualTensorSign, ColumnStrictFilling.sign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [mul_mul_mul_comm, Int.units_mul_self, mul_one]

private noncomputable def dualTensorNormalization (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) : ℤˣ :=
  ∏ j : Fin (μ.rowLen 0), Set.powersetCard.sign (topBlock (hcol j)) *
    (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign

private theorem dualTensorSign_eq_normalization_mul_sign (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S : ColumnStrictFilling N μ) :
    dualTensorSign hrow hcol S = dualTensorNormalization hrow hcol * S.sign := by
  simp only [dualTensorSign, dualTensorNormalization, ColumnStrictFilling.sign_eq_prod,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ mul_rotate _ _ _

/-- The transpose of the signed tensor complement for column reversal, normalized by the
product of the top-block shuffle signs and the within-column reversal signs. -/
noncomputable def dualTensorMatrix (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    Matrix (ColumnStrictFilling N μ) (ColumnStrictFilling N μ') ℤ :=
  (dualTensorNormalization hrow hcol : ℤ) •
    (tensorComplement (Fin.revPerm.trans (finCongr hrow.symm)) hcol)ᵀ

/-- The entry at complementary fillings is the normalized shuffle sign; other entries vanish. -/
theorem dualTensorMatrix_apply (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S : ColumnStrictFilling N μ) (T : ColumnStrictFilling N μ') :
    dualTensorMatrix hrow hcol S T =
      if complFilling hrow hcol S = T then
        ((∏ j : Fin (μ.rowLen 0),
          Set.powersetCard.sign (S j) *
            Set.powersetCard.sign (topBlock (hcol j)) *
            (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign : ℤˣ) : ℤ)
      else 0 := by
  classical
  rw [dualTensorMatrix, Matrix.smul_apply, Matrix.transpose_apply,
    tensorComplement_apply (R := ℤ) (Fin.revPerm.trans (finCongr hrow.symm)) hcol T S]
  rw [← complFilling_eq_complEquiv hrow hcol, smul_eq_mul]
  split_ifs
  · rw [Int.cast_id, ← Units.val_mul, ← dualTensorSign_eq_normalization_mul_sign, dualTensorSign]
  · exact mul_zero _

private theorem dualTensorMatrix_map {R : Type*} [CommRing R] (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    (dualTensorMatrix hrow hcol).map (Int.castRingHom R) =
      Matrix.diagonal (fun S ↦ ((dualTensorSign hrow hcol S : ℤ) : R)) *
        (complFilling hrow hcol).toPEquiv.toMatrix := by
  classical
  ext S T
  simp only [Matrix.map_apply, dualTensorMatrix_apply, Matrix.diagonal_mul, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  split_ifs <;> simp [dualTensorSign]

/-- `dualTensorMatrix` has orthonormal columns: `Pᵀ * P = 1`. -/
theorem transpose_mul_dualTensorMatrix (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    (dualTensorMatrix hrow hcol)ᵀ * dualTensorMatrix hrow hcol = 1 := by
  classical
  rw [dualTensorMatrix, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Int.units_coe_mul_self, one_smul]
  exact tensorComplement_mul_transpose_tensorComplement (Fin.revPerm.trans (finCongr hrow.symm))
    hcol

/-- `dualTensorMatrix` has orthonormal rows: `P * Pᵀ = 1`. -/
theorem dualTensorMatrix_mul_transpose (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    dualTensorMatrix hrow hcol * (dualTensorMatrix hrow hcol)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (complFilling hrow hcol)).mpr
    (transpose_mul_dualTensorMatrix hrow hcol)

/-- **Tensor intertwining for `dualTensorMatrix`:** over every commutative ring `R` and every
invertible `N × N` matrix `g`, `P * Λ_{μ'}(g) = det(g)^D • (Λ_μ(g⁻¹ᵀ) * P)`. -/
theorem dualTensorMatrix_mul_tensorCompound {R : Type*} [CommRing R]
    (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    {g : Matrix (Fin N) (Fin N) R} (hg : IsUnit g.det) :
    (dualTensorMatrix hrow hcol).map (Int.castRingHom R) * tensorCompound μ' g =
      g.det ^ (μ.rowLen 0) •
        (tensorCompound μ g⁻¹ᵀ * (dualTensorMatrix hrow hcol).map (Int.castRingHom R)) := by
  classical
  rw [dualTensorMatrix_map, Matrix.mul_assoc, PEquiv.toMatrix_toPEquiv_mul, ← Matrix.mul_assoc,
    PEquiv.mul_toMatrix_toPEquiv]
  ext S T'
  obtain ⟨S', rfl⟩ := (complFilling hrow hcol).surjective T'
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.submatrix_apply,
    id_eq, Equiv.symm_apply_apply, smul_eq_mul]
  let X := tensorCompound μ' g (complFilling hrow hcol S) (complFilling hrow hcol S')
  have hmul : ((dualTensorSign hrow hcol S : ℤ) : R) *
      ((dualTensorSign hrow hcol S' : ℤ) : R) * X =
      g.det ^ μ.rowLen 0 * tensorCompound μ g⁻¹ᵀ S S' := by
    rw [← Int.cast_mul, ← Units.val_mul, dualTensorSign_mul, Units.val_mul, Int.cast_mul]
    exact sign_mul_tensorCompound_complEquiv_apply (Fin.revPerm.trans (finCongr hrow.symm))
      hcol g g⁻¹ᵀ (by rw [Matrix.transpose_transpose, Matrix.mul_nonsing_inv _ hg]) S S'
  have hu2 : ((dualTensorSign hrow hcol S' : ℤ) : R) ^ 2 = 1 :=
    Int.cast_units_sq (dualTensorSign hrow hcol S')
  linear_combination ((dualTensorSign hrow hcol S' : ℤ) : R) * hmul -
    ((dualTensorSign hrow hcol S : ℤ) : R) * X * hu2

/-- **Tensor-level evaluation compatibility:** for every commutative ring `R` and every invertible
`N × N` matrix `y`, `dualTensorMatrix` sends `ι_{μ'} *ᵥ ev_y` to `det(y)^D` times
`ι_μ *ᵥ ev_{y⁻¹ᵀ * rev}`. -/
theorem dualTensorMatrix_mulVec_tensorEmbedding_evalVector {R : Type*} [CommRing R]
    (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    {y : Matrix (Fin N) (Fin N) R} (hy : IsUnit y.det) :
    (dualTensorMatrix hrow hcol).map (Int.castRingHom R) *ᵥ
        (tensorEmbedding R N μ' *ᵥ
          evalVector μ' (colLen_zero_le_of_compl hrow.symm (compl_colLen_symm hrow hcol)) y) =
      y.det ^ (μ.rowLen 0) •
        (tensorEmbedding R N μ *ᵥ
          evalVector μ (colLen_zero_le_of_compl hrow hcol)
            (y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix)) := by
  classical
  have hμ := colLen_zero_le_of_compl hrow hcol
  have hμ' := colLen_zero_le_of_compl hrow.symm (compl_colLen_symm hrow hcol)
  ext S
  rw [dualTensorMatrix_map, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    PEquiv.toMatrix_toPEquiv_mulVec]
  simp only [Function.comp_apply, dualTensorSign, Pi.smul_apply, smul_eq_mul,
    tensorEmbedding_mulVec_evalVector_apply, eval_bideterminant_filling]
  rw [prod_col_rev hrow]
  have hpow : y.det ^ (μ.rowLen 0) = ∏ _j : Fin (μ.rowLen 0), y.det := by simp
  rw [Units.coe_prod, Int.cast_prod, hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hL : (y.submatrix (Set.powersetCard.ofFinEmbEquiv.symm
        (complFilling hrow hcol S (j.rev.cast hrow.symm)))
      (Fin.castLE ((μ'.colLen_anti 0 (j.rev.cast hrow.symm) (Nat.zero_le _)).trans hμ'))).det =
      y.compound (μ'.colLen (j.rev.cast hrow.symm))
        (Set.powersetCard.compl (colLen_add_eq_card hrow hcol j) (S j))
        (Set.powersetCard.compl (colLen_add_eq_card hrow hcol j) (topBlock (hcol j))) := by
    rw [← ofFinEmbEquiv_castLE_eq_compl_topBlock (hcol j), ← complFilling_apply_rev hrow hcol S j,
      Matrix.compound_apply, Equiv.symm_apply_apply]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    simp only [Matrix.submatrix_apply, Fin.castLEOrderEmb_apply]
  have hR : ((y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix).submatrix
        (Set.powersetCard.ofFinEmbEquiv.symm (S j))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det =
      (((Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign : ℤ) : R) *
        y⁻¹ᵀ.compound (μ.colLen j) (S j) (topBlock (hcol j)) := by
    rw [← Matrix.compound_mul_revPerm_eq_sign_mul_topBlock (hcol j), Matrix.compound_apply,
      Equiv.symm_apply_apply]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    simp only [Matrix.submatrix_apply, Fin.castLEOrderEmb_apply]
  rw [hL, hR]
  have hjac := Matrix.compound_compl_eq_det_mul_compound_inv_transpose
    (colLen_add_eq_card hrow hcol j) hy (S j) (topBlock (hcol j))
  simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul] at hjac ⊢
  set C : R := y.compound (μ'.colLen (j.rev.cast hrow.symm))
    (Set.powersetCard.compl (colLen_add_eq_card hrow hcol j) (S j))
    (Set.powersetCard.compl (colLen_add_eq_card hrow hcol j) (topBlock (hcol j)))
  calc ((Set.powersetCard.sign (S j) : ℤ) : R) *
        ((Set.powersetCard.sign (topBlock (hcol j)) : ℤ) : R) *
        (((Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign : ℤ) : R) * C
      = (((Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign : ℤ) : R) *
          (((Set.powersetCard.sign (S j) : ℤ) : R) *
            ((Set.powersetCard.sign (topBlock (hcol j)) : ℤ) : R) * C) := by ring
    _ = y.det * ((((Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign : ℤ) : R) *
          y⁻¹ᵀ.compound (μ.colLen j) (S j) (topBlock (hcol j))) := by rw [hjac]; ring

/-- The integral dual isometry matrix from `BoundedSSYT N μ'` to `BoundedSSYT N μ`, defined as the
SSYT-row restriction of `dualTensorMatrix hrow hcol * tensorEmbedding ℤ N μ'`. -/
noncomputable def dualIsometryMatrix (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    Matrix (BoundedSSYT N μ) (BoundedSSYT N μ') ℤ :=
  (dualTensorMatrix hrow hcol * tensorEmbedding ℤ N μ').submatrix ofBoundedSSYT id

/-- Defining equation of `dualIsometryMatrix`. -/
theorem dualIsometryMatrix_def (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    dualIsometryMatrix hrow hcol =
      (dualTensorMatrix hrow hcol * tensorEmbedding ℤ N μ').submatrix ofBoundedSSYT id :=
  (rfl)

private theorem span_range_evalVector_det_ne_zero (hμ : μ.colLen 0 ≤ N) :
    Submodule.span ℚ (Set.range fun x :
        {x ∈ Set.pi Set.univ (fun _ : Fin N × Fin N ↦ (Set.univ : Set ℚ)) |
          MvPolynomial.eval x (Matrix.mvPolynomialX (Fin N) (Fin N) ℚ).det ≠ 0} ↦
        evalVector μ hμ (Matrix.of fun a b ↦ x.val (a, b))) = ⊤ :=
  span_range_evalVector_eq_top (K := ℚ) (N := N) (n := N) μ hμ
    (s := fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ) (Matrix.det_mvPolynomialX_ne_zero (Fin N) ℚ)

/-- `dualIsometryMatrix` is the restriction of `dualTensorMatrix` along `tensorEmbedding`:
`ι_μ * J = P * ι_{μ'}`. -/
theorem tensorEmbedding_mul_dualIsometryMatrix (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    tensorEmbedding ℤ N μ * dualIsometryMatrix hrow hcol =
      dualTensorMatrix hrow hcol * tensorEmbedding ℤ N μ' := by
  classical
  have hμ := colLen_zero_le_of_compl hrow hcol
  have hμ' := colLen_zero_le_of_compl hrow.symm (compl_colLen_symm hrow hcol)
  -- 1. Check the identity over `ℚ` on evaluation vectors of invertible matrices.
  have hQ : tensorEmbedding ℚ N μ * (dualIsometryMatrix hrow hcol).map (Int.castRingHom ℚ) =
      (dualTensorMatrix hrow hcol).map (Int.castRingHom ℚ) * tensorEmbedding ℚ N μ' := by
    refine Matrix.mulVecLin_injective
      (LinearMap.ext_on_range (span_range_evalVector_det_ne_zero hμ') fun x ↦ ?_)
    have hy : IsUnit (Matrix.of fun a b ↦ x.val (a, b)).det := by
      refine isUnit_iff_ne_zero.mpr ?_
      rw [← Matrix.eval_det_mvPolynomialX]
      exact x.property.right
    simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    have hJQ : (dualIsometryMatrix hrow hcol).map (Int.castRingHom ℚ) =
        ((dualTensorMatrix hrow hcol).map (Int.castRingHom ℚ) *
          tensorEmbedding ℚ N μ').submatrix ofBoundedSSYT id := by
      rw [dualIsometryMatrix_def, ← Matrix.submatrix_map, Matrix.map_mul, tensorEmbedding_map]
    have h1 := Matrix.submatrix_mulVec_equiv
      ((dualTensorMatrix hrow hcol).map (Int.castRingHom ℚ) * tensorEmbedding ℚ N μ')
      (evalVector μ' hμ' (Matrix.of fun a b ↦ x.val (a, b))) ofBoundedSSYT (Equiv.refl _)
    simp only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id, ← Matrix.mulVec_mulVec] at h1
    rw [hJQ, h1, dualTensorMatrix_mulVec_tensorEmbedding_evalVector hrow hcol hy]
    have hrec := Matrix.submatrix_mulVec_equiv (tensorEmbedding ℚ N μ)
      (evalVector μ hμ ((Matrix.of fun a b ↦ x.val (a, b))⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix))
      ofBoundedSSYT (Equiv.refl _)
    simp only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id,
      submatrix_tensorEmbedding_ofBoundedSSYT, Matrix.one_mulVec] at hrec
    have hcomp : ∀ (c : ℚ) (v : ColumnStrictFilling N μ → ℚ),
        (c • v) ∘ ofBoundedSSYT = c • (v ∘ ofBoundedSSYT) := fun _ _ ↦ by funext _; simp
    rw [hcomp, Matrix.mulVec_smul, ← hrec]
  -- 2. Descend from `ℚ` to `ℤ` via `Int.cast_injective`.
  ext S U
  apply Int.cast_injective (α := ℚ)
  have h := congrFun (congrFun hQ S) U
  rw [← tensorEmbedding_map (Int.castRingHom ℚ) (N := N) (μ := μ),
    ← tensorEmbedding_map (Int.castRingHom ℚ) (N := N) (μ := μ'),
    ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, Matrix.map_apply] at h
  simpa using h

/-- Base change of `tensorEmbedding_mul_dualIsometryMatrix` to every commutative ring `R`. -/
theorem tensorEmbedding_mul_dualIsometryMatrix_map {R : Type*} [CommRing R]
    (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    tensorEmbedding R N μ * (dualIsometryMatrix hrow hcol).map (Int.castRingHom R) =
      (dualTensorMatrix hrow hcol).map (Int.castRingHom R) * tensorEmbedding R N μ' := by
  have hR := congrArg (Matrix.map · (Int.castRingHom R))
    (tensorEmbedding_mul_dualIsometryMatrix hrow hcol)
  simpa only [Matrix.map_mul, tensorEmbedding_map] using hR

/-- **Gram isometry:** `Jᵀ * G_μ * J = G_{μ'}` over `ℤ`. -/
theorem dualIsometryMatrix_transpose_mul_gramMatrix_mul (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    (dualIsometryMatrix hrow hcol)ᵀ * gramMatrix ℤ N μ * dualIsometryMatrix hrow hcol =
      gramMatrix ℤ N μ' := by
  calc (dualIsometryMatrix hrow hcol)ᵀ * gramMatrix ℤ N μ * dualIsometryMatrix hrow hcol
      = (tensorEmbedding ℤ N μ * dualIsometryMatrix hrow hcol)ᵀ *
          (tensorEmbedding ℤ N μ * dualIsometryMatrix hrow hcol) := by
          rw [gramMatrix_def]; simp [Matrix.mul_assoc]
    _ = (tensorEmbedding ℤ N μ')ᵀ *
          ((dualTensorMatrix hrow hcol)ᵀ * dualTensorMatrix hrow hcol) *
          tensorEmbedding ℤ N μ' := by
          rw [tensorEmbedding_mul_dualIsometryMatrix]; simp [Matrix.mul_assoc]
    _ = gramMatrix ℤ N μ' := by
          rw [transpose_mul_dualTensorMatrix, Matrix.mul_one, gramMatrix_def]

/-- **Evaluation compatibility:** over every commutative ring `R` and every invertible `N × N`
matrix `y`, `J *ᵥ ev_y = det(y)^D • ev_{y⁻¹ᵀ * rev}`. -/
theorem dualIsometryMatrix_mulVec_evalVector {R : Type*} [CommRing R]
    (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    {y : Matrix (Fin N) (Fin N) R} (hy : IsUnit y.det) :
    (dualIsometryMatrix hrow hcol).map (Int.castRingHom R) *ᵥ
        evalVector μ' (colLen_zero_le_of_compl hrow.symm (compl_colLen_symm hrow hcol)) y =
      y.det ^ (μ.rowLen 0) •
        evalVector μ (colLen_zero_le_of_compl hrow hcol)
          (y⁻¹ᵀ * Fin.revPerm.toPEquiv.toMatrix) := by
  apply tensorEmbedding_mulVec_injective (R := R) (N := N) (μ := μ)
  rw [Matrix.mulVec_mulVec, tensorEmbedding_mul_dualIsometryMatrix_map, ← Matrix.mulVec_mulVec,
    dualTensorMatrix_mulVec_tensorEmbedding_evalVector hrow hcol hy, Matrix.mulVec_smul]

/-- **Equivariance:** over every commutative ring `R` and every `g : GL (Fin N) R`,
`S_μ(g⁻¹ᵀ) * J = J * schurRep μ' (-D) g`. -/
theorem schurMatrix_mul_dualIsometryMatrix {R : Type*} [CommRing R]
    [DecidableEq (BoundedSSYT N μ')]
    (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (g : GL (Fin N) R) :
    schurMatrix μ (g⁻¹.valᵀ) * (dualIsometryMatrix hrow hcol).map (Int.castRingHom R) =
      (dualIsometryMatrix hrow hcol).map (Int.castRingHom R) *
        (schurRep μ' (-(μ.rowLen 0 : ℤ)) g : Matrix _ _ R) := by
  apply tensorEmbedding_mul_left_cancel (R := R) (N := N) (μ := μ)
  have hR := tensorEmbedding_mul_dualIsometryMatrix_map (R := R) hrow hcol
  have hdet : IsUnit (g.val : Matrix (Fin N) (Fin N) R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hinv : (g.val : Matrix (Fin N) (Fin N) R)⁻¹ = g⁻¹.val :=
    Matrix.inv_eq_right_inv (by simp)
  have hinter := dualTensorMatrix_mul_tensorCompound (R := R) hrow hcol hdet
  rw [hinv] at hinter
  have hunit : ((GeneralLinearGroup.det g ^ (-(μ.rowLen 0 : ℤ)) : Rˣ) : R) *
      (g.val : Matrix (Fin N) (Fin N) R).det ^ (μ.rowLen 0) = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, ← GeneralLinearGroup.val_det_apply,
      ← Units.val_pow_eq_pow_val, Units.inv_mul]
  calc tensorEmbedding R N μ *
        (schurMatrix μ g⁻¹.valᵀ * (dualIsometryMatrix hrow hcol).map (Int.castRingHom R))
      = tensorCompound μ g⁻¹.valᵀ *
          (dualTensorMatrix hrow hcol).map (Int.castRingHom R) * tensorEmbedding R N μ' := by
          rw [← Matrix.mul_assoc, tensorEmbedding_mul_schurMatrix, Matrix.mul_assoc, hR,
            Matrix.mul_assoc]
    _ = ((GeneralLinearGroup.det g ^ (-(μ.rowLen 0 : ℤ)) : Rˣ) : R) •
          ((dualTensorMatrix hrow hcol).map (Int.castRingHom R) * tensorCompound μ' g.val *
            tensorEmbedding R N μ') := by
          rw [hinter, Matrix.smul_mul, smul_smul, hunit, one_smul]
    _ = tensorEmbedding R N μ *
          ((dualIsometryMatrix hrow hcol).map (Int.castRingHom R) *
            (schurRep μ' (-(μ.rowLen 0 : ℤ)) g : Matrix _ _ R)) := by
          rw [coe_schurRep_apply, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc,
            ← tensorEmbedding_mul_schurMatrix, ← Matrix.mul_assoc, ← hR, Matrix.mul_assoc]

private noncomputable def dualTensorTransposeSign (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) : ℤˣ :=
  ∏ j : Fin (μ.rowLen 0),
    ((-1 : ℤˣ) ^ (μ.colLen j * μ'.colLen (j.rev.cast hrow.symm))) *
      Set.powersetCard.sign (topBlock (hcol j)) *
      (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign *
      Set.powersetCard.sign (topBlock (compl_colLen_symm hrow hcol (j.rev.cast hrow.symm))) *
      (Fin.revPerm : Equiv.Perm (Fin (μ'.colLen (j.rev.cast hrow.symm)))).sign

private theorem dualTensorSign_eq_mul_compl (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S₀ : ColumnStrictFilling N μ) :
    dualTensorSign hrow hcol S₀ =
      dualTensorTransposeSign hrow hcol *
        dualTensorSign hrow.symm (compl_colLen_symm hrow hcol) (complFilling hrow hcol S₀) := by
  have hcol' := compl_colLen_symm hrow hcol
  rw [dualTensorSign, dualTensorSign, dualTensorTransposeSign, prod_col_rev hrow]
  simp only [complFilling_apply_rev, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsc := Set.powersetCard.sign_mul_sign_compl (colLen_add_eq_card hrow hcol j) (S₀ j)
  have hpow : ((-1 : ℤˣ) ^ (μ.colLen j * μ'.colLen (j.rev.cast hrow.symm))) *
      Set.powersetCard.sign (Set.powersetCard.compl (colLen_add_eq_card hrow hcol j) (S₀ j)) =
      Set.powersetCard.sign (S₀ j) := by
    rw [← hsc, mul_assoc, Int.units_mul_self, mul_one]
  rw [← hpow, mul_mul_mul_comm _ (Fin.revPerm.sign), Int.units_mul_self, mul_one,
    mul_mul_mul_comm _ (Set.powersetCard.sign (topBlock (hcol' _))), Int.units_mul_self, mul_one]
  ac_rfl

private theorem exists_dualTensorMatrix_transpose_eq_smul (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    ∃ c : ℤˣ, (dualTensorMatrix hrow hcol)ᵀ =
      (c : ℤ) • dualTensorMatrix hrow.symm (compl_colLen_symm hrow hcol) := by
  classical
  have hcol' := compl_colLen_symm hrow hcol
  refine ⟨dualTensorTransposeSign hrow hcol, ?_⟩
  ext T S
  obtain ⟨S₀, rfl⟩ := (complFilling hrow hcol).surjective T
  have hinv : complFilling hrow.symm hcol' (complFilling hrow hcol S₀) = S₀ := by
    rw [← complFilling_symm hrow hcol, Equiv.symm_apply_apply]
  by_cases hS : S₀ = S
  · subst hS
    simp only [Matrix.transpose_apply, Matrix.smul_apply, dualTensorMatrix_apply,
      hinv, ↓reduceIte, smul_eq_mul, ← Units.val_mul]
    exact congrArg Units.val (dualTensorSign_eq_mul_compl hrow hcol S₀)
  · simp [Matrix.transpose_apply, dualTensorMatrix_apply, hinv, hS,
      (complFilling hrow hcol).injective.ne (Ne.symm hS)]

/-- **Unimodularity:** `dualIsometryMatrix hrow hcol` admits a two-sided integer inverse. -/
theorem exists_dualIsometryMatrix_mul_eq_one [DecidableEq (BoundedSSYT N μ)]
    [DecidableEq (BoundedSSYT N μ')] (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    ∃ K : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) ℤ,
      dualIsometryMatrix hrow hcol * K = 1 ∧ K * dualIsometryMatrix hrow hcol = 1 := by
  obtain ⟨c, hPT⟩ := exists_dualTensorMatrix_transpose_eq_smul hrow hcol
  let K : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) ℤ :=
    (c : ℤ) • dualIsometryMatrix hrow.symm (compl_colLen_symm hrow hcol)
  have hK : tensorEmbedding ℤ N μ' * K =
      (dualTensorMatrix hrow hcol)ᵀ * tensorEmbedding ℤ N μ := by
    rw [Matrix.mul_smul, tensorEmbedding_mul_dualIsometryMatrix, hPT, Matrix.smul_mul]
  refine ⟨K, tensorEmbedding_mul_left_cancel ?_, tensorEmbedding_mul_left_cancel ?_⟩
  · rw [← Matrix.mul_assoc, tensorEmbedding_mul_dualIsometryMatrix, Matrix.mul_assoc, hK,
      ← Matrix.mul_assoc, dualTensorMatrix_mul_transpose, Matrix.one_mul, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, hK, Matrix.mul_assoc, tensorEmbedding_mul_dualIsometryMatrix,
      ← Matrix.mul_assoc, transpose_mul_dualTensorMatrix, Matrix.one_mul, Matrix.mul_one]

private theorem dualIsometryMatrix_mulVec_evalVector_perm {R : Type*} [CommRing R]
    (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (p : Equiv.Perm (Fin N)) :
    (((p.sign ^ (μ.rowLen 0) : ℤˣ) : ℤ) • dualIsometryMatrix hrow hcol).map (Int.castRingHom R) *ᵥ
        evalVector μ' (colLen_zero_le_of_compl hrow.symm (compl_colLen_symm hrow hcol))
          p.toPEquiv.toMatrix =
      evalVector μ (colLen_zero_le_of_compl hrow hcol)
        (p.trans Fin.revPerm).toPEquiv.toMatrix := by
  have hdet : (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R).det = (p.sign : R) :=
    Matrix.det_permutation p
  have hunit : IsUnit (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R).det := by
    rw [hdet]; exact (Units.map (Int.castRingHom R).toMonoidHom p.sign).isUnit
  have hinvT : (p.permMatrix R)⁻¹ᵀ = p.permMatrix R := by
    have horth : p.permMatrix R * (p.permMatrix R)ᵀ = 1 := by
      simp [← Matrix.permMatrix_mul]
    rw [Matrix.inv_eq_right_inv horth, Matrix.transpose_transpose]
  have hmul : p.permMatrix R * Fin.revPerm.permMatrix R =
      (p.trans Fin.revPerm).toPEquiv.toMatrix := by
    rw [← Matrix.permMatrix_mul, Equiv.Perm.mul_def]
  have hev := dualIsometryMatrix_mulVec_evalVector (R := R) hrow hcol hunit
  rw [hinvT, hmul, hdet] at hev
  rw [Matrix.map_smul' _ _ _ (map_mul (Int.castRingHom R)), Matrix.smul_mulVec, hev, smul_smul]
  have h1 : (((p.sign ^ (μ.rowLen 0) : ℤˣ) : ℤ) : R) * ((p.sign : R) ^ (μ.rowLen 0)) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Int.cast_pow] using
      Int.cast_units_mul_self (R := R) (p.sign ^ (μ.rowLen 0))
  rw [Int.coe_castRingHom, h1, one_smul]

end Basic

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ μ' : Φ → YoungDiagram}

/-- **Multi-place dual isometry:** for a finite family of complementary Young diagrams `μ τ`, `μ' τ`
and row permutations `p τ : Equiv.Perm (Fin (N τ))`, there is a unimodular integer matrix `J`
that is an isometry for the product Gram matrix, maps the product evaluation vector at `p` to
that at `fun τ ↦ (p τ).trans Fin.revPerm`, and intertwines `g ↦ S_μ(g⁻¹ᵀ)` with
`g ↦ schurRep μ' (-D) g` over every commutative ring `R`. -/
theorem exists_dualIsometry_pi [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ' τ))]
    (hrow : ∀ τ, (μ' τ).rowLen 0 = (μ τ).rowLen 0)
    (hcol : ∀ τ (j : Fin ((μ τ).rowLen 0)),
      (μ' τ).colLen (j.rev.cast (hrow τ).symm) + (μ τ).colLen j = N τ)
    (p : ∀ τ, Equiv.Perm (Fin (N τ))) :
    ∃ J : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ' τ)) ℤ,
      (∃ K : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℤ,
        J * K = 1 ∧ K * J = 1) ∧
      Jᵀ * prodGramMatrix ℤ N μ * J = prodGramMatrix ℤ N μ' ∧
      (∀ (R : Type*) [CommRing R],
        J.map (Int.castRingHom R) *ᵥ
            prodEvalVector μ'
              (fun τ ↦ colLen_zero_le_of_compl (hrow τ).symm (compl_colLen_symm (hrow τ) (hcol τ)))
              (fun τ ↦ (p τ).toPEquiv.toMatrix) =
          prodEvalVector μ (fun τ ↦ colLen_zero_le_of_compl (hrow τ) (hcol τ))
            (fun τ ↦ ((p τ).trans Fin.revPerm).toPEquiv.toMatrix)) ∧
      (∀ (R : Type*) [CommRing R] (g : ∀ τ, GL (Fin (N τ)) R),
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)⁻¹.valᵀ) * J.map (Int.castRingHom R) =
          J.map (Int.castRingHom R) *
            kroneckerPi (fun τ ↦
              (schurRep (μ' τ) (-((μ τ).rowLen 0 : ℤ)) (g τ) : Matrix _ _ R))) := by
  let s (τ : Φ) : ℤˣ := (p τ).sign ^ ((μ τ).rowLen 0)
  let J₁ (τ : Φ) : Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ' τ)) ℤ :=
    (s τ : ℤ) • dualIsometryMatrix (hrow τ) (hcol τ)
  refine ⟨kroneckerPi J₁, ?_, ?_, ?_, ?_⟩
  · choose K₁ hJK₁ hKJ₁ using fun τ ↦ exists_dualIsometryMatrix_mul_eq_one (hrow τ) (hcol τ)
    refine ⟨kroneckerPi (fun τ ↦ (s τ : ℤ) • K₁ τ), ?_, ?_⟩
    · rw [← kroneckerPi_mul, ← kroneckerPi_one]
      congr 1; funext τ
      simp only [J₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.units_coe_mul_self,
        one_smul, hJK₁ τ]
    · rw [← kroneckerPi_mul, ← kroneckerPi_one]
      congr 1; funext τ
      simp only [J₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.units_coe_mul_self,
        one_smul, hKJ₁ τ]
  · simp only [prodGramMatrix_def]
    rw [transpose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
    congr 1; funext τ
    simp only [J₁, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Int.units_coe_mul_self, one_smul, dualIsometryMatrix_transpose_mul_gramMatrix_mul]
  · intro R _
    simp only [prodEvalVector_def]
    rw [map_kroneckerPi, kroneckerPi_mulVec_prod]
    funext U
    exact Finset.prod_congr rfl fun τ _ ↦
      congrFun (dualIsometryMatrix_mulVec_evalVector_perm (R := R) (hrow τ) (hcol τ) (p τ)) (U τ)
  · intro R _ g
    rw [map_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
    congr 1; funext τ
    rw [Matrix.map_smul' _ _ _ (map_mul (Int.castRingHom R)), Matrix.mul_smul, Matrix.smul_mul,
      schurMatrix_mul_dualIsometryMatrix]

end MultiPlace

end TauCeti.DualWeylModule
