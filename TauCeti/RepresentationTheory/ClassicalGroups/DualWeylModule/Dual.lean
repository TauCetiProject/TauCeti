/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.PEquiv
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.Order.Hom.PowersetCard
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Matrix.Compound

/-!
# Duality of dual Weyl modules by complementary minors

Given two Young diagrams `μ` and `μ'` with the same number of columns `D = μ.rowLen 0 = μ'.rowLen 0`
whose column heights are complementary in `N` (that is,
`μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N` for every column `j : Fin (μ.rowLen 0)`),
replacing each column of a column-strict filling of `μ` in `N` letters by its complement in `Fin N`
defines a bijection `TauCeti.DualWeylModule.complFilling` between `ColumnStrictFilling N μ` and
`ColumnStrictFilling N μ'`.

Multiplying this bijection by the product of column shuffle signs yields an orthogonal integer
matrix `TauCeti.DualWeylModule.dualTensorMatrix` on basis tensors. By the higher-adjugate Cramer
rule (`Matrix.compound_mul_higherAdjugate`), `dualTensorMatrix` intertwines the tensor action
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

* `TauCeti.DualWeylModule.colLen_zero_le_of_compl` and
  `TauCeti.DualWeylModule.compl_colLen_symm`: column-height bound and symmetry of the
  complementary-column relation.
* `TauCeti.DualWeylModule.transpose_mul_dualTensorMatrix` and
  `TauCeti.DualWeylModule.dualTensorMatrix_mul_transpose`: `dualTensorMatrix` is orthogonal.
* `TauCeti.DualWeylModule.dualTensorMatrix_mul_tensorCompound`: `dualTensorMatrix` intertwines
  `tensorCompound μ' g` with `g.det ^ (μ.rowLen 0) • tensorCompound μ g⁻¹ᵀ`.
* `TauCeti.DualWeylModule.dualTensorMatrix_mulVec_tensorEmbedding_evalVector`: tensor-level
  evaluation compatibility for invertible `N × N` matrices.
* `TauCeti.DualWeylModule.dualIsometryMatrix_def` and
  `TauCeti.DualWeylModule.tensorEmbedding_mul_dualIsometryMatrix`: defining equation and
  intertwining `tensorEmbedding ℤ N μ * dualIsometryMatrix hrow hcol =
    dualTensorMatrix hrow hcol * tensorEmbedding ℤ N μ'`.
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

/-- The symmetric complementary-column relation obtained by swapping `μ` and `μ'`. -/
theorem compl_colLen_symm (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (j' : Fin (μ'.rowLen 0)) :
    μ.colLen (j'.rev.cast hrow) + μ'.colLen j' = N := by
  have h := hcol (j'.rev.cast hrow)
  have hidx : (j'.rev.cast hrow).rev.cast hrow.symm = j' := by
    ext; simp only [Fin.val_cast, Fin.val_rev, hrow]; omega
  rw [hidx] at h
  omega

/-- The bijection `ColumnStrictFilling N μ ≃ ColumnStrictFilling N μ'` replacing each column `S j`
by its complement in `Fin N`, placed at the reversed column index `j.rev.cast hrow.symm`. -/
noncomputable def complFilling (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    ColumnStrictFilling N μ ≃ ColumnStrictFilling N μ' where
  toFun S j' :=
    Set.powersetCard.compl (by rw [Fintype.card_fin]; have := compl_colLen_symm hrow hcol j'; omega)
      (S (j'.rev.cast hrow))
  invFun T j :=
    Set.powersetCard.compl (by rw [Fintype.card_fin]; have := hcol j; omega)
      (T (j.rev.cast hrow.symm))
  left_inv S := by
    funext j
    have hidx : (j.rev.cast hrow.symm).rev.cast hrow = j := by
      ext; simp only [Fin.val_cast, Fin.val_rev, hrow]; omega
    ext x
    simp only [Set.powersetCard.compl, Equiv.coe_fn_mk, Finset.mem_compl, not_not]
    exact Iff.of_eq (congrArg (fun k : Fin (μ.rowLen 0) ↦ x ∈ (S k : Finset (Fin N))) hidx)
  right_inv T := by
    funext j'
    have hidx : (j'.rev.cast hrow).rev.cast hrow.symm = j' := by
      ext; simp only [Fin.val_cast, Fin.val_rev, hrow]; omega
    ext x
    simp only [Set.powersetCard.compl, Equiv.coe_fn_mk, Finset.mem_compl, not_not]
    exact Iff.of_eq (congrArg (fun k : Fin (μ'.rowLen 0) ↦ x ∈ (T k : Finset (Fin N))) hidx)

theorem complFilling_apply (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S : ColumnStrictFilling N μ) (j : Fin (μ.rowLen 0)) :
    complFilling hrow hcol S (j.rev.cast hrow.symm) =
      Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S j) := by
  have hidx : (j.rev.cast hrow.symm).rev.cast hrow = j := by
    ext; simp only [Fin.val_cast, Fin.val_rev, hrow]; omega
  ext x
  simp only [complFilling, Equiv.coe_fn_mk, Set.powersetCard.compl, Finset.mem_compl]
  exact not_congr
    (Iff.of_eq (congrArg (fun k : Fin (μ.rowLen 0) ↦ x ∈ (S k : Finset (Fin N))) hidx))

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
    dualTensorSign hrow hcol S * dualTensorSign hrow hcol S' =
      ∏ j : Fin (μ.rowLen 0),
        Set.powersetCard.sign (S j) * Set.powersetCard.sign (S' j) := by
  simp only [dualTensorSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsq : ∀ x : ℤˣ, x * x = 1 := Int.units_mul_self
  calc Set.powersetCard.sign (S j) * Set.powersetCard.sign (topBlock (hcol j)) *
          (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign *
          (Set.powersetCard.sign (S' j) * Set.powersetCard.sign (topBlock (hcol j)) *
            (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign)
      = Set.powersetCard.sign (S j) * Set.powersetCard.sign (S' j) *
          (Set.powersetCard.sign (topBlock (hcol j)) *
            Set.powersetCard.sign (topBlock (hcol j))) *
          ((Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign *
            (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign) := by ac_rfl
    _ = Set.powersetCard.sign (S j) * Set.powersetCard.sign (S' j) := by
        rw [hsq, hsq, mul_one, mul_one]

/-- The orthogonal integer matrix on basis tensors sending each column-strict filling `S` of `μ`
to `complFilling hrow hcol S` weighted by the product of column shuffle signs and reversal signs. -/
noncomputable def dualTensorMatrix (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    Matrix (ColumnStrictFilling N μ) (ColumnStrictFilling N μ') ℤ :=
  Matrix.of fun S T ↦ if complFilling hrow hcol S = T then (dualTensorSign hrow hcol S : ℤ) else 0

theorem dualTensorMatrix_apply (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S : ColumnStrictFilling N μ) (T : ColumnStrictFilling N μ') :
    dualTensorMatrix hrow hcol S T =
      if complFilling hrow hcol S = T then
        ((∏ j : Fin (μ.rowLen 0),
          Set.powersetCard.sign (S j) *
            Set.powersetCard.sign (topBlock (hcol j)) *
            (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign : ℤˣ) : ℤ)
      else 0 :=
  (rfl)

/-- `dualTensorMatrix` has orthonormal columns: `Pᵀ * P = 1`. -/
theorem transpose_mul_dualTensorMatrix (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    (dualTensorMatrix hrow hcol)ᵀ * dualTensorMatrix hrow hcol = 1 := by
  classical
  ext T₁ T₂
  obtain ⟨S₁, rfl⟩ := (complFilling hrow hcol).surjective T₁
  obtain ⟨S₂, rfl⟩ := (complFilling hrow hcol).surjective T₂
  rw [Matrix.mul_apply, Finset.sum_eq_single S₁]
  · by_cases h : S₁ = S₂
    · subst h
      simp only [Matrix.transpose_apply, dualTensorMatrix, Matrix.of_apply, Matrix.one_apply_eq,
        ↓reduceIte, ← Units.val_mul, Int.units_mul_self, Units.val_one]
    · simp only [Matrix.transpose_apply, dualTensorMatrix, Matrix.of_apply,
        (complFilling hrow hcol).injective.ne h, ↓reduceIte, mul_zero,
        Matrix.one_apply_ne ((complFilling hrow hcol).injective.ne h)]
  · intro S _ hS
    simp [dualTensorMatrix, (complFilling hrow hcol).injective.ne hS]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `dualTensorMatrix` has orthonormal rows: `P * Pᵀ = 1`. -/
theorem dualTensorMatrix_mul_transpose (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    dualTensorMatrix hrow hcol * (dualTensorMatrix hrow hcol)ᵀ = 1 := by
  classical
  ext S₁ S₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (complFilling hrow hcol S₁)]
  · by_cases h : S₁ = S₂
    · subst h
      simp only [Matrix.transpose_apply, dualTensorMatrix, Matrix.of_apply, Matrix.one_apply_eq,
        ↓reduceIte, ← Units.val_mul, Int.units_mul_self, Units.val_one]
    · simp only [Matrix.transpose_apply, dualTensorMatrix, Matrix.of_apply,
        (complFilling hrow hcol).injective.ne (Ne.symm h), ↓reduceIte, mul_zero,
        Matrix.one_apply_ne h]
  · intro T _ hT
    simp [dualTensorMatrix, Ne.symm hT]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem compound_compl_eq_det_mul_compound_inv_transpose {R : Type*} [CommRing R]
    {a b : ℕ} (hab : b + a = N) {g : Matrix (Fin N) (Fin N) R} (hg : IsUnit g.det)
    (S T : Set.powersetCard (Fin N) a) :
    (Set.powersetCard.sign S * Set.powersetCard.sign T) •
        g.compound b (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hab) S)
          (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hab) T) =
      g.det * g⁻¹ᵀ.compound a S T := by
  have hmul : g⁻¹.compound a * g.compound a = 1 := by
    rw [← Matrix.compound_mul, Matrix.nonsing_inv_mul _ hg, Matrix.compound_one]
  have hadj : g.higherAdjugate a = g.det • g⁻¹.compound a := by
    calc g.higherAdjugate a
        = (g⁻¹.compound a * g.compound a) * g.higherAdjugate a := by rw [hmul, Matrix.one_mul]
      _ = g⁻¹.compound a * (g.compound a * g.higherAdjugate a) := Matrix.mul_assoc _ _ _
      _ = g.det • g⁻¹.compound a := by
          rw [Matrix.compound_mul_higherAdjugate, Matrix.mul_smul, Matrix.mul_one]
  have hT := congrArg Matrix.transpose hadj
  rw [Matrix.higherAdjugate_transpose, Matrix.transpose_smul, Matrix.compound_transpose] at hT
  have hentry := congrFun (congrFun hT S) T
  rw [Matrix.higherAdjugate_apply_of_add_eq gᵀ (by rw [Fintype.card_fin]; exact hab),
    ← Matrix.compound_transpose g, Matrix.transpose_apply,
    mul_comm (Set.powersetCard.sign T)] at hentry
  simpa [smul_eq_mul] using hentry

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
  ext S T'
  obtain ⟨S', rfl⟩ := (complFilling hrow hcol).surjective T'
  rw [Matrix.mul_apply, Finset.sum_eq_single (complFilling hrow hcol S)
    (fun T _ hT ↦ by simp [dualTensorMatrix, Ne.symm hT]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single S'
    (fun X _ hX ↦ by simp [dualTensorMatrix, (complFilling hrow hcol).injective.ne hX])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Matrix.map_apply, dualTensorMatrix, Matrix.of_apply, ↓reduceIte, eq_intCast,
    tensorCompound_apply, smul_eq_mul]
  have hprod :
      ∏ j' : Fin (μ'.rowLen 0),
          g.compound (μ'.colLen j') (complFilling hrow hcol S j')
            (complFilling hrow hcol S' j') =
        ∏ j : Fin (μ.rowLen 0),
          g.compound (μ'.colLen (j.rev.cast hrow.symm))
            (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S j))
            (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S' j)) := by
    refine Fintype.prod_equiv (Fin.revPerm.trans (finCongr hrow.symm)).symm _ _ fun j' ↦ ?_
    have hj : ((Fin.revPerm.trans (finCongr hrow.symm)).symm j').rev.cast hrow.symm = j' := by
      ext; simp
    conv_lhs => rw [← hj]
    rw [complFilling_apply, complFilling_apply]
  rw [hprod]
  have hmul : ((dualTensorSign hrow hcol S : ℤ) : R) * ((dualTensorSign hrow hcol S' : ℤ) : R) *
      ∏ j : Fin (μ.rowLen 0),
        g.compound (μ'.colLen (j.rev.cast hrow.symm))
          (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S j))
          (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S' j)) =
      g.det ^ (μ.rowLen 0) * ∏ j : Fin (μ.rowLen 0), g⁻¹ᵀ.compound (μ.colLen j) (S j) (S' j) := by
    rw [← Int.cast_mul, ← Units.val_mul, dualTensorSign_mul, Units.coe_prod, Int.cast_prod,
      ← Finset.prod_mul_distrib,
      (by simp : g.det ^ (μ.rowLen 0) = ∏ _j : Fin (μ.rowLen 0), g.det),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simpa [Units.smul_def, zsmul_eq_mul] using
        compound_compl_eq_det_mul_compound_inv_transpose (hcol j) hg (S j) (S' j)
  have hu2 : ((dualTensorSign hrow hcol S' : ℤ) : R) ^ 2 = 1 := by
    rw [sq, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  linear_combination ((dualTensorSign hrow hcol S' : ℤ) : R) * hmul -
    ((dualTensorSign hrow hcol S : ℤ) : R) *
      (∏ j : Fin (μ.rowLen 0),
        g.compound (μ'.colLen (j.rev.cast hrow.symm))
          (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S j))
          (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S' j))) * hu2

private theorem eval_columnMinor_eq_compound {R : Type*} [CommRing R]
    (hμ : μ.colLen 0 ≤ N) (y : Matrix (Fin N) (Fin N) R) (S : ColumnStrictFilling N μ)
    (j : Fin (μ.rowLen 0)) :
    MvPolynomial.eval (fun p ↦ y p.fst p.snd) (columnMinor R μ hμ S.filling j) =
      y.compound (μ.colLen j) (S j)
        (Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))) := by
  rw [columnMinor_def, ← MvPolynomial.aeval_eq_eval, Matrix.aeval_mvPolynomialMinor]
  simp only [Matrix.compound_apply, Equiv.symm_apply_apply]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, ColumnStrictFilling.filling_apply, Fin.castLEOrderEmb_apply]

private theorem compound_mul_revPerm_eq_sign_mul_topBlock {R : Type*} [CommRing R]
    {a b : ℕ} (hab : b + a = N) (A : Matrix (Fin N) (Fin N) R)
    (S : Set.powersetCard (Fin N) a) :
    (A * (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R)).compound a S
        (Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb (by omega : a ≤ N))) =
      (((Fin.revPerm : Equiv.Perm (Fin a)).sign : ℤ) : R) *
        A.compound a S (topBlock hab) := by
  simp only [Matrix.compound_apply, Equiv.symm_apply_apply]
  have hsub : (A * (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R)).submatrix
      (ofFinEmbEquiv.symm S) (Fin.castLEOrderEmb (by omega : a ≤ N)) =
      (A.submatrix (ofFinEmbEquiv.symm S) (ofFinEmbEquiv.symm (topBlock hab))).submatrix
        id Fin.revPerm := by
    ext i k
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    rw [Finset.sum_eq_single (Fin.revPerm (Fin.castLEOrderEmb (by omega : a ≤ N) k))]
    · simp only [Fin.revPerm_apply, Fin.rev_rev, ↓reduceIte, mul_one]
      congr 1
      ext
      simp only [Fin.val_rev, Fin.castLEOrderEmb_apply, Fin.val_castLE,
        val_ofFinEmbEquiv_symm_topBlock]
      omega
    · intro x _ hx
      have hne : Fin.revPerm x ≠ Fin.castLEOrderEmb (by omega : a ≤ N) k := fun heq ↦
        hx (by simpa [Fin.revPerm_apply] using congrArg Fin.rev heq)
      simp only [Fin.revPerm_apply, Fin.castLEOrderEmb_apply] at hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose]

private theorem ofFinEmbEquiv_castLE_eq_compl_topBlock {a b : ℕ} (hab : b + a = N) :
    Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb (by omega : b ≤ N)) =
      Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hab) (topBlock hab) := by
  ext x
  simp only [Set.powersetCard.compl, Equiv.coe_fn_mk, Finset.mem_compl]
  have hL : x ∈ (ofFinEmbEquiv (Fin.castLEOrderEmb (by omega : b ≤ N)) : Finset (Fin N)) ↔
      x ∈ Set.range (Fin.castLEOrderEmb (by omega : b ≤ N)) := by
    have h := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (s := ofFinEmbEquiv (Fin.castLEOrderEmb (by omega : b ≤ N))) (i := x)).symm
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hR : x ∈ (topBlock hab : Finset (Fin N)) ↔ b ≤ (x : ℕ) := mem_topBlock hab
  rw [hL, hR]
  simp only [Set.mem_range, Fin.castLEOrderEmb_apply, Fin.ext_iff, Fin.val_castLE]
  constructor
  · rintro ⟨c, hc⟩; omega
  · intro hx; exact ⟨⟨x.val, by omega⟩, rfl⟩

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
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (complFilling hrow hcol S)
    (fun T _ hT ↦ by simp [dualTensorMatrix, Ne.symm hT]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Matrix.map_apply, dualTensorMatrix, dualTensorSign, Matrix.of_apply, ↓reduceIte,
    eq_intCast, Pi.smul_apply, smul_eq_mul, tensorEmbedding_mulVec_evalVector_apply,
    bideterminant_eq_prod_range R (hK := le_rfl), map_prod, ← Fin.prod_univ_eq_prod_range]
  have hprod :
      ∏ j' : Fin (μ'.rowLen 0),
          MvPolynomial.eval (fun p ↦ y p.fst p.snd)
            (columnMinor R μ' hμ' (complFilling hrow hcol S).filling j') =
        ∏ j : Fin (μ.rowLen 0),
          y.compound (μ'.colLen (j.rev.cast hrow.symm))
            (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S j))
            (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j)
              (topBlock (hcol j))) := by
    refine Fintype.prod_equiv (Fin.revPerm.trans (finCongr hrow.symm)).symm _ _ fun j' ↦ ?_
    have hj : ((Fin.revPerm.trans (finCongr hrow.symm)).symm j').rev.cast hrow.symm = j' := by
      ext; simp
    conv_lhs => rw [← hj]
    rw [eval_columnMinor_eq_compound hμ' y, complFilling_apply,
      ofFinEmbEquiv_castLE_eq_compl_topBlock (hcol _)]
  rw [hprod]
  have hpow : y.det ^ (μ.rowLen 0) = ∏ _j : Fin (μ.rowLen 0), y.det := by simp
  rw [Units.coe_prod, Int.cast_prod, hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eval_columnMinor_eq_compound hμ, compound_mul_revPerm_eq_sign_mul_topBlock (hcol j)]
  have hjac := compound_compl_eq_det_mul_compound_inv_transpose (hcol j) hy (S j)
    (topBlock (hcol j))
  simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul] at hjac ⊢
  set C : R := y.compound (μ'.colLen (j.rev.cast hrow.symm))
    (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S j))
    (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (topBlock (hcol j)))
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
          MvPolynomial.eval x (Matrix.det (Matrix.of fun a b ↦ MvPolynomial.X (a, b))) ≠ 0} ↦
        evalVector μ hμ (Matrix.of fun a b ↦ x.val (a, b))) = ⊤ := by
  have hgdet : Matrix.det (Matrix.of fun a b : Fin N ↦
      (MvPolynomial.X (a, b) : MvPolynomial (Fin N × Fin N) ℚ)) ≠ 0 := fun h0 ↦ by
    have hev := congrArg
      (MvPolynomial.eval fun p : Fin N × Fin N ↦ (1 : Matrix (Fin N) (Fin N) ℚ) p.fst p.snd) h0
    have h1 : (Matrix.of fun a b : Fin N ↦ (MvPolynomial.X (a, b) :
        MvPolynomial (Fin N × Fin N) ℚ)).map
        (MvPolynomial.eval fun p : Fin N × Fin N ↦ (1 : Matrix (Fin N) (Fin N) ℚ) p.fst p.snd) =
        1 := by ext a b; simp
    rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, h1, Matrix.det_one] at hev
    exact one_ne_zero hev
  exact span_range_evalVector_eq_top (K := ℚ) (N := N) (n := N) μ hμ
    (s := fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ) hgdet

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
      have hx := x.property.right
      have h2 : (Matrix.of fun a b : Fin N ↦ (MvPolynomial.X (a, b) :
          MvPolynomial (Fin N × Fin N) ℚ)).map (MvPolynomial.eval x.val) =
          Matrix.of fun a b ↦ x.val (a, b) := by ext a b; simp
      rw [RingHom.map_det, RingHom.mapMatrix_apply, h2] at hx
      exact hx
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
        (c • v) ∘ ofBoundedSSYT = c • (v ∘ ofBoundedSSYT) := fun _ _ ↦ rfl
    rw [hcomp, Matrix.mulVec_smul, ← hrec]
  -- 2. Descend from `ℚ` to `ℤ` via `Int.cast_injective`.
  ext S U
  apply Int.cast_injective (α := ℚ)
  have h := congrFun (congrFun hQ S) U
  rw [← tensorEmbedding_map (Int.castRingHom ℚ) (N := N) (μ := μ),
    ← tensorEmbedding_map (Int.castRingHom ℚ) (N := N) (μ := μ'),
    ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, Matrix.map_apply] at h
  simpa using h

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
  have hR := congrArg (Matrix.map · (Int.castRingHom R))
    (tensorEmbedding_mul_dualIsometryMatrix hrow hcol)
  simp only [Matrix.map_mul, tensorEmbedding_map] at hR
  rw [Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec,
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
  refine Matrix.mulVecLin_injective (LinearMap.ext fun v ↦ ?_)
  apply tensorEmbedding_mulVec_injective (R := R) (N := N) (μ := μ)
  have hR := congrArg (Matrix.map · (Int.castRingHom R))
    (tensorEmbedding_mul_dualIsometryMatrix hrow hcol)
  simp only [Matrix.map_mul, tensorEmbedding_map] at hR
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
  have hmat : tensorEmbedding R N μ *
        (schurMatrix μ g⁻¹.valᵀ * (dualIsometryMatrix hrow hcol).map (Int.castRingHom R)) =
      tensorEmbedding R N μ *
        ((dualIsometryMatrix hrow hcol).map (Int.castRingHom R) *
          (schurRep μ' (-(μ.rowLen 0 : ℤ)) g : Matrix _ _ R)) := by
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
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
    congrFun (congrArg Matrix.mulVec hmat) v

private theorem dualTensorSign_eq_mul_compl (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (S₀ : ColumnStrictFilling N μ) :
    dualTensorSign hrow hcol S₀ =
      (∏ j : Fin (μ.rowLen 0),
        ((-1 : ℤˣ) ^ (μ.colLen j * μ'.colLen (j.rev.cast hrow.symm))) *
          Set.powersetCard.sign (topBlock (hcol j)) *
          Set.powersetCard.sign (topBlock (compl_colLen_symm hrow hcol (j.rev.cast hrow.symm))) *
          (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign *
          (Fin.revPerm : Equiv.Perm (Fin (μ'.colLen (j.rev.cast hrow.symm)))).sign) *
        dualTensorSign hrow.symm (compl_colLen_symm hrow hcol) (complFilling hrow hcol S₀) := by
  have hcol' := compl_colLen_symm hrow hcol
  have hprod' :
      dualTensorSign hrow.symm hcol' (complFilling hrow hcol S₀) =
        ∏ j : Fin (μ.rowLen 0),
          Set.powersetCard.sign
            (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S₀ j)) *
            Set.powersetCard.sign (topBlock (hcol' (j.rev.cast hrow.symm))) *
            (Fin.revPerm : Equiv.Perm (Fin (μ'.colLen (j.rev.cast hrow.symm)))).sign := by
    refine Fintype.prod_equiv (Fin.revPerm.trans (finCongr hrow.symm)).symm _ _ fun j' ↦ ?_
    have hj : ((Fin.revPerm.trans (finCongr hrow.symm)).symm j').rev.cast hrow.symm = j' := by
      ext; simp
    conv_lhs => rw [← hj]
    rw [complFilling_apply]
  rw [hprod', dualTensorSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsc := Set.powersetCard.sign_mul_sign_compl
    (by rw [Fintype.card_fin]; exact hcol j) (S₀ j)
  have hsq : ∀ x : ℤˣ, x * x = 1 := Int.units_mul_self
  have hpow : ((-1 : ℤˣ) ^ (μ.colLen j * μ'.colLen (j.rev.cast hrow.symm))) *
      Set.powersetCard.sign
        (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S₀ j)) =
      Set.powersetCard.sign (S₀ j) := by
    rw [← hsc, mul_assoc, hsq, mul_one]
  calc Set.powersetCard.sign (S₀ j) * Set.powersetCard.sign (topBlock (hcol j)) *
        (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign
      = (((-1 : ℤˣ) ^ (μ.colLen j * μ'.colLen (j.rev.cast hrow.symm))) *
          Set.powersetCard.sign
            (Set.powersetCard.compl (by rw [Fintype.card_fin]; exact hcol j) (S₀ j))) *
        Set.powersetCard.sign (topBlock (hcol j)) *
        (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign *
        (Set.powersetCard.sign (topBlock (hcol' (j.rev.cast hrow.symm))) *
          Set.powersetCard.sign (topBlock (hcol' (j.rev.cast hrow.symm)))) *
        ((Fin.revPerm : Equiv.Perm (Fin (μ'.colLen (j.rev.cast hrow.symm)))).sign *
          (Fin.revPerm : Equiv.Perm (Fin (μ'.colLen (j.rev.cast hrow.symm)))).sign) := by
        rw [hpow, hsq, hsq, mul_one, mul_one]
    _ = _ := by ac_rfl

private theorem exists_dualTensorMatrix_transpose_eq_smul (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N) :
    ∃ c : ℤˣ, (dualTensorMatrix hrow hcol)ᵀ =
      (c : ℤ) • dualTensorMatrix hrow.symm (compl_colLen_symm hrow hcol) := by
  classical
  have hcol' := compl_colLen_symm hrow hcol
  refine ⟨∏ j : Fin (μ.rowLen 0),
    ((-1 : ℤˣ) ^ (μ.colLen j * μ'.colLen (j.rev.cast hrow.symm))) *
      Set.powersetCard.sign (topBlock (hcol j)) *
      Set.powersetCard.sign (topBlock (hcol' (j.rev.cast hrow.symm))) *
      (Fin.revPerm : Equiv.Perm (Fin (μ.colLen j))).sign *
      (Fin.revPerm : Equiv.Perm (Fin (μ'.colLen (j.rev.cast hrow.symm)))).sign, ?_⟩
  ext T S
  obtain ⟨S₀, rfl⟩ := (complFilling hrow hcol).surjective T
  have hinv : complFilling hrow.symm hcol' (complFilling hrow hcol S₀) = S₀ := by
    funext j
    have hidx : (j.rev.cast hrow.symm).rev.cast hrow = j := by
      ext; simp only [Fin.val_cast, Fin.val_rev, hrow]; omega
    ext x
    simp only [complFilling, Equiv.coe_fn_mk, Set.powersetCard.compl, Finset.mem_compl, not_not]
    exact Iff.of_eq (congrArg (fun k : Fin (μ.rowLen 0) ↦ x ∈ (S₀ k : Finset (Fin N))) hidx)
  by_cases hS : S₀ = S
  · subst hS
    simp only [Matrix.transpose_apply, Matrix.smul_apply, dualTensorMatrix, Matrix.of_apply,
      hinv, ↓reduceIte, smul_eq_mul, ← Units.val_mul]
    exact congrArg Units.val (dualTensorSign_eq_mul_compl hrow hcol S₀)
  · simp [Matrix.transpose_apply, dualTensorMatrix, hinv, hS,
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
  refine ⟨K, ?_, ?_⟩
  · refine Matrix.mulVecLin_injective (LinearMap.ext fun v ↦
      tensorEmbedding_mulVec_injective (R := ℤ) (N := N) (μ := μ) ?_)
    have hmul : tensorEmbedding ℤ N μ * (dualIsometryMatrix hrow hcol * K) =
        tensorEmbedding ℤ N μ * (1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ) := by
      rw [← Matrix.mul_assoc, tensorEmbedding_mul_dualIsometryMatrix, Matrix.mul_assoc, hK,
        ← Matrix.mul_assoc, dualTensorMatrix_mul_transpose, Matrix.one_mul, Matrix.mul_one]
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
      congrFun (congrArg Matrix.mulVec hmul) v
  · refine Matrix.mulVecLin_injective (LinearMap.ext fun v ↦
      tensorEmbedding_mulVec_injective (R := ℤ) (N := N) (μ := μ') ?_)
    have hmul : tensorEmbedding ℤ N μ' * (K * dualIsometryMatrix hrow hcol) =
        tensorEmbedding ℤ N μ' * (1 : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ') ℤ) := by
      rw [← Matrix.mul_assoc, hK, Matrix.mul_assoc, tensorEmbedding_mul_dualIsometryMatrix,
        ← Matrix.mul_assoc, transpose_mul_dualTensorMatrix, Matrix.one_mul, Matrix.mul_one]
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
      congrFun (congrArg Matrix.mulVec hmul) v

private theorem dualIsometryMatrix_mulVec_evalVector_perm {R : Type*} [CommRing R]
    (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (p : Equiv.Perm (Fin N)) :
    (((p.sign ^ (μ.rowLen 0) : ℤˣ) : ℤ) • dualIsometryMatrix hrow hcol).map (Int.castRingHom R) *ᵥ
        evalVector μ' (colLen_zero_le_of_compl hrow.symm (compl_colLen_symm hrow hcol))
          p.toPEquiv.toMatrix =
      evalVector μ (colLen_zero_le_of_compl hrow hcol)
        (p.trans Fin.revPerm).toPEquiv.toMatrix := by
  have hdet : (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R).det = (p.sign : R) := by
    have hsub : (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R) =
        (1 : Matrix (Fin N) (Fin N) R).submatrix p id := by
      ext i j; simp [PEquiv.toMatrix_apply, Matrix.one_apply, eq_comm]
    rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]
  have hunit : IsUnit (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R).det := by
    rw [hdet]; exact (Units.map (Int.castRingHom R).toMonoidHom p.sign).isUnit
  have hinvT : (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R)⁻¹ᵀ = p.toPEquiv.toMatrix := by
    have horth : (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R) *
        (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R)ᵀ = 1 := by
      rw [← PEquiv.toMatrix_symm, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_symm,
        ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
    rw [Matrix.inv_eq_right_inv horth, Matrix.transpose_transpose]
  have hmul : (p.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) R) * Fin.revPerm.toPEquiv.toMatrix =
      (p.trans Fin.revPerm).toPEquiv.toMatrix := by
    rw [← PEquiv.toMatrix_trans, Equiv.toPEquiv_trans]
  have hev := dualIsometryMatrix_mulVec_evalVector (R := R) hrow hcol hunit
  rw [hinvT, hmul, hdet] at hev
  have hmap : (((p.sign ^ (μ.rowLen 0) : ℤˣ) : ℤ) • dualIsometryMatrix hrow hcol).map
      (Int.castRingHom R) =
      (((p.sign ^ (μ.rowLen 0) : ℤˣ) : ℤ) : R) •
        (dualIsometryMatrix hrow hcol).map (Int.castRingHom R) := by
    ext a b; simp
  rw [hmap, Matrix.smul_mulVec, hev, smul_smul]
  have h1 : (((p.sign ^ (μ.rowLen 0) : ℤˣ) : ℤ) : R) * ((p.sign : R) ^ (μ.rowLen 0)) = 1 := by
    simp only [Units.val_pow_eq_pow_val, Int.cast_pow, ← mul_pow, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_pow]
  rw [h1, one_smul]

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
      Jᵀ * kroneckerPi (fun τ ↦ gramMatrix ℤ (N τ) (μ τ)) * J =
        kroneckerPi (fun τ ↦ gramMatrix ℤ (N τ) (μ' τ)) ∧
      (∀ (R : Type*) [CommRing R],
        J.map (Int.castRingHom R) *ᵥ
            (fun U' ↦ ∏ τ, evalVector (μ' τ)
              (colLen_zero_le_of_compl (hrow τ).symm (compl_colLen_symm (hrow τ) (hcol τ)))
              (p τ).toPEquiv.toMatrix (U' τ)) =
          fun U ↦ ∏ τ, evalVector (μ τ) (colLen_zero_le_of_compl (hrow τ) (hcol τ))
            ((p τ).trans Fin.revPerm).toPEquiv.toMatrix (U τ)) ∧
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
      simp only [J₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul, hJK₁ τ]
    · rw [← kroneckerPi_mul, ← kroneckerPi_one]
      congr 1; funext τ
      simp only [J₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul, hKJ₁ τ]
  · rw [transpose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
    congr 1; funext τ
    simp only [J₁, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
      dualIsometryMatrix_transpose_mul_gramMatrix_mul]
  · intro R _
    rw [map_kroneckerPi, kroneckerPi_mulVec_prod]
    funext U
    exact Finset.prod_congr rfl fun τ _ ↦
      congrFun (dualIsometryMatrix_mulVec_evalVector_perm (R := R) (hrow τ) (hcol τ) (p τ)) (U τ)
  · intro R _ g
    rw [map_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
    congr 1; funext τ
    have hmap : (J₁ τ).map (Int.castRingHom R) =
        ((s τ : ℤ) : R) • (dualIsometryMatrix (hrow τ) (hcol τ)).map (Int.castRingHom R) := by
      ext a b; simp [J₁]
    rw [hmap, Matrix.mul_smul, Matrix.smul_mul, schurMatrix_mul_dualIsometryMatrix]

end MultiPlace

end TauCeti.DualWeylModule
