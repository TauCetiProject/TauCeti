/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Rule
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Product
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosSemidef.Kronecker
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.IntegralMap
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Integrality
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.NormBound
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basic

/-!
# Multi-place integral branching matrices with norm bounds and uniqueness

This file assembles `TauCeti.DualWeylModule.exists_int_branchingMatrix_poly`,
`TauCeti.DualWeylModule.exists_gramPoly_eq_smul_mvPolynomialMulLeft_mul`,
`TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_mul_of_branchVector`, and
`TauCeti.DualWeylModule.exists_eq_smul_kroneckerPi_of_prodSchurRep_glBlockSucc_equivariant` into
the multi-place integral branching matrix theorem.

## Main results

* `TauCeti.DualWeylModule.exists_int_branchingMatrix_with_normBound`: single-place integral
  branching matrix `B` with small positive denominator `c ≤ (L ^ L) ^ 3` (counting only cells in
  columns of height `q ≤ h < N`), nonvanishing complexification, `GL_N × GL_1`-equivariance over
  every commutative ring `T`, complex `U(N)`-equivariance, and Löwner Gram bound
  `B_ℂᴴ * gramMatrix ℂ N κ₀ * B_ℂ ≤ (c : ℝ) ^ 2 • gramMatrix ℂ (N + 1) ν`.
* `TauCeti.DualWeylModule.exists_int_prodBranchingMatrix`: for a finite place family `Φ`,
  interlacing data `(N τ, γ τ, κ τ, ν τ, κ₀ τ, q τ)`, and determinant exponents `e : Φ → ℤ`, there
  exists an integral matrix `br` whose complexification is nonzero, which is block-scalar
  equivariant over every commutative ring `T`, has squared multi-place Gram operator norm at most
  `(((L : ℝ) ^ L) ^ 3) ^ 2` for `L ≥ ∑ τ, #{cells of κ₀ τ in columns of height q τ ≤ h < N τ}`,
  and spans all `∏ τ, unitaryGroup (Fin (N τ)) ℂ`-equivariant complex matrices.
* `TauCeti.DualWeylModule.mul_prodSchurRep_diagonal_glBlockSucc_of_forall_type`,
  `TauCeti.DualWeylModule.mul_prodSchurRep_glBlockSucc_of_forall_type`: if an integral matrix is
  block-scalar equivariant over every commutative ring in `Type`, then it is equivariant for
  `diag(g, z)` and for `g ↦ diag(g, 1)` over every commutative ring in any universe.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5 and Theorem 8.1.1.

## Provenance

Adapted from `New.exists_branching_matrix` in `grh/src/Lib/GLn/Branching/IntegralMap.lean` and
`grh/src/Lib/GLn/Branching/NormBound.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), formulated in Tau Ceti's semistandard-tableau model
`TauCeti.DualWeylModule.prodSchurRep` and `prodGramMatrix`, with equivariance over arbitrary
commutative rings `T` and arbitrary finite place families `Φ`.
-/

public section

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace TauCeti.DualWeylModule

section SinglePlace

/-- Refining `exists_gramPoly_eq_smul_mvPolynomialMulLeft_mul` to exclude columns of full height
`N` from the cell bound `L`, by stripping the `κ.rowLen (N - 1)` full columns and restoring them
via `BoundedSSYT.fullColumnsEquiv`. -/
private theorem exists_gramPoly_eq_smul_mvPolynomialMulLeft_mul_lt {N : ℕ} {γ κ κ₀ : YoungDiagram}
    (hκ₀ : ∀ i, κ₀.rowLen i = (γ.dropRows 1).rowLen i + κ.rowLen i) (hγ : γ.colLen 0 ≤ N)
    (hκ : κ.colLen 0 ≤ N) (hκ₀N : κ₀.colLen 0 ≤ N) {q : ℕ}
    (hq : ∀ i < q, κ.rowLen i = κ.rowLen 0) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ a : Fin N, (a : ℕ) ≤ σ a + 1) :
    ∃ c : ℤ, 0 < c ∧
      (∀ L : ℕ, (κ₀.cells.filter fun x ↦ q ≤ κ₀.colLen x.2 ∧ κ₀.colLen x.2 < N).card ≤ L →
        c ≤ ((L : ℤ) ^ L) ^ 3) ∧
      ∃ η : BoundedSSYT N κ₀ → ℤ, gramPoly ℤ N κ₀ hκ₀N η =
        c • (mvPolynomialMulLeft (σ.permMatrix ℤ)ᵀ
            (bideterminant ℤ (γ.dropRows 1) (YoungDiagram.colLen_dropRows_le (n := N) (by omega))
              (ssytFilling (BoundedSSYT.highestWeight (γ.dropRows 1)
                (YoungDiagram.colLen_dropRows_le (n := N) (by omega))))) *
          bideterminant ℤ κ hκ (ssytFilling (BoundedSSYT.highestWeight κ hκ))) := by
  set d := κ.rowLen (N - 1)
  let κ' := (κ.transpose.dropRows d).transpose
  let κ₀' := (κ₀.transpose.dropRows d).transpose
  have hκ'_row (i : ℕ) : κ'.rowLen i = κ.rowLen i - d := by
    rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_dropRows, YoungDiagram.colLen_transpose]
  have hκ₀'_row (i : ℕ) : κ₀'.rowLen i = κ₀.rowLen i - d := by
    rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_dropRows, YoungDiagram.colLen_transpose]
  have hκ_full (i : ℕ) (hi : i < N) : κ.rowLen i = κ'.rowLen i + d := by
    have := κ.rowLen_anti i (N - 1) (by omega); rw [hκ'_row]; omega
  have hκ₀_full (i : ℕ) (hi : i < N) : κ₀.rowLen i = κ₀'.rowLen i + d := by
    have h1 := κ.rowLen_anti i (N - 1) (by omega); have h2 := hκ₀ i; rw [hκ₀'_row]; omega
  have hκ'N : κ'.colLen 0 ≤ N := YoungDiagram.rowLen_eq_zero_iff.mp
    (by rw [hκ'_row, YoungDiagram.rowLen_eq_zero_iff.mpr hκ, Nat.zero_sub])
  have hκ₀'N : κ₀'.colLen 0 ≤ N := YoungDiagram.rowLen_eq_zero_iff.mp
    (by rw [hκ₀'_row, YoungDiagram.rowLen_eq_zero_iff.mpr hκ₀N, Nat.zero_sub])
  have hκ₀'_add (i : ℕ) : κ₀'.rowLen i = (γ.dropRows 1).rowLen i + κ'.rowLen i := by
    rw [hκ₀'_row, hκ'_row, hκ₀]
    by_cases hi : i < N
    · have := κ.rowLen_anti i (N - 1) (by omega); omega
    · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hκ.trans (not_lt.mp hi)),
        YoungDiagram.rowLen_eq_zero_iff.mpr
          ((YoungDiagram.colLen_dropRows_le (n := N) (by omega)).trans (not_lt.mp hi))]; simp
  obtain ⟨c, hc_pos, hc_le, η', hη'⟩ := exists_gramPoly_eq_smul_mvPolynomialMulLeft_mul
    hκ₀'_add hκ₀'N hκ₀'N (fun i hi ↦ by rw [hκ'_row, hκ'_row, hq i hi]) σ hσ
  have hcard := YoungDiagram.card_filter_cells_colLen_of_rowLen_eq_add (p := (q ≤ ·))
    hκ₀N hκ₀_full fun hne ↦ by
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun hN0 ↦ hne <| le_bot_iff.mp fun x hx ↦
      absurd ((YoungDiagram.lt_colLen_zero_of_mem hx).trans_le (hN0 ▸ hκ₀'N)) (Nat.not_lt_zero _)
    have hγd : (γ.dropRows 1).rowLen (N - 1) = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr
      (YoungDiagram.colLen_dropRows_le (n := N - 1) (by omega))
    exact Nat.lt_of_le_of_lt
      (YoungDiagram.rowLen_eq_zero_iff.mp (by rw [hκ₀'_row, hκ₀, hγd, zero_add, Nat.sub_self]))
      (Nat.sub_lt hNpos one_pos)
  let e := BoundedSSYT.fullColumnsEquiv hκ₀'N hκ₀N hκ₀_full
  refine ⟨c, hc_pos, fun L hL ↦ hc_le L (hcard.trans_le hL), η' ∘ e, ?_⟩
  classical
  have hpoly := gramPoly_submatrix_schurMatrix_mulVec (R := ℤ) hκ₀'N hκ₀N hκ₀_full le_rfl
    (1 : Matrix (Fin N) (Fin N) ℤ) η'
  simp only [submatrix_mulVec_equiv, Equiv.symm_symm, schurMatrix_one, one_mulVec, Function.comp_id,
    transpose_one, mvPolynomialMulLeft_one, AlgHom.id_apply] at hpoly
  rw [hpoly, hη', mul_smul_comm, ← mul_left_comm,
    ← BoundedSSYT.fullColumnsEquiv_highestWeight hκ'N hκ hκ_full,
    ← bideterminant_ssytFilling_eq_pow_mul hκ'N hκ hκ_full le_rfl]

/-- **Single-place integral branching matrix with Gram norm bound.** Given `ν = γ + κ` and
`κ₀ = γ.dropRows 1 + κ` with `γ.colLen 0 ≤ N`, `κ.colLen 0 ≤ N`, and all columns of `κ` of height
at least `q`, there exist `0 < c ≤ ((L : ℤ) ^ L) ^ 3` (for `L` bounding the cells of `κ₀` in
columns of height `q ≤ h < N`) and an integral matrix `B` with `B_ℂ ≠ 0`,
`diagonal (Fin.snoc 1 s) * blockSucc g`-equivariance over every commutative ring `T`, complex
`U(N)`-equivariance, and Löwner bound
`B_ℂᴴ * gramMatrix ℂ N κ₀ * B_ℂ ≤ (c : ℝ) ^ 2 • gramMatrix ℂ (N + 1) ν`. -/
theorem exists_int_branchingMatrix_with_normBound.{u} {N : ℕ} {γ κ ν κ₀ : YoungDiagram}
    (hν : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i)
    (hκ₀ : ∀ i, κ₀.rowLen i = (γ.dropRows 1).rowLen i + κ.rowLen i)
    (hγ : γ.colLen 0 ≤ N) (hκ : κ.colLen 0 ≤ N) {q : ℕ}
    (hq : ∀ i < q, κ.rowLen i = κ.rowLen 0) :
    ∃ (c : ℤ) (B : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) ℤ),
      0 < c ∧
      (∀ L : ℕ, (κ₀.cells.filter fun x ↦ q ≤ κ₀.colLen x.2 ∧ κ₀.colLen x.2 < N).card ≤ L →
        c ≤ ((L : ℤ) ^ L) ^ 3) ∧
      B.map (Int.castRingHom ℂ) ≠ 0 ∧
      (∀ (T : Type u) [CommRing T] (g : Matrix (Fin N) (Fin N) T) (s : T),
        B.map (Int.castRingHom T) * schurMatrix ν (diagonal (Fin.snoc 1 s) * blockSucc g) =
          s ^ γ.rowLen 0 • (schurMatrix κ₀ g * B.map (Int.castRingHom T))) ∧
      (∀ u : unitaryGroup (Fin N) ℂ,
        B.map (Int.castRingHom ℂ) * schurMatrix ν (blockSucc (u : Matrix (Fin N) (Fin N) ℂ)) =
          schurMatrix κ₀ (u : Matrix (Fin N) (Fin N) ℂ) * B.map (Int.castRingHom ℂ)) ∧
      (B.map (Int.castRingHom ℂ))ᴴ * gramMatrix ℂ N κ₀ * B.map (Int.castRingHom ℂ) ≤
        ((c : ℝ) ^ 2) • gramMatrix ℂ (N + 1) ν := by
  have hγ_drop : (γ.dropRows 1).colLen 0 ≤ N := YoungDiagram.colLen_dropRows_le (n := N) (by omega)
  have hκ₀N : κ₀.colLen 0 ≤ N := YoungDiagram.rowLen_eq_zero_iff.mp
    (by rw [hκ₀, YoungDiagram.rowLen_eq_zero_iff.mpr hγ_drop,
      YoungDiagram.rowLen_eq_zero_iff.mpr hκ])
  have hνN : ν.colLen 0 ≤ N := YoungDiagram.rowLen_eq_zero_iff.mp
    (by rw [hν, YoungDiagram.rowLen_eq_zero_iff.mpr hγ, YoungDiagram.rowLen_eq_zero_iff.mpr hκ])
  have hσ : ∀ a : Fin N, (a : ℕ) ≤ ((finRotate N).symm a : ℕ) + 1 := fun a ↦ by
    cases N with
    | zero => exact Fin.elim0 a
    | succ n => cases a using Fin.cases with
      | zero => simp
      | succ i => simp
  obtain ⟨c, hc_pos, hc_le, η, hη⟩ :=
    exists_gramPoly_eq_smul_mvPolynomialMulLeft_mul_lt hκ₀ hγ hκ hκ₀N hq (finRotate N).symm hσ
  -- Use the polynomial witness directly so the same `B` specializes to both `ℂ : Type 0` and
  -- arbitrary `T : Type u` without `ULift` transport (`exists_int_branchingMatrix.{u}` is
  -- single-universe).
  obtain ⟨B, hB_poly⟩ := exists_int_branchingMatrix_poly le_rfl hν hγ hκ hκ₀N hνN hη
  have hB_top_C := sum_smul_bideterminant_eq_smul_branchVector_of_poly
    (T := ℂ) le_rfl hγ hκ hκ₀N hνN hB_poly
  have hB_eq (T : Type u) [CommRing T] (g : Matrix (Fin N) (Fin N) T) (s : T) :=
    mul_schurMatrix_diagonal_snoc_blockSucc_of_poly le_rfl hγ hκ hκ₀N hνN hB_poly g s
  have hB_eq_u (u : unitaryGroup (Fin N) ℂ) :
      B.map (Int.castRingHom ℂ) * schurMatrix ν (blockSucc (u : Matrix (Fin N) (Fin N) ℂ)) =
        schurMatrix κ₀ (u : Matrix (Fin N) (Fin N) ℂ) * B.map (Int.castRingHom ℂ) := by
    have h := mul_schurMatrix_diagonal_snoc_blockSucc_of_poly
      le_rfl hγ hκ hκ₀N hνN hB_poly (u : Matrix (Fin N) (Fin N) ℂ) 1
    have hsnoc : Fin.snoc (α := fun _ : Fin (N + 1) ↦ ℂ) 1 1 = 1 := Fin.snoc_init_self 1
    simpa only [hsnoc, Matrix.diagonal_one', Matrix.one_mul, one_pow, one_smul] using h
  refine ⟨c, B, hc_pos, hc_le, ?_, hB_eq, hB_eq_u, ?_⟩
  · intro h0
    rw [h0] at hB_top_C
    simp only [Matrix.vecMul_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hB_top_C
    exact branchVector_ne_zero (hγ.trans (Nat.le_succ N)) hκ hγ hκ
      ((smul_eq_zero.mp hB_top_C.symm).resolve_left (Int.cast_ne_zero.mpr hc_pos.ne'))
  · refine Matrix.IsHermitian.le_of_re_star_dotProduct_mulVec_le
      (Matrix.isHermitian_conjTranspose_mul_mul _ posSemidef_gramMatrix.isHermitian)
      (posSemidef_gramMatrix.isHermitian.smul (IsSelfAdjoint.all _)) fun ξ ↦ ?_
    have hnorm : ‖(c : ℂ)‖ ^ 2 = (c : ℝ) ^ 2 := by rw [Complex.norm_intCast, sq_abs]
    have hbound := re_star_dotProduct_gramMatrix_mulVec_le_mul_of_branchVector
      hν (hγ.trans (Nat.le_succ N)) hκ hκ₀N hνN hB_top_C (d := 0)
      (fun u ↦ by rw [zpow_zero, one_smul]; exact hB_eq_u u) ξ
    rw [hnorm] at hbound
    simpa only [RCLike.re_to_complex, Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul] using hbound

end SinglePlace

section MultiPlace

variable {Φ : Type*} [Fintype Φ]

private theorem prod_sq_le_pow_cube_sq {c : Φ → ℤ} {a : Φ → ℕ} {L : ℕ}
    (hc_nonneg : ∀ τ, 0 ≤ c τ) (hc_le : ∀ τ, c τ ≤ ((a τ : ℤ) ^ a τ) ^ 3) (hL : ∑ τ, a τ ≤ L) :
    (∏ τ, (c τ : ℝ) ^ 2) ≤ (((L : ℝ) ^ L) ^ 3) ^ 2 := by
  have h2 : ∏ τ, a τ ^ a τ ≤ L ^ L :=
    (Finset.prod_pow_self_le_sum_pow_sum univ a).trans (Nat.pow_self_mono hL)
  have hpow : ∏ τ, (c τ).toNat ≤ (L ^ L) ^ 3 :=
    (Finset.prod_le_prod fun τ _ ↦ Int.toNat_le.mpr (by exact_mod_cast hc_le τ)).trans
      ((Finset.prod_pow _ 3 _).le.trans (Nat.pow_le_pow_left h2 3))
  have hcast : ∀ τ, (c τ : ℝ) = ((c τ).toNat : ℝ) := fun τ ↦ by
    exact_mod_cast (Int.toNat_of_nonneg (hc_nonneg τ)).symm
  simp_rw [hcast]
  rw [Finset.prod_pow]
  exact_mod_cast Nat.pow_le_pow_left hpow 2

private theorem schurRep_diagonal_snoc_blockSucc_equivariant {N : ℕ} {T : Type*} [CommRing T]
    {γ κ₀ ν : YoungDiagram} [DecidableEq (BoundedSSYT (N + 1) ν)] [DecidableEq (BoundedSSYT N κ₀)]
    (e : ℤ) {M : Matrix (BoundedSSYT N κ₀) (BoundedSSYT (N + 1) ν) T} (g : GL (Fin N) T) (z : Tˣ)
    (hM : M * schurMatrix ν (diagonal (Fin.snoc 1 (z : T)) * blockSucc (g : Matrix _ _ T)) =
      (z : T) ^ γ.rowLen 0 • (schurMatrix κ₀ (g : Matrix _ _ T) * M)) :
    M * (schurRep (R := T) (N := N + 1) ν e
          (Matrix.GeneralLinearGroup.diagonal (Fin.snoc (α := fun _ ↦ Tˣ) 1 z) *
            glBlockSucc T N g) : Matrix _ _ T) =
      ((z ^ (e + (γ.rowLen 0 : ℤ)) : Tˣ) : T) •
        ((schurRep (R := T) (N := N) κ₀ e g : Matrix _ _ T) * M) := by
  have hdet : ((Matrix.GeneralLinearGroup.diagonal (Fin.snoc (1 : Fin N → Tˣ) z) *
      glBlockSucc T N g).det : Tˣ) = z * g.det := by
    simp [Fin.prod_univ_castSucc]
  have hval : ((Matrix.GeneralLinearGroup.diagonal (Fin.snoc (α := fun _ ↦ Tˣ) 1 z) *
      glBlockSucc T N g : GL (Fin (N + 1)) T) : Matrix _ _ T) =
      diagonal (Fin.snoc (α := fun _ : Fin (N + 1) ↦ T) 1 (z : T)) *
        blockSucc (g : Matrix (Fin N) (Fin N) T) := by
    rw [Units.val_mul, coe_glBlockSucc, Matrix.GeneralLinearGroup.coe_diagonal_apply]
    congr 1
    exact congrArg diagonal (Fin.comp_snoc (Units.val : Tˣ → T) 1 z)
  simp only [coe_schurRep_apply, hdet, hval, mul_zpow, Units.val_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  rw [hM, smul_smul]
  congr 1
  simp only [_root_.zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  ring

/-- **Multi-place integral branching matrix.** For a finite place family `Φ` with interlacing
`ν τ = γ τ + κ τ`, `κ₀ τ = (γ τ).dropRows 1 + κ τ` (`(γ τ).colLen 0 ≤ N τ`, `(κ τ).colLen 0 ≤ N τ`),
column-height cutoffs `q τ`, and exponents `e : Φ → ℤ`, there exists an integral matrix `br` whose
complexification is nonzero, which is block-scalar equivariant over every commutative ring `T`, has
squared multi-place Gram operator norm at most `(((L : ℝ) ^ L) ^ 3) ^ 2` whenever `L` bounds the
total, over all `τ`, of the cells of `κ₀ τ` in columns of height `q τ ≤ h < N τ`, and spans all
`∏ τ, unitaryGroup (Fin (N τ)) ℂ`-equivariant complex matrices. -/
theorem exists_int_prodBranchingMatrix.{u} [DecidableEq Φ] {N : Φ → ℕ} {γ κ ν κ₀ : Φ → YoungDiagram}
    (e : Φ → ℤ) {q : Φ → ℕ}
    (hν : ∀ τ i, (ν τ).rowLen i = (γ τ).rowLen i + (κ τ).rowLen i)
    (hκ₀ : ∀ τ i, (κ₀ τ).rowLen i = ((γ τ).dropRows 1).rowLen i + (κ τ).rowLen i)
    (hγ : ∀ τ, (γ τ).colLen 0 ≤ N τ) (hκ : ∀ τ, (κ τ).colLen 0 ≤ N τ)
    (hq : ∀ τ, ∀ i < q τ, (κ τ).rowLen i = (κ τ).rowLen 0)
    [∀ τ, DecidableEq (BoundedSSYT (N τ + 1) (ν τ))]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (κ₀ τ))] :
    ∃ br : Matrix (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) ℤ,
      br.map (Int.castRingHom ℂ) ≠ 0 ∧
      (∀ (T : Type u) [CommRing T] (g : ∀ τ, GL (Fin (N τ)) T) (z : Φ → Tˣ),
        br.map (Int.castRingHom T) *
            (prodSchurRep (R := T) (N := fun τ ↦ N τ + 1) ν e
              (fun τ ↦ Matrix.GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) *
                glBlockSucc T (N τ) (g τ)) : Matrix _ _ T) =
          (∏ τ, ((z τ ^ (e τ + ((γ τ).rowLen 0 : ℤ)) : Tˣ) : T)) •
            ((prodSchurRep (R := T) (N := N) κ₀ e g : Matrix _ _ T) *
              br.map (Int.castRingHom T))) ∧
      (∀ L : ℕ,
        (∑ τ, ((κ₀ τ).cells.filter fun x ↦ q τ ≤ (κ₀ τ).colLen x.2 ∧ (κ₀ τ).colLen x.2 < N τ).card)
          ≤ L →
        ∀ ξ : (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) → ℂ,
          (star (br.map (Int.castRingHom ℂ) *ᵥ ξ) ⬝ᵥ
              prodGramMatrix ℂ N κ₀ *ᵥ (br.map (Int.castRingHom ℂ) *ᵥ ξ)).re ≤
            (((L : ℝ) ^ L) ^ 3) ^ 2 *
              (star ξ ⬝ᵥ prodGramMatrix ℂ (fun τ ↦ N τ + 1) ν *ᵥ ξ).re) ∧
      (∀ T : Matrix (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) ℂ,
        (∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
          T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) ν e
              (fun τ ↦ glBlockSucc ℂ (N τ) (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
            (prodSchurRep (R := ℂ) (N := N) κ₀ e
              (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T) →
        ∃ c : ℂ, T = c • br.map (Int.castRingHom ℂ)) := by
  choose c B hc_pos hc_le hB_ne hB_eq hB_eq_u hB_le using fun τ ↦
    exists_int_branchingMatrix_with_normBound.{u} (hν τ) (hκ₀ τ) (hγ τ) (hκ τ) (hq τ)
  refine ⟨kroneckerPi B, ?_, ?_, ?_, ?_⟩
  · rw [map_kroneckerPi]
    obtain ⟨i, j, hij⟩ := Matrix.exists_kroneckerPi_ne_zero hB_ne
    exact fun h ↦ hij (by rw [h, Matrix.zero_apply])
  · intro T _ g z
    rw [map_kroneckerPi, coe_prodSchurRep_eq_kroneckerPi, coe_prodSchurRep_eq_kroneckerPi,
      ← kroneckerPi_mul, ← kroneckerPi_mul, ← kroneckerPi_smul]
    congr 1; funext τ
    exact schurRep_diagonal_snoc_blockSucc_equivariant (e τ) (g τ) (z τ) (hB_eq τ T (g τ) (z τ))
  · intro L hL ξ
    have hkr := Matrix.star_dotProduct_kroneckerPi_mulVec_le
      (fun τ ↦ (B τ).map (Int.castRingHom ℂ)) (fun τ ↦ gramMatrix ℂ (N τ + 1) (ν τ))
      (fun τ ↦ (posSemidef_gramMatrix (N := N τ) (μ := κ₀ τ)).nonneg) (fun τ ↦ (c τ : ℝ) ^ 2)
      hB_le ξ
    rw [← map_kroneckerPi, ← prodGramMatrix_def, ← prodGramMatrix_def] at hkr
    have hre := (Complex.le_def.mp hkr).1
    rw [Complex.real_smul, Complex.re_ofReal_mul] at hre
    exact hre.trans (mul_le_mul_of_nonneg_right
      (prod_sq_le_pow_cube_sq (fun τ ↦ (hc_pos τ).le) (fun τ ↦ hc_le τ _ le_rfl) hL)
      ((posDef_prodGramMatrix_complex ν).posSemidef.re_dotProduct_nonneg ξ))
  · intro T hT
    rw [map_kroneckerPi]
    refine exists_eq_smul_kroneckerPi_of_prodSchurRep_glBlockSucc_equivariant
      (fun τ ↦ (B τ).map (Int.castRingHom ℂ)) hB_ne (fun τ u ↦ ?_) T hT
    simp only [coe_schurRep_apply, coe_glBlockSucc, det_glBlockSucc, Unitary.val_toUnits_apply,
      Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg _ (hB_eq_u τ u)

/-- **Universe base change for integral branching matrices.** If an integral matrix intertwines
`prodSchurRep` at `diag(g, z)` with character `∏ τ, z τ ^ n τ` over every commutative ring in
`Type`, then it satisfies the same equivariance over every commutative ring `T` in any universe. -/
theorem mul_prodSchurRep_diagonal_glBlockSucc_of_forall_type [DecidableEq Φ] {N : Φ → ℕ}
    {ν κ₀ : Φ → YoungDiagram} {e n : Φ → ℤ}
    [∀ τ, DecidableEq (BoundedSSYT (N τ + 1) (ν τ))]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (κ₀ τ))]
    {br : Matrix (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) ℤ}
    (hbr : ∀ (R : Type) [CommRing R] (x : ∀ τ, GL (Fin (N τ)) R) (z : Φ → Rˣ),
      br.map (Int.castRingHom R) *
          (prodSchurRep (R := R) (N := fun τ ↦ N τ + 1) ν e
            (fun τ ↦ Matrix.GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) *
              glBlockSucc R (N τ) (x τ)) : Matrix _ _ R) =
        (∏ τ, ((z τ ^ n τ : Rˣ) : R)) •
          ((prodSchurRep (R := R) (N := N) κ₀ e x : Matrix _ _ R) *
            br.map (Int.castRingHom R)))
    (T : Type*) [CommRing T] (x : ∀ τ, GL (Fin (N τ)) T) (z : Φ → Tˣ) :
    br.map (Int.castRingHom T) *
        (prodSchurRep (R := T) (N := fun τ ↦ N τ + 1) ν e
          (fun τ ↦ Matrix.GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) *
            glBlockSucc T (N τ) (x τ)) : Matrix _ _ T) =
      (∏ τ, ((z τ ^ n τ : Tˣ) : T)) •
        ((prodSchurRep (R := T) (N := N) κ₀ e x : Matrix _ _ T) *
          br.map (Int.castRingHom T)) := by
  let eqv := Fintype.equivFin Φ
  let dims : Fin (Fintype.card Φ) ⊕ Fin (Fintype.card Φ) → ℕ :=
    Sum.elim (fun i ↦ N (eqv.symm i)) (fun _ ↦ 1)
  let pts : ∀ j, GL (Fin (dims j)) T := fun j ↦ match j with
    | .inl i => x (eqv.symm i)
    | .inr i => Matrix.GeneralLinearGroup.diagonal (fun _ : Fin 1 ↦ z (eqv.symm i))
  obtain ⟨R, _, _, φ, _, lifts, hlifts⟩ :=
    TauCeti.GeneralLinear.Product.exists_small_point_lift (R := ℤ) pts
  have hlift (τ : Φ) :
      ∃ y : GL (Fin (N τ)) R, Matrix.GeneralLinearGroup.map φ.toRingHom y = x τ := by
    obtain ⟨i, rfl⟩ : ∃ i, eqv.symm i = τ := ⟨eqv τ, eqv.symm_apply_apply τ⟩
    exact ⟨lifts (.inl i), hlifts (.inl i)⟩
  choose y hy using hlift
  let w (τ : Φ) : Rˣ := Matrix.GeneralLinearGroup.det (lifts (.inr (eqv τ)))
  have hw (τ : Φ) : Units.map (φ.toRingHom : R →* T) (w τ) = z τ := by
    change Units.map (φ.toRingHom : R →* T) (Matrix.GeneralLinearGroup.det (lifts (.inr (eqv τ))))
      = z τ
    rw [← Matrix.GeneralLinearGroup.map_det, hlifts (.inr (eqv τ))]
    exact (det_diagGL (fun _ : Fin 1 ↦ z (eqv.symm (eqv τ)))).trans (by simp)
  obtain rfl : x = fun τ ↦ Matrix.GeneralLinearGroup.map φ.toRingHom (y τ) :=
    funext fun τ ↦ (hy τ).symm
  obtain rfl : z = fun τ ↦ Units.map (φ.toRingHom : R →* T) (w τ) :=
    funext fun τ ↦ (hw τ).symm
  have hgl : (fun τ ↦ Matrix.GeneralLinearGroup.diagonal
      (Fin.snoc 1 (Units.map (φ.toRingHom : R →* T) (w τ))) *
      glBlockSucc T (N τ) (Matrix.GeneralLinearGroup.map φ.toRingHom (y τ))) =
      fun τ ↦ Matrix.GeneralLinearGroup.map φ.toRingHom
        (Matrix.GeneralLinearGroup.diagonal (Fin.snoc 1 (w τ)) * glBlockSucc R (N τ) (y τ)) :=
    funext fun τ ↦ by
      rw [map_mul, map_diagGL, RingHom.map_glBlockSucc, ← Function.comp_def (Units.map _),
        Fin.comp_snoc]
      simp only [map_comp_one]
  have h := congrArg (fun M ↦ M.map φ.toRingHom) (hbr R y w)
  simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul φ.toRingHom), map_map_intCastRingHom,
    map_prod] at h
  rw [hgl, prodSchurRep_map, prodSchurRep_map]
  simp only [Matrix.GeneralLinearGroup.val_map_apply, ← map_zpow, Units.coe_map,
    MonoidHom.coe_ofClass]
  exact h

/-- **Universe base change at `z = 1`.** If an integral matrix intertwines `prodSchurRep` at
`diag(g, z)` over every commutative ring in `Type`, then it intertwines `g ↦ prodSchurRep (diag(g,
1))` with `prodSchurRep` over every commutative ring `T` in any universe. -/
theorem mul_prodSchurRep_glBlockSucc_of_forall_type [DecidableEq Φ] {N : Φ → ℕ}
    {ν κ₀ : Φ → YoungDiagram} {e n : Φ → ℤ}
    [∀ τ, DecidableEq (BoundedSSYT (N τ + 1) (ν τ))]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (κ₀ τ))]
    {br : Matrix (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) ℤ}
    (hbr : ∀ (R : Type) [CommRing R] (x : ∀ τ, GL (Fin (N τ)) R) (z : Φ → Rˣ),
      br.map (Int.castRingHom R) *
          (prodSchurRep (R := R) (N := fun τ ↦ N τ + 1) ν e
            (fun τ ↦ Matrix.GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) *
              glBlockSucc R (N τ) (x τ)) : Matrix _ _ R) =
        (∏ τ, ((z τ ^ n τ : Rˣ) : R)) •
          ((prodSchurRep (R := R) (N := N) κ₀ e x : Matrix _ _ R) *
            br.map (Int.castRingHom R)))
    (T : Type*) [CommRing T] (x : ∀ τ, GL (Fin (N τ)) T) :
    br.map (Int.castRingHom T) *
        (prodSchurRep (R := T) (N := fun τ ↦ N τ + 1) ν e
          (fun τ ↦ glBlockSucc T (N τ) (x τ)) : Matrix _ _ T) =
      (prodSchurRep (R := T) (N := N) κ₀ e x : Matrix _ _ T) *
        br.map (Int.castRingHom T) := by
  have h1 (τ : Φ) : (Fin.snoc (1 : Fin (N τ) → Tˣ) 1 : Fin (N τ + 1) → Tˣ) = 1 :=
    Fin.snoc_init_self 1
  simpa only [Pi.one_apply, h1, map_one, one_mul, _root_.one_zpow, Units.val_one, prod_const_one,
    one_smul] using mul_prodSchurRep_diagonal_glBlockSucc_of_forall_type hbr T x 1

end MultiPlace

end TauCeti.DualWeylModule
