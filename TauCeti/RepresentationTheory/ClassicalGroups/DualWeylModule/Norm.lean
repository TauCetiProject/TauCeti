/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Order.Hom.PowersetCard

/-!
# Singular-value bounds for Schur matrices

A rectangular Schur matrix acts between Weyl modules with their tensor Gram forms.
Its squared norm is bounded by the product of the squared singular values of the original
matrix, raised to the row lengths of the Young diagram. This retains the separate row
exponents needed when estimating Schur matrix coefficients in Gaussian integrals.

The bound and tensor argument follow `New.weylNormSq_schur_le` in
[lsernau/grh-lean, `Lib/GLn/SchurModule/SchurNorm.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/SchurNorm.lean
-/

public section

open Matrix Finset Set.powersetCard
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {μ : YoungDiagram}

-- A tensor eigenvalue is a product over selected letters. Replacing the letters in each
-- column by the initial segment can only increase it, and then we count the cells by rows.
private theorem prod_columnStrictFilling_le (S : ColumnStrictFilling n μ)
    (d : Fin n → ℝ) (hd : Antitone d) (h₀ : ∀ i, 0 ≤ d i) :
    (∏ j : Fin (μ.rowLen 0), ∏ i ∈ (S j : Finset (Fin n)), d i) ≤
      ∏ i : Fin n, d i ^ μ.rowLen i := by
  let f (i : ℕ) := if h : i < n then d ⟨i, h⟩ else 0
  have hinit {k : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) : (i : ℕ) ≤ (e i : ℕ) := by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (e.strictMono Fin.castSucc_lt_succ))
  have hcol (j : Fin (μ.rowLen 0)) :
      (∏ i ∈ (S j : Finset (Fin n)), d i) ≤ ∏ i ∈ range (μ.colLen j), f i := by
    rw [← prod_comp_ofFinEmbEquiv_symm, ← Fin.prod_univ_eq_prod_range (f := f)]
    refine prod_le_prod₀ (fun i _ ↦ h₀ _) fun i _ ↦ ?_
    let e := ofFinEmbEquiv.symm (S j)
    have he := hinit e i
    have hi : (i : ℕ) < n := he.trans_lt (e i).isLt
    simpa only [f, dite_eq_left hi] using (hd (a := ⟨i, hi⟩) (b := e i) he)
  calc
    (∏ j : Fin (μ.rowLen 0), ∏ i ∈ (S j : Finset (Fin n)), d i) ≤
        ∏ j : Fin (μ.rowLen 0), ∏ i ∈ range (μ.colLen j), f i :=
      prod_le_prod₀ (fun j _ ↦ prod_nonneg fun i _ ↦ h₀ i) fun j _ ↦ hcol j
    _ = ∏ c ∈ μ.transpose.cells, f c.2 := by
      rw [μ.transpose.prod_cells_eq_prod_range (N := μ.rowLen 0) (by simp)]
      simp only [YoungDiagram.rowLen_transpose]
      exact Fin.prod_univ_eq_prod_range (fun j ↦ ∏ i ∈ range (μ.colLen j), f i) _
    _ = ∏ c ∈ μ.cells, f c.1 := by
      rw [← prod_coe_sort μ.transpose.cells (fun c ↦ f c.2),
        ← prod_coe_sort μ.cells (fun c ↦ f c.1)]
      exact Fintype.prod_equiv μ.transposeCellsEquiv _ _ fun c ↦ by
        rw [μ.transposeCellsEquiv_apply]
        rfl
    _ = ∏ i : Fin n, d i ^ μ.rowLen i := by
      have hn : μ.colLen 0 ≤ n := by
        by_cases h : μ.rowLen 0 = 0
        · have hz : μ.colLen 0 = 0 := by
            by_contra! hne
            have hc : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
            simpa [h] using YoungDiagram.mem_iff_lt_rowLen.mp hc
          simp [hz]
        · simpa using Finset.card_le_univ (S ⟨0, Nat.pos_of_ne_zero h⟩ : Finset (Fin n))
      rw [μ.prod_cells_eq_prod_range hn,
        ← Fin.prod_univ_eq_prod_range (f := fun i ↦ ∏ _ ∈ range (μ.rowLen i), f i)]
      exact prod_congr rfl fun i _ ↦ by simp [f, i.isLt]

-- Apply the spectral theorem before restricting the tensor action to the Weyl subspace.
private theorem posSemidef_smul_one_sub_tensorCompound (B : Matrix (Fin n) (Fin n) 𝕜)
    (hB : B.PosSemidef) :
    let d := hB.isHermitian.eigenvalues₀ ∘ Fin.castOrderIso (Fintype.card_fin n).symm
    (((∏ i : Fin n, d i ^ μ.rowLen i : ℝ) : 𝕜) •
      (1 : Matrix (ColumnStrictFilling n μ) (ColumnStrictFilling n μ) 𝕜) -
      tensorCompound μ B).PosSemidef := by
  classical
  intro d
  let c : ℝ := ∏ i : Fin n, d i ^ μ.rowLen i
  let D := diagonal (fun i ↦ (d i : 𝕜))
  have hd : Antitone d := hB.isHermitian.eigenvalues₀_antitone.comp_monotone
    (Fin.castOrderIso (Fintype.card_fin n).symm).monotone
  have hDH : D.IsHermitian := by simp [D, Matrix.IsHermitian]
  have hspec : hDH.eigenvalues₀ = hB.isHermitian.eigenvalues₀ := by
    apply hDH.eigenvalues₀_eq_of_charpoly_eq hB.isHermitian.eigenvalues₀_antitone
    dsimp only [D]
    rw [charpoly_diagonal]
    exact Equiv.prod_comp (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
      (fun i ↦ Polynomial.X - Polynomial.C (hB.isHermitian.eigenvalues₀ i : 𝕜))
  obtain ⟨U, hU, hB'⟩ := hDH.exists_unitary_conj_of_eigenvalues₀_eq hB.isHermitian hspec
  let V := tensorCompound μ U
  have hV : V * Vᴴ = 1 := by
    dsimp only [V]
    rw [tensorCompound_conjTranspose, ← tensorCompound_mul,
      ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU, tensorCompound_one]
  have hD : ((c : 𝕜) • (1 : Matrix (ColumnStrictFilling n μ) (ColumnStrictFilling n μ) 𝕜) -
      tensorCompound μ D).PosSemidef := by
    dsimp only [D]
    rw [tensorCompound_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    refine posSemidef_diagonal_iff.mpr fun S ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, sub_nonneg,
      ← RCLike.ofReal_prod, RCLike.ofReal_le_ofReal]
    exact prod_columnStrictFilling_le S d hd (fun i ↦ hB.eigenvalues₀_nonneg _)
  have ht : tensorCompound μ B = V * tensorCompound μ D * Vᴴ := by
    simp only [V, hB', star_eq_conjTranspose, tensorCompound_mul, tensorCompound_conjTranspose]
  simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hV, ← ht] using
    hD.mul_mul_conjTranspose_same V

/-- The squared Weyl Gram norm of the Schur image is bounded by the squared Weyl Gram norm of
its input times the product of the eigenvalues of `Aᴴ * A` in decreasing order, each raised to
its row length. Full-height columns are included; the estimate does not require `A` to have
full rank. -/
theorem re_gram_schurMatrix_mulVec_le (A : Matrix (Fin m) (Fin n) 𝕜)
    (v : BoundedSSYT n μ → 𝕜) :
    let d := (isHermitian_conjTranspose_mul_self A).eigenvalues₀ ∘
      Fin.castOrderIso (Fintype.card_fin n).symm
    RCLike.re (star (schurMatrix μ A *ᵥ v) ⬝ᵥ
      (gramMatrix 𝕜 m μ *ᵥ (schurMatrix μ A *ᵥ v))) ≤
      (∏ i : Fin n, d i ^ μ.rowLen i) * RCLike.re (star v ⬝ᵥ (gramMatrix 𝕜 n μ *ᵥ v)) := by
  classical
  intro d
  let u := tensorEmbedding 𝕜 n μ *ᵥ v
  have h := (posSemidef_smul_one_sub_tensorCompound (μ := μ) _
    (posSemidef_conjTranspose_mul_self A)).dotProduct_mulVec_nonneg u
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    tensorCompound_mul, ← tensorCompound_conjTranspose] at h
  have hgram {k : ℕ} (w : BoundedSSYT k μ → 𝕜) :
      star w ⬝ᵥ (gramMatrix 𝕜 k μ *ᵥ w) =
        star (tensorEmbedding 𝕜 k μ *ᵥ w) ⬝ᵥ (tensorEmbedding 𝕜 k μ *ᵥ w) := by
    rw [gramMatrix_eq_conjTranspose_mul, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  rw [hgram, hgram, mulVec_mulVec, tensorEmbedding_mul_schurMatrix, ← mulVec_mulVec]
  have hre := (RCLike.nonneg_iff.mp h).1
  rw [map_sub, smul_eq_mul, RCLike.re_ofReal_mul, sub_nonneg] at hre
  simpa only [u, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec] using hre

/-- The singular-value bound in a form that also records the squared-size budget: the
nonnegative weights of the rows sum to the squared Frobenius norm of the input matrix. -/
theorem exists_re_gram_schurMatrix_mulVec_le (μ : YoungDiagram)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = ∑ j, ∑ i, ‖A j i‖ ^ 2 ∧
      ∀ v : BoundedSSYT n μ → 𝕜,
        RCLike.re (star (schurMatrix μ A *ᵥ v) ⬝ᵥ
          (gramMatrix 𝕜 m μ *ᵥ (schurMatrix μ A *ᵥ v))) ≤
          (∏ i : Fin n, d i ^ μ.rowLen i) * RCLike.re (star v ⬝ᵥ (gramMatrix 𝕜 n μ *ᵥ v)) := by
  let hA := posSemidef_conjTranspose_mul_self A
  let e := Fin.castOrderIso (Fintype.card_fin n).symm
  refine ⟨hA.isHermitian.eigenvalues₀ ∘ e, fun i ↦ hA.eigenvalues₀_nonneg _, ?_,
    re_gram_schurMatrix_mulVec_le A⟩
  calc
    _ = ∑ i, hA.isHermitian.eigenvalues₀ i :=
      Equiv.sum_comp e.toEquiv hA.isHermitian.eigenvalues₀
    _ = RCLike.re (Aᴴ * A).trace := hA.isHermitian.sum_eigenvalues₀_eq_re_trace
    _ = _ := by
      open scoped Matrix.Norms.Frobenius in
      rw [Matrix.re_trace_conjTranspose_mul_self, Matrix.frobenius_norm_sq_eq_sum_norm_sq]

end TauCeti.DualWeylModule
