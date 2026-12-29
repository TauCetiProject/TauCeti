/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Singular-value operator norm bounds for Schur matrices in the Weyl Gram norm

For a rectangular matrix `z : Matrix (Fin N') (Fin N) ℂ` and Young diagrams `μ`, `ν` with `ν`
obtained by prepending `d` full columns of height `N` to `μ`, the Hermitian adjoint formula
(`TauCeti.DualWeylModule.conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul`) expresses the
Gram norm squared of `S_ν(z) *ᵥ ξ` as `det(zᴴ * z)^d` times
`star ξ ⬝ᵥ (gramMatrix ℂ N μ *ᵥ (schurMatrix μ (zᴴ * z) *ᵥ ξ))`.

Diagonalizing the positive semidefinite matrix `zᴴ * z` into its decreasing eigenvalue list
`ρ = hH.eigenvalues₀` (`0 ≤ ρ`, `Antitone ρ`, `∑ i, ρ i = ∑ a, ∑ b, ‖z a b‖ ^ 2`) and conjugating
the unitary factor onto `ξ` (which preserves the Gram norm by unitary invariance) reduces the bound
to a non-negative antitone diagonal matrix `diagonal ρ`. On the tensor embedding, `diagonal ρ` acts
diagonally (`TauCeti.DualWeylModule.tensorCompound_diagonal`), and each column-strict filling `S`
contributes a product bounded above by `∏ i : Fin N, ρ i ^ μ.rowLen i`
(`TauCeti.ColumnStrictFilling.prod_le_prod_pow_rowLen`). Multiplying by
`det(zᴴ * z)^d = ∏ i : Fin N, ρ i ^ d` yields the bound with exponents `ν.rowLen i`, both at a
single place and for any finite family of places `Φ`.

## Main results

* `TauCeti.DualWeylModule.kroneckerPi_gramMatrix_eq_conjTranspose_mul` and
  `TauCeti.DualWeylModule.re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_eq_sum_norm_sq`: the
  Kronecker product of Weyl Gram matrices factors as `Eᴴ * E`, and over `ℂ` the real part of the
  multi-place Weyl Gram pairing equals the sum of squared norms of the tensor-embedded coordinates.
* `TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_schurMatrix_diagonal_le`,
  `re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_diagonal_le`, and
  `re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_conj_diagonal_le` (in
  `TauCeti.DualWeylModule`): single-place, multi-place, and unitary-conjugate Gram norm bounds for
  non-negative antitone diagonal matrices.
* `TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_schurMatrix_mulVec_le` gives the
  single-place bound for the full Schur matrix over `ℝ` or `ℂ`, with the weights given explicitly
  by the sorted eigenvalues and no shape-fit assumption. Its existential form also gives the sum
  of the weights.
* `TauCeti.DualWeylModule.exists_re_star_dotProduct_gramMatrix_mulVec_submatrix_schurMatrix_le` and
  `exists_re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_submatrix_schurMatrix_le` (in
  `TauCeti.DualWeylModule`): single-place and multi-place operator norm bounds in the Weyl Gram
  norm with `d` full columns split off.
* `TauCeti.DualWeylModule.exists_norm_ofCoords_prodSchurMatrix_mulVec_le`: multi-place operator norm
  bound for `prodSchurMatrix` directly in the `WeylCoord` norm, for some non-negative antitone
  weights with prescribed sums, with no shape-fit assumption.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8.17.
* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.

## Provenance

Adapted and generalized from `New.weylNormSq_schur_le` in `src/Lib/GLn/SchurModule/SchurNorm.lean`
of `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`, formulated here in the semistandard-tableau basis using `gramMatrix`,
`tensorCompound`, and Mathlib's decreasing eigenvalues `Matrix.IsHermitian.eigenvalues₀`.
-/

public section

namespace TauCeti.DualWeylModule

open Matrix Finset
open scoped ComplexOrder

section SinglePlace

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {μ : YoungDiagram}

-- Bound the tensor action before restricting to the Weyl subspace.
private theorem posSemidef_smul_one_sub_tensorCompound (B : Matrix (Fin n) (Fin n) 𝕜)
    (hB : B.PosSemidef) :
    let d := hB.isHermitian.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm
    (((∏ i : Fin n, d i ^ μ.rowLen i : ℝ) : 𝕜) •
      (1 : Matrix (ColumnStrictFilling n μ) (ColumnStrictFilling n μ) 𝕜) -
      tensorCompound μ B).PosSemidef := by
  classical
  intro d
  let c : ℝ := ∏ i : Fin n, d i ^ μ.rowLen i
  let D := diagonal (fun i ↦ (d i : 𝕜))
  have hd : Antitone d := by
    simpa only [d, selfAdjoint.orderedEigenvalues] using
      selfAdjoint.orderedEigenvalues_antitone ⟨B, hB.isHermitian⟩
  obtain ⟨U, hU, hB'⟩ := hB.isHermitian.exists_unitary_conj_diagonal_eigenvalues₀
  let V := tensorCompound μ U
  have hV : V * Vᴴ = 1 := by
    dsimp only [V]
    rw [tensorCompound_conjTranspose, ← tensorCompound_mul, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hU, tensorCompound_one]
  have hD : ((c : 𝕜) • (1 : Matrix (ColumnStrictFilling n μ) (ColumnStrictFilling n μ) 𝕜) -
      tensorCompound μ D).PosSemidef := by
    dsimp only [D]
    rw [tensorCompound_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    refine posSemidef_diagonal_iff.mpr fun S ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, sub_nonneg,
      ← RCLike.ofReal_prod, RCLike.ofReal_le_ofReal]
    exact S.prod_le_prod_pow_rowLen (fun i ↦ hB.eigenvalues₀_nonneg _) hd
  have ht : tensorCompound μ B = V * tensorCompound μ D * Vᴴ := calc
    _ = tensorCompound μ (U * D * star U) := congrArg (tensorCompound μ) hB'
    _ = _ := by
      simp only [V, star_eq_conjTranspose, tensorCompound_mul, tensorCompound_conjTranspose]
  simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hV, ← ht] using
    hD.mul_mul_conjTranspose_same V

/-- The squared Weyl Gram norm of the Schur image is at most the squared Weyl Gram norm of
its input times the product of the eigenvalues of `Aᴴ * A` in decreasing order, each raised to
its row length. This includes full-height columns and does not require full rank. -/
theorem re_star_dotProduct_gramMatrix_mulVec_schurMatrix_mulVec_le
    (A : Matrix (Fin m) (Fin n) 𝕜) (v : BoundedSSYT n μ → 𝕜) :
    let d := (isHermitian_conjTranspose_mul_self A).eigenvalues₀ ∘
      Fin.cast (Fintype.card_fin n).symm
    RCLike.re (star (schurMatrix μ A *ᵥ v) ⬝ᵥ (gramMatrix 𝕜 m μ *ᵥ (schurMatrix μ A *ᵥ v))) ≤
      (∏ i : Fin n, d i ^ μ.rowLen i) * RCLike.re (star v ⬝ᵥ (gramMatrix 𝕜 n μ *ᵥ v)) := by
  classical
  intro d
  let u := tensorEmbedding 𝕜 n μ *ᵥ v
  have h := (posSemidef_smul_one_sub_tensorCompound (μ := μ) _
    (posSemidef_conjTranspose_mul_self A)).dotProduct_mulVec_nonneg u
  -- Pull the Gram forms back to Euclidean dot products and intertwine the Schur action.
  simp only [gramMatrix_def, ← conjTranspose_tensorEmbedding,
    star_dotProduct_conjTranspose_mul_mulVec]
  rw [mulVec_mulVec, tensorEmbedding_mul_schurMatrix, ← mulVec_mulVec]
  simpa only [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    tensorCompound_mul, ← tensorCompound_conjTranspose, star_dotProduct_conjTranspose_mul_mulVec,
    map_sub, RCLike.re_ofReal_mul, sub_nonneg, u] using (RCLike.nonneg_iff.mp h).1

/-- The single-place singular-value bound with nonnegative decreasing weights whose sum is the
squared Frobenius norm of the original matrix. -/
theorem exists_re_star_dotProduct_gramMatrix_mulVec_schurMatrix_mulVec_le (μ : YoungDiagram)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧ Antitone d ∧ (∑ i, d i) = ∑ j, ∑ i, ‖A j i‖ ^ 2 ∧
      ∀ v : BoundedSSYT n μ → 𝕜,
        RCLike.re (star (schurMatrix μ A *ᵥ v) ⬝ᵥ (gramMatrix 𝕜 m μ *ᵥ (schurMatrix μ A *ᵥ v))) ≤
          (∏ i : Fin n, d i ^ μ.rowLen i) * RCLike.re (star v ⬝ᵥ (gramMatrix 𝕜 n μ *ᵥ v)) := by
  let hH := isHermitian_conjTranspose_mul_self A
  let d := hH.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm
  refine ⟨d, fun i ↦ (posSemidef_conjTranspose_mul_self A).eigenvalues₀_nonneg _, ?_, ?_,
    re_star_dotProduct_gramMatrix_mulVec_schurMatrix_mulVec_le A⟩
  · simpa only [d, selfAdjoint.orderedEigenvalues] using
      selfAdjoint.orderedEigenvalues_antitone ⟨Aᴴ * A, hH⟩
  calc
    _ = ∑ i, hH.eigenvalues₀ i := by
      simpa only [d, Function.comp_apply, finCongr_apply] using
        Equiv.sum_comp (finCongr (Fintype.card_fin n).symm) hH.eigenvalues₀
    _ = RCLike.re (Aᴴ * A).trace := hH.sum_eigenvalues₀_eq_re_trace
    _ = _ := by
      open scoped Matrix.Norms.Frobenius in
      rw [Matrix.re_trace_conjTranspose_mul_self, Matrix.frobenius_norm_sq_eq_sum_norm_sq]

end SinglePlace

section Diagonal

/-- The Kronecker product of Weyl Gram matrices factors as `Eᴴ * E`, where `E` is the Kronecker
product of the tensor embeddings. -/
theorem kroneckerPi_gramMatrix_eq_conjTranspose_mul {R : Type*} [CommRing R] [StarRing R]
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram} :
    kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) =
      (kroneckerPi fun τ ↦ tensorEmbedding R (N τ) (μ τ))ᴴ *
        kroneckerPi fun τ ↦ tensorEmbedding R (N τ) (μ τ) := by
  simp only [gramMatrix_def, Matrix.conjTranspose_kroneckerPi, ← Matrix.kroneckerPi_mul,
    conjTranspose_tensorEmbedding]

/-- Over `ℂ`, the real part of the multi-place Weyl Gram pairing `star ξ ⬝ᵥ G *ᵥ ξ` equals the
sum of squared norms `∑ S, ‖(E *ᵥ ξ) S‖ ^ 2` of the tensor-embedded coordinates. -/
theorem re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_eq_sum_norm_sq
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ ξ)).re =
      ∑ S, ‖(kroneckerPi (fun τ ↦ tensorEmbedding ℂ (N τ) (μ τ)) *ᵥ ξ) S‖ ^ 2 := by
  rw [kroneckerPi_gramMatrix_eq_conjTranspose_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Multi-place diagonal Gram norm bound.** For a family of non-negative antitone tuples
`ρ τ : Fin (N τ) → ℝ`, the real part of the Weyl Gram pairing of `ξ` with
`kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal (ρ τ))) *ᵥ ξ` is at most
`(∏ τ, ∏ i, ρ τ i ^ (μ τ).rowLen i) * ‖ξ‖²_G`. -/
theorem re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_diagonal_le
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    {ρ : ∀ τ, Fin (N τ) → ℝ} (hρ_nn : ∀ τ i, 0 ≤ ρ τ i) (hρ_anti : ∀ τ, Antitone (ρ τ))
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal (fun i ↦ (ρ τ i : ℂ)))) *ᵥ ξ))).re ≤
      (∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (μ τ).rowLen i) *
        (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ ξ)).re := by
  classical
  let E : Matrix (∀ τ, ColumnStrictFilling (N τ) (μ τ))
      (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ :=
    kroneckerPi fun τ ↦ tensorEmbedding ℂ (N τ) (μ τ)
  let w : (∀ τ, ColumnStrictFilling (N τ) (μ τ)) → ℂ := E *ᵥ ξ
  let D : (∀ τ, ColumnStrictFilling (N τ) (μ τ)) → ℝ := fun S ↦
    ∏ τ, ∏ j : Fin ((μ τ).rowLen 0), ∏ i ∈ (S τ j : Finset (Fin (N τ))), ρ τ i
  have hED : E * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal (fun i ↦ (ρ τ i : ℂ)))) =
      diagonal (fun S ↦ (D S : ℂ)) * E := by
    rw [← Matrix.kroneckerPi_mul]
    simp_rw [tensorEmbedding_mul_schurMatrix, tensorCompound_diagonal]
    rw [Matrix.kroneckerPi_mul, Matrix.kroneckerPi_diagonal]
    congr 1
    ext S T
    by_cases hST : S = T
    · subst hST
      simp [D, Complex.ofReal_prod]
    · simp [Matrix.diagonal_apply_ne _ hST]
  have hdiag : (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ
      (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal (fun i ↦ (ρ τ i : ℂ)))) *ᵥ ξ))).re =
      ∑ S, D S * ‖w S‖ ^ 2 := by
    rw [kroneckerPi_gramMatrix_eq_conjTranspose_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec (M := E), hED, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec]
    simp only [w, dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum,
      Complex.star_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← mul_assoc, mul_comm (starRingEnd ℂ (w S)), mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hdiag, re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_eq_sum_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Finset.prod_le_prod₀
    (fun τ _ ↦ Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun i _ ↦ hρ_nn τ i)
    fun τ _ ↦ (S τ).prod_le_prod_pow_rowLen (hρ_nn τ) (hρ_anti τ)

/-- **Single-place diagonal Gram norm bound.** For a non-negative antitone tuple `ρ : Fin N → ℝ`,
the real part of the Weyl Gram pairing of `ξ` with `schurMatrix μ (diagonal ρ) *ᵥ ξ` is at most
`(∏ i : Fin N, ρ i ^ μ.rowLen i) * ‖ξ‖²_G`. -/
theorem re_star_dotProduct_gramMatrix_mulVec_schurMatrix_diagonal_le
    {N : ℕ} {μ : YoungDiagram} {ρ : Fin N → ℝ} (hρ_nn : ∀ i, 0 ≤ ρ i) (hρ_anti : Antitone ρ)
    (ξ : BoundedSSYT N μ → ℂ) :
    (star ξ ⬝ᵥ (gramMatrix ℂ N μ *ᵥ (schurMatrix μ (diagonal (fun i ↦ (ρ i : ℂ))) *ᵥ ξ))).re ≤
      (∏ i : Fin N, ρ i ^ μ.rowLen i) * (star ξ ⬝ᵥ (gramMatrix ℂ N μ *ᵥ ξ)).re := by
  have h := re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_diagonal_le
    (Φ := Unit) (N := fun _ ↦ N) (μ := fun _ ↦ μ) (ρ := fun _ ↦ ρ)
    (fun _ ↦ hρ_nn) (fun _ ↦ hρ_anti) (ξ ∘ Equiv.funUnique Unit _)
  rw [Matrix.kroneckerPi_mulVec_comp_funUnique (A := fun _ : Unit ↦ schurMatrix μ _),
    Matrix.star_comp_funUnique_dotProduct_kroneckerPi_mulVec_comp_funUnique,
    Matrix.star_comp_funUnique_dotProduct_kroneckerPi_mulVec_comp_funUnique] at h
  simpa only [Finset.univ_unique, Finset.prod_singleton] using h

end Diagonal

section SingularValue

/-- **Multi-place unitary-conjugate diagonal Gram norm bound.** Conjugating a non-negative antitone
diagonal matrix by a unitary matrix at each place preserves the Weyl Gram norm bound by unitary
invariance (`star_dotProduct_prodGramMatrix_mulVec_schurMatrix`). -/
theorem re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_conj_diagonal_le
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    {ρ : ∀ τ, Fin (N τ) → ℝ} (hρ_nn : ∀ τ i, 0 ≤ ρ τ i) (hρ_anti : ∀ τ, Antitone (ρ τ))
    (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ)
          ((u τ : Matrix _ _ ℂ) * diagonal (fun i ↦ (ρ τ i : ℂ)) *
            (u τ : Matrix _ _ ℂ)ᴴ)) *ᵥ ξ))).re ≤
      (∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (μ τ).rowLen i) *
        (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ ξ)).re := by
  classical
  let G := kroneckerPi fun τ ↦ gramMatrix ℂ (N τ) (μ τ)
  let Su := kroneckerPi fun τ ↦ schurMatrix (μ τ) (u τ).val
  let SD := kroneckerPi fun τ ↦ schurMatrix (μ τ) (diagonal (fun i ↦ (ρ τ i : ℂ)))
  let Su' := kroneckerPi fun τ ↦ schurMatrix (μ τ) (Matrix.conjTranspose (u τ).val)
  let η := Su' *ᵥ ξ
  have hSuSu' : Su * Su' = 1 := by
    have hmul (τ : Φ) : schurMatrix (μ τ) (u τ).val * schurMatrix (μ τ) (u τ).valᴴ = 1 := by
      rw [← schurMatrix_mul, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff.mp (u τ).property, schurMatrix_one]
    rw [← Matrix.kroneckerPi_mul]
    simp_rw [hmul]
    exact Matrix.kroneckerPi_one
  have hξ : ξ = Su *ᵥ η := by
    rw [Matrix.mulVec_mulVec, hSuSu', Matrix.one_mulVec]
  have hSconj : kroneckerPi (fun τ ↦ schurMatrix (μ τ)
      ((u τ : Matrix _ _ ℂ) * diagonal (fun i ↦ (ρ τ i : ℂ)) * (u τ : Matrix _ _ ℂ)ᴴ)) =
      Su * SD * Su' := by
    simp only [Su, SD, Su', ← Matrix.kroneckerPi_mul, schurMatrix_mul]
  have hconj : star ξ ⬝ᵥ (G *ᵥ ((Su * SD * Su') *ᵥ ξ)) = star η ⬝ᵥ (G *ᵥ (SD *ᵥ η)) := by
    rw [← Matrix.mulVec_mulVec (M := Su * SD), ← Matrix.mulVec_mulVec (M := Su)]
    conv_lhs => arg 1; rw [hξ]
    simpa only [prodGramMatrix_def] using
      star_dotProduct_prodGramMatrix_mulVec_schurMatrix u η (SD *ᵥ η)
  have hnorm_η : star ξ ⬝ᵥ (G *ᵥ ξ) = star η ⬝ᵥ (G *ᵥ η) := by
    conv_lhs => rw [hξ]
    simpa only [prodGramMatrix_def] using star_dotProduct_prodGramMatrix_mulVec_schurMatrix u η η
  rw [hSconj, hconj, hnorm_η]
  exact re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_diagonal_le hρ_nn hρ_anti η

/-- **Multi-place singular-value operator norm bound in the Weyl Gram norm.** For any finite family
of places `Φ`, rectangular complex matrices `z τ : Matrix (Fin (N' τ)) (Fin (N τ)) ℂ`, and diagrams
`ν τ` obtained by prepending `d τ` full columns of height `N τ` to `μ τ`, there exist non-negative
antitone `ρ τ : Fin (N τ) → ℝ` with `∑ i, ρ τ i = ∑ a, ∑ b, ‖z τ a b‖ ^ 2` such that for every
`ξ`, `‖S_ν(z) *ᵥ ξ‖²_{G'} ≤ (∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (ν τ).rowLen i) * ‖ξ‖²_G`. -/
theorem exists_re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_submatrix_schurMatrix_le
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) ℂ) :
    ∃ ρ : ∀ τ, Fin (N τ) → ℝ,
      (∀ τ i, 0 ≤ ρ τ i) ∧ (∀ τ, Antitone (ρ τ)) ∧
      (∀ τ, ∑ i, ρ τ i = ∑ a, ∑ b, ‖z τ a b‖ ^ 2) ∧
      ∀ ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ,
        (star (kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
            (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) *ᵥ ξ) ⬝ᵥ
          (kroneckerPi (fun τ ↦ gramMatrix ℂ (N' τ) (ν τ)) *ᵥ
            (kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
              (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) *ᵥ ξ))).re ≤
        (∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (ν τ).rowLen i) *
          (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ ξ)).re := by
  classical
  have hPSD (τ : Φ) : ((z τ)ᴴ * z τ).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (z τ)
  have hH (τ : Φ) : ((z τ)ᴴ * z τ).IsHermitian := (hPSD τ).isHermitian
  let ρ : ∀ τ, Fin (N τ) → ℝ := fun τ i ↦ (hH τ).eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm i)
  have hρ_nn (τ : Φ) (i : Fin (N τ)) : 0 ≤ ρ τ i := (hPSD τ).eigenvalues₀_nonneg _
  have hρ_anti (τ : Φ) : Antitone (ρ τ) := fun i j hij ↦ (hH τ).eigenvalues₀_antitone hij
  have hρ_sum (τ : Φ) : ∑ i, ρ τ i = ∑ a, ∑ b, ‖z τ a b‖ ^ 2 := by
    rw [← Matrix.re_trace_mul_conjTranspose_self (z τ), Matrix.trace_mul_comm,
      ← (hH τ).sum_eigenvalues₀_eq_re_trace]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin (N τ)).symm) _ _ fun _ ↦ rfl
  have hdiag (τ : Φ) : ∃ u : unitaryGroup (Fin (N τ)) ℂ,
      (z τ)ᴴ * z τ = (u : Matrix _ _ ℂ) * diagonal (fun i ↦ (ρ τ i : ℂ)) * (u : Matrix _ _ ℂ)ᴴ := by
    obtain ⟨U, hU, hconj⟩ := (hH τ).exists_unitary_conj_diagonal_eigenvalues₀
    exact ⟨⟨U, hU⟩, by simpa [Matrix.star_eq_conjTranspose] using hconj⟩
  choose u hu using hdiag
  refine ⟨ρ, hρ_nn, hρ_anti, hρ_sum, fun ξ ↦ ?_⟩
  have hdet (τ : Φ) : ((z τ)ᴴ * z τ).det = ((∏ i : Fin (N τ), ρ τ i : ℝ) : ℂ) := by
    rw [(hH τ).det_eq_prod_eigenvalues₀, Complex.ofReal_prod]
    exact (Fintype.prod_equiv (finCongr (Fintype.card_fin (N τ)).symm) _ _ fun _ ↦ rfl).symm
  -- Apply the Hermitian adjoint formula to pull out `∏ τ, det ((z τ)ᴴ * z τ) ^ d τ`.
  have hadj : star (kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
        (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) *ᵥ ξ) ⬝ᵥ
      (kroneckerPi (fun τ ↦ gramMatrix ℂ (N' τ) (ν τ)) *ᵥ
        (kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) *ᵥ ξ)) =
      (∏ τ, ((z τ)ᴴ * z τ).det ^ d τ) *
        (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ
          (kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((z τ)ᴴ * z τ)) *ᵥ ξ))) := by
    simp only [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← prodGramMatrix_def,
      conjTranspose_kroneckerPi_submatrix_schurMatrix_mul_prodGramMatrix_mul hμ hν h,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hadj]
  simp_rw [hdet, hu, ← Complex.ofReal_pow, ← Complex.ofReal_prod]
  rw [Complex.re_ofReal_mul]
  have hpref_nn : 0 ≤ ∏ τ, (∏ i : Fin (N τ), ρ τ i) ^ d τ :=
    Finset.prod_nonneg fun τ _ ↦ pow_nonneg (Finset.prod_nonneg fun i _ ↦ hρ_nn τ i) _
  refine (mul_le_mul_of_nonneg_left
    (re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_conj_diagonal_le
      hρ_nn hρ_anti u ξ) hpref_nn).trans_eq ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [h τ i i.isLt, pow_add, mul_comm]

/-- **Single-place singular-value operator norm bound in the Weyl Gram norm.** For a rectangular
complex matrix `z : Matrix (Fin N') (Fin N) ℂ` and a diagram `ν` obtained by prepending `d` full
columns of height `N` to `μ`, there exist non-negative antitone `ρ : Fin N → ℝ` with
`∑ i, ρ i = ∑ a, ∑ b, ‖z a b‖ ^ 2` such that for every `ξ`,
`‖S_ν(z) *ᵥ ξ‖²_{G'} ≤ (∏ i : Fin N, ρ i ^ ν.rowLen i) * ‖ξ‖²_G`. -/
theorem exists_re_star_dotProduct_gramMatrix_mulVec_submatrix_schurMatrix_le
    {N N' d : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d)
    (z : Matrix (Fin N') (Fin N) ℂ) :
    ∃ ρ : Fin N → ℝ,
      (∀ i, 0 ≤ ρ i) ∧ Antitone ρ ∧
      (∑ i, ρ i = ∑ a, ∑ b, ‖z a b‖ ^ 2) ∧
      ∀ ξ : BoundedSSYT N μ → ℂ,
        (star ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ ξ) ⬝ᵥ
          (gramMatrix ℂ N' ν *ᵥ
            ((schurMatrix ν z).submatrix id
              (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ ξ))).re ≤
        (∏ i : Fin N, ρ i ^ ν.rowLen i) * (star ξ ⬝ᵥ (gramMatrix ℂ N μ *ᵥ ξ)).re := by
  obtain ⟨ρ, hnn, hanti, hsum, hle⟩ :=
    exists_re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_submatrix_schurMatrix_le
      (Φ := Unit) (N := fun _ ↦ N) (N' := fun _ ↦ N') (μ := fun _ ↦ μ) (ν := fun _ ↦ ν)
      (d := fun _ ↦ d) (fun _ ↦ hμ) (fun _ ↦ hν) (fun _ ↦ h) (fun _ ↦ z)
  refine ⟨ρ (), hnn (), hanti (), hsum (), fun ξ ↦ ?_⟩
  have hξ := hle (ξ ∘ Equiv.funUnique Unit _)
  rw [Matrix.kroneckerPi_mulVec_comp_funUnique
      (A := fun _ : Unit ↦ (schurMatrix ν z).submatrix _ _),
    Matrix.star_comp_funUnique_dotProduct_kroneckerPi_mulVec_comp_funUnique,
    Matrix.star_comp_funUnique_dotProduct_kroneckerPi_mulVec_comp_funUnique] at hξ
  simpa only [Finset.univ_unique, Finset.prod_singleton] using hξ

/-- **Multi-place operator norm bound in `WeylCoord` with existential weights.** For a family of
rectangular complex matrices `Z τ : Matrix (Fin (N' τ)) (Fin (N τ)) ℂ`, there exist non-negative
antitone weights `ρ τ : Fin (N τ) → ℝ` with `∑ i, ρ τ i = ∑ a, ∑ b, ‖Z τ a b‖ ^ 2` such that for
every `ξ`,
`‖WeylCoord.ofCoords (prodSchurMatrix μ Z *ᵥ ξ)‖ ≤`
`√(∏ τ, ∏ i, ρ τ i ^ (μ τ).rowLen i) * ‖WeylCoord.ofCoords ξ‖`.
The statement does not identify the weights `ρ τ` further. -/
theorem exists_norm_ofCoords_prodSchurMatrix_mulVec_le {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' : Φ → ℕ} (μ : Φ → YoungDiagram) (Z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) ℂ) :
    ∃ ρ : ∀ τ, Fin (N τ) → ℝ, (∀ τ i, 0 ≤ ρ τ i) ∧ (∀ τ, Antitone (ρ τ)) ∧
      (∀ τ, ∑ i, ρ τ i = ∑ a, ∑ b, ‖Z τ a b‖ ^ 2) ∧
      ∀ ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ,
        ‖WeylCoord.ofCoords (N := N') (prodSchurMatrix μ Z *ᵥ ξ)‖ ≤
          √(∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (μ τ).rowLen i) *
            ‖WeylCoord.ofCoords (N := N) ξ‖ := by
  by_cases hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ
  · obtain ⟨ρ, hρ_nn, hρ_anti, hρ_sum, hρ_le⟩ :=
      exists_re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_submatrix_schurMatrix_le
        (N := N) (N' := N') (μ := μ) (ν := μ) (d := fun _ ↦ 0)
        hμ hμ (fun _ _ _ ↦ (Nat.add_zero _).symm) Z
    have hsub (τ : Φ) : (schurMatrix (μ τ) (Z τ)).submatrix id
        (BoundedSSYT.fullColumnsEquiv (hμ τ) (hμ τ) (fun _ _ ↦ (Nat.add_zero _).symm)).symm =
        schurMatrix (μ τ) (Z τ) := by
      ext T U
      have hU : (BoundedSSYT.fullColumnsEquiv (hμ τ) (hμ τ)
          (fun _ _ ↦ (Nat.add_zero _).symm)).symm U = U := by
        apply Subtype.ext
        ext i j
        simp [BoundedSSYT.fullColumnsEquiv_symm_apply_val]
      simp [hU]
    refine ⟨ρ, hρ_nn, hρ_anti, hρ_sum, fun ξ ↦ ?_⟩
    have hle := hρ_le ξ
    simp only [hsub, ← prodSchurMatrix_def, ← prodGramMatrix_def] at hle
    have hsq : ‖WeylCoord.ofCoords (N := N') (prodSchurMatrix μ Z *ᵥ ξ)‖ ^ 2 ≤
        (∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (μ τ).rowLen i) *
          ‖WeylCoord.ofCoords (N := N) ξ‖ ^ 2 := by
      simpa only [WeylCoord.norm_sq_eq, WeylCoord.toCoords_apply] using hle
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Finset.prod_nonneg fun τ _ ↦
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hρ_nn τ i) _), Real.sqrt_sq (norm_nonneg _)] at h
  · have hρ (τ : Φ) :=
      exists_re_star_dotProduct_gramMatrix_mulVec_schurMatrix_mulVec_le (⊥ : YoungDiagram) (Z τ)
    choose ρ hρ_nn hρ_anti hρ_sum _ using hρ
    refine ⟨ρ, hρ_nn, hρ_anti, hρ_sum, fun ξ ↦ ?_⟩
    have : IsEmpty (∀ τ, BoundedSSYT (N τ) (μ τ)) :=
      BoundedSSYT.isEmpty_pi_of_not_forall_colLen_le hμ
    have hξ : ξ = 0 := Subsingleton.elim _ _
    have h0 : WeylCoord.ofCoords (N := N') (μ := μ) 0 = 0 := by ext; simp
    rw [hξ, Matrix.mulVec_zero, h0, norm_zero]
    positivity

end SingularValue

end TauCeti.DualWeylModule
