/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.LU

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.SingularValues.Triangular

/-!
# Leading principal minors and eigenvalues of positive definite matrices

Let `A` be a positive definite `n × n` matrix over `ℝ` or `ℂ` with eigenvalues `α 0 ≥ α 1 ≥ ⋯`, and
let `Aₖ` be its leading principal submatrix of order `k`. The ratios `δ i = det Aᵢ₊₁ / det Aᵢ` are
the pivots of `A`. Mirsky's lemma says that they are log-majorized by the eigenvalues: the product
of any `k` of the `δ i` is at most `α 0 ⋯ α (k - 1)`, and the product of all of them is the product
of the eigenvalues. Conversely, all positive `δ` with these properties occur.

Both directions pass through the Cholesky factorization `A = Tᴴ T` with `T` upper triangular: then
`δ i = ‖Tᵢᵢ‖²` and `α i = σᵢ(T)²`, so Mirsky's lemma is the theorem of Weyl and Horn on the diagonal
and the singular values of a triangular matrix, squared.

## Main results

* `Matrix.IsUpperTriangular.re_det_leadingBlock_succ_div`: the ratios of consecutive leading
  principal minors of `Tᴴ T` are the `‖Tᵢᵢ‖²`.
* `Matrix.PosDef.prod_det_leadingBlock_div_le_prod_eigenvalues₀`,
  `Matrix.PosDef.prod_det_leadingBlock_div_eq_prod_eigenvalues₀`: **Mirsky's lemma**.
* `Matrix.exists_posDef_eigenvalues₀_eq_and_det_leadingBlock_div_eq`: its converse.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Lemma 3.6.2, p. 218.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 9.E.6, p. 322.
-/

public section

open Finset
open scoped ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The leading principal minor of order `k` of `Tᴴ T`, for `T` upper triangular, is the product
of the first `k` squared diagonal moduli `‖Tᵢᵢ‖²`. -/
theorem IsUpperTriangular.det_leadingBlock_conjTranspose_mul_self {T : Matrix (Fin n) (Fin n) 𝕜}
    (hT : T.IsUpperTriangular) (k : ℕ) (hk : k ≤ n) :
    ((Tᴴ * T).leadingBlock k hk).det =
      ((∏ i : Fin k, ‖T (Fin.castLE hk i) (Fin.castLE hk i)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [leadingBlock_mul_of_isUpperTriangular hT, leadingBlock_conjTranspose, det_mul,
    det_conjTranspose, det_of_isUpperTriangular (hT.leadingBlock k hk), RCLike.star_def,
    RCLike.conj_mul, norm_prod]
  simp [prod_pow]

/-- For `T` upper triangular, the ratio of the leading principal minors of `Tᴴ T` of orders `i + 1`
and `i` is `‖Tᵢᵢ‖²`, provided the earlier diagonal entries do not vanish. -/
theorem IsUpperTriangular.re_det_leadingBlock_succ_div {T : Matrix (Fin n) (Fin n) 𝕜}
    (hT : T.IsUpperTriangular) {i : Fin n} (hd : ∀ j < i, T j j ≠ 0) :
    RCLike.re ((Tᴴ * T).leadingBlock (i + 1) i.isLt).det /
      RCLike.re ((Tᴴ * T).leadingBlock i i.isLt.le).det = ‖T i i‖ ^ 2 := by
  rw [hT.det_leadingBlock_conjTranspose_mul_self, hT.det_leadingBlock_conjTranspose_mul_self,
    RCLike.ofReal_re, RCLike.ofReal_re, Fin.prod_univ_castSucc, div_eq_iff
      (prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hd _ j.isLt))), mul_comm]
  rfl

/-- The product of the `k` largest eigenvalues of `Tᴴ T` is the square of the product of the `k`
largest singular values of `T`. -/
private theorem prod_eigenvalues₀_gram (T : Matrix (Fin n) (Fin n) 𝕜)
    (h : (Tᴴ * T).IsHermitian) {k : ℕ} (hk : k ≤ n) :
    ∏ i : Fin n with i.val < k, h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) =
      (∏ i ∈ range k, (toEuclideanLin T).singularValues i) ^ 2 := by
  have hi (i : Fin n) : h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) =
      (toEuclideanLin T).singularValues i ^ 2 :=
    eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues T _
  simp only [hi]
  rw [TauCeti.prod_filter_val_lt_eq_prod_range k fun i ↦ (toEuclideanLin T).singularValues i ^ 2,
    min_eq_left hk, prod_pow]

/-- **Mirsky's lemma.** For a positive definite matrix `A`, the product of any `k` of the ratios
`det Aᵢ₊₁ / det Aᵢ` of consecutive leading principal minors is at most the product of the `k`
largest eigenvalues of `A`. -/
theorem PosDef.prod_det_leadingBlock_div_le_prod_eigenvalues₀ {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) (s : Finset (Fin n)) :
    ∏ i ∈ s, RCLike.re (A.leadingBlock (i + 1) i.isLt).det /
        RCLike.re (A.leadingBlock i i.isLt.le).det ≤
      ∏ i : Fin n with i.val < #s,
        hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  obtain ⟨T, hT, hd, rfl⟩ := hA.exists_isUpperTriangular_conjTranspose_mul_self_eq
  rw [prod_eigenvalues₀_gram T _ (by simpa using card_le_univ s),
    prod_congr rfl fun i _ ↦ hT.re_det_leadingBlock_succ_div fun j _ ↦ (hd j).ne', prod_pow]
  exact pow_le_pow_left₀ (prod_nonneg fun i _ ↦ norm_nonneg _)
    (hT.prod_norm_diag_le_prod_singularValues s) 2

/-- The equality case of Mirsky's lemma: the ratios `det Aᵢ₊₁ / det Aᵢ` of consecutive leading
principal minors of a positive definite matrix have the same product as its eigenvalues. -/
theorem PosDef.prod_det_leadingBlock_div_eq_prod_eigenvalues₀ {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosDef) :
    ∏ i : Fin n, RCLike.re (A.leadingBlock (i + 1) i.isLt).det /
        RCLike.re (A.leadingBlock i i.isLt.le).det =
      ∏ i, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  obtain ⟨T, hT, hd, rfl⟩ := hA.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have h := prod_eigenvalues₀_gram T hA.isHermitian le_rfl
  have h' := norm_det_eq_prod_singularValues T
  rw [det_of_isUpperTriangular hT, norm_prod,
    Fin.prod_univ_eq_prod_range (toEuclideanLin T).singularValues, Fintype.card_fin] at h'
  rw [prod_congr rfl fun i _ ↦ hT.re_det_leadingBlock_succ_div fun j _ ↦ (hd j).ne', prod_pow,
    h', ← h]
  simp

/-- A tuple whose initial products dominate the products of positive numbers is positive. -/
private theorem pos_of_forall_prod_le {α δ : Fin n → ℝ} (hδ : ∀ i, 0 < δ i)
    (hle : ∀ s : Finset (Fin n), ∏ i ∈ s, δ i ≤ ∏ i with i.val < #s, α i) (i : Fin n) :
    0 < α i := by
  have hprefix (k : ℕ) (hk : k ≤ n) : 0 < ∏ i : Fin n with i.val < k, α i := by
    have hcard : #({i | i.val < k} : Finset (Fin n)) = k := by
      rw [Fin.card_filter_val_lt, min_eq_right hk]
    have h := hle ({i | i.val < k} : Finset (Fin n))
    rw [hcard] at h
    exact (prod_pos fun i _ ↦ hδ i).trans_le h
  have h := hprefix (i + 1) i.isLt
  rw [Fin.prod_filter_val_lt_succ α i.isLt] at h
  exact pos_of_mul_pos_right h (hprefix i i.isLt.le).le

/-- **Converse of Mirsky's lemma.** Let `α` be decreasing and `δ` positive, such that every product
of `k` of the `δ i` is at most `α 0 ⋯ α (k - 1)`, with equality for the full products. Then some
positive definite matrix `A` has eigenvalues `α` and ratios `det Aᵢ₊₁ / det Aᵢ = δ i` of consecutive
leading principal minors. -/
theorem exists_posDef_eigenvalues₀_eq_and_det_leadingBlock_div_eq {α δ : Fin n → ℝ}
    (hα : Antitone α) (hδ : ∀ i, 0 < δ i)
    (hle : ∀ s : Finset (Fin n), ∏ i ∈ s, δ i ≤ ∏ i with i.val < #s, α i)
    (heq : ∏ i, δ i = ∏ i, α i) :
    ∃ (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.PosDef),
      (∀ i, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) = α i) ∧
      ∀ i : Fin n, RCLike.re (A.leadingBlock (i + 1) i.isLt).det /
        RCLike.re (A.leadingBlock i i.isLt.le).det = δ i := by
  have hα0 := pos_of_forall_prod_le hδ hle
  have hsqrt (s : Finset (Fin n)) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
      ∏ i ∈ s, √(f i) = √(∏ i ∈ s, f i) := (Real.sqrt_prod s fun i _ ↦ hf i).symm
  have hnorm (i : Fin n) : ‖((√(δ i) : ℝ) : 𝕜)‖ = √(δ i) :=
    RCLike.norm_of_nonneg (Real.sqrt_nonneg _)
  obtain ⟨T, hT, hTd, hTσ⟩ := exists_isUpperTriangular_singularValues_eq_of_forall_prod_le
    (𝕜 := 𝕜) (σ := fun i ↦ √(α i)) (μ := fun i ↦ ((√(δ i) : ℝ) : 𝕜))
    (fun i j h ↦ Real.sqrt_le_sqrt (hα h)) (fun i ↦ Real.sqrt_nonneg _)
    (fun s ↦ by
      simp only [hnorm]
      rw [hsqrt _ _ fun i ↦ (hδ i).le, hsqrt _ _ fun i ↦ (hα0 i).le]
      exact Real.sqrt_le_sqrt (hle s))
    (by
      simp only [hnorm]
      rw [hsqrt _ _ fun i ↦ (hδ i).le, hsqrt _ _ fun i ↦ (hα0 i).le, heq])
  have hd (i : Fin n) : T i i ≠ 0 := by
    simpa [hTd] using (Real.sqrt_pos.2 (hδ i)).ne'
  have hunit : IsUnit T := (isUnit_iff_isUnit_det T).2 (IsUnit.mk0 _ (by
    rw [det_of_isUpperTriangular hT]
    exact prod_ne_zero_iff.2 fun i _ ↦ hd i))
  refine ⟨Tᴴ * T, PosDef.conjTranspose_mul_self T (mulVec_injective_of_isUnit hunit),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues, Fin.val_cast, hTσ,
      Real.sq_sqrt (hα0 i).le]
  · rw [hT.re_det_leadingBlock_succ_div fun j _ ↦ hd j, hTd, hnorm, Real.sq_sqrt (hδ i).le]

end Matrix
