/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Consequences of Hadamard's inequality: entrywise bounded matrices and the adjugate

If every entry of a square matrix `A` of size `n` over `𝕜` has norm at most `c`, every row has
Euclidean norm at most `√n * c`, and Hadamard's inequality (`Matrix.norm_det_le_prod_norm_toLp`)
gives `‖det A‖ ≤ (√n * c) ^ n`. This is much smaller than the factorial bound
`Matrix.norm_det_le_factorial_mul_pow`, `n! * c ^ n`: the ratio `n ^ (n / 2) / n!` tends to zero
faster than any geometric sequence, which is what makes the Fredholm series of a bounded kernel
converge (`TauCeti.fredholmDet`).

The same row bound controls the variation of the determinant. The determinant is multilinear in
the rows, so changing the rows one at a time gives
`‖det A - det B‖ ≤ n * (√n * c) ^ (n - 1) * (√n * ε)` when the entries of `A` and `B` have norm at
most `c` and those of `A - B` norm at most `ε`, again with no factorial
(compare `Matrix.norm_det_sub_det_le`).

Hadamard's inequality also bounds the columns of the adjugate: the entries of column `i` are the
cofactors of row `i`, so only the other rows of `A` enter the bound.

## Main results

* `Matrix.norm_det_le_sqrt_card_mul_pow`: `‖det A‖ ≤ (√n * c) ^ n`.
* `Matrix.norm_det_sub_det_le_sqrt_card`: `‖det A - det B‖ ≤ n * (√n * c) ^ (n - 1) * (√n * ε)`.
* `Matrix.norm_toLp_col_adjugate_le_prod_norm_toLp`: column `i` of the adjugate of a square
  matrix over `ℝ` or `ℂ` has Euclidean norm at most the product of the Euclidean norms of the rows
  other than row `i`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.4.1.
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Hadamard's bound for entrywise bounded matrices.** If every entry of a square matrix `A` of
size `n` has norm at most `c`, then `‖det A‖ ≤ (√n * c) ^ n`. -/
theorem norm_det_le_sqrt_card_mul_pow {A : Matrix n n 𝕜} {c : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (√(Fintype.card n : ℝ) * c) ^ Fintype.card n := by
  refine (norm_det_le_prod_norm_toLp A).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
    PiLp.norm_le_sqrt_card_mul_of_forall_norm_le (hA j)

/-- **Hadamard's bound for the variation of the determinant.** If the entries of the square
matrices `A` and `B` of size `n` have norm at most `c` and those of `A - B` norm at most `ε`, then
`‖det A - det B‖ ≤ n * (√n * c) ^ (n - 1) * (√n * ε)`. -/
theorem norm_det_sub_det_le_sqrt_card {A B : Matrix n n 𝕜} {c ε : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ c) (hB : ∀ i j, ‖B i j‖ ≤ c) (hAB : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ‖A.det - B.det‖ ≤
      Fintype.card n * (√(Fintype.card n : ℝ) * c) ^ (Fintype.card n - 1) *
        (√(Fintype.card n : ℝ) * ε) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · simp
  have hc : 0 ≤ c := (norm_nonneg _).trans (hA i i)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hAB i i)
  -- The determinant as an alternating map of the Euclidean rows.
  let rows (X : Matrix n n 𝕜) : n → EuclideanSpace 𝕜 n := fun i ↦ WithLp.toLp 2 (X i)
  have hrows {X : Matrix n n 𝕜} {d : ℝ} (hd : 0 ≤ d) (hX : ∀ i j, ‖X i j‖ ≤ d) :
      ‖rows X‖ ≤ √(Fintype.card n : ℝ) * d :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      PiLp.norm_le_sqrt_card_mul_of_forall_norm_le (hX i)
  have hsub : rows A - rows B = rows (A - B) := by
    funext i
    simp only [rows, Pi.sub_apply, ← WithLp.toLp_sub]
    congr 1
  let b := (EuclideanSpace.basisFun n 𝕜).toBasis
  have h := b.det.norm_image_sub_le_of_bound zero_le_one
    (fun v ↦ by simpa only [one_mul] using (EuclideanSpace.basisFun n 𝕜).norm_det_le_prod_norm v)
    (rows A) (rows B)
  have hdet (X : Matrix n n 𝕜) : b.det (rows X) = X.det := basisFun_toBasis_det_toLp X
  rw [hdet A, hdet B, one_mul, hsub] at h
  refine h.trans ?_
  gcongr
  · exact max_le (hrows hc hA) (hrows hc hB)
  · exact hrows hε fun i j ↦ by simpa using hAB i j

/-- **Hadamard's inequality for the adjugate.** Column `i` of the adjugate of a square matrix `A`
over `ℝ` or `ℂ` has Euclidean norm at most the product of the Euclidean norms of the rows of `A`
other than row `i`. -/
theorem norm_toLp_col_adjugate_le_prod_norm_toLp (A : Matrix n n 𝕜) (i : n) :
    ‖WithLp.toLp 2 (A.adjugate.col i)‖ ≤ ∏ k ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (A k)‖ := by
  set v : EuclideanSpace 𝕜 n := WithLp.toLp 2 (A.adjugate.col i)
  -- Replace row `i` of `A` by the conjugate of `v`: the determinant becomes `‖v‖ ^ 2`.
  have hdet : (A.updateRow i (star v.ofLp)).det = inner 𝕜 v v := by
    rw [det_updateRow_eq_dotProduct_adjugate, EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, dotProduct]
  have h := calc ‖v‖ ^ 2
      = ‖(A.updateRow i (star v.ofLp)).det‖ := by simp [hdet, inner_self_eq_norm_sq_to_K]
    _ ≤ ∏ k, ‖WithLp.toLp 2 (A.updateRow i (star v.ofLp) k)‖ := norm_det_le_prod_norm_toLp _
    _ = ‖v‖ * ∏ k ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (A k)‖ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), updateRow_self]
      congr 1
      · simp [EuclideanSpace.norm_eq]
      · exact Finset.prod_congr rfl fun k hk ↦ by rw [updateRow_ne (Finset.ne_of_mem_erase hk)]
  have h0 : 0 ≤ ∏ k ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (A k)‖ :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  nlinarith

end Matrix
