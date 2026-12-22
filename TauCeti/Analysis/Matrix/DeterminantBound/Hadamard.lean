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

/-!
# Hadamard's bound for entrywise bounded matrices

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

## Main results

* `Matrix.norm_toLp_row_le_sqrt_card_mul`: the Euclidean norm of every row is at most `√n * c`.
* `Matrix.norm_det_le_sqrt_card_mul_pow`: `‖det A‖ ≤ (√n * c) ^ n`.
* `Matrix.norm_det_sub_det_le_sqrt_card`: `‖det A - det B‖ ≤ n * (√n * c) ^ (n - 1) * (√n * ε)`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.4.1.
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- **The Euclidean row bound.** If every entry of a matrix `X` with `n` columns has norm at most
`d`, then every row of `X`, as a vector of `PiLp 2`, has norm at most `√n * d`. -/
theorem norm_toLp_row_le_sqrt_card_mul {E : Type*} [SeminormedAddCommGroup E] {X : Matrix m n E}
    {d : ℝ} (hX : ∀ i j, ‖X i j‖ ≤ d) (i : m) :
    ‖WithLp.toLp 2 (X i)‖ ≤ √(Fintype.card n : ℝ) * d := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j⟩⟩
  · simp [Subsingleton.elim (WithLp.toLp 2 (X i)) 0]
  exact (PiLp.norm_le_sqrt_card_mul_norm_ofLp _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hX i j))).2 (hX i)) (Real.sqrt_nonneg _))

variable [DecidableEq n]

/-- **Hadamard's bound for entrywise bounded matrices.** If every entry of a square matrix `A` of
size `n` has norm at most `c`, then `‖det A‖ ≤ (√n * c) ^ n`. -/
theorem norm_det_le_sqrt_card_mul_pow {A : Matrix n n 𝕜} {c : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (√(Fintype.card n : ℝ) * c) ^ Fintype.card n := by
  refine (norm_det_le_prod_norm_toLp A).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
    norm_toLp_row_le_sqrt_card_mul hA j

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
    (pi_norm_le_iff_of_nonneg (by positivity)).2 (norm_toLp_row_le_sqrt_card_mul hX)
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

end Matrix
