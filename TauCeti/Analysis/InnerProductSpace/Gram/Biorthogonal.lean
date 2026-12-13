/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Gram matrices of biorthogonal families

Two finite families `b` and `d` in an inner product space over `𝕜` (`ℝ` or `ℂ`) are
*biorthogonal* when `⟪b i, d j⟫ = δᵢⱼ`. If moreover every `d j` lies in the span of the `b i`,
then the Gram matrices of the two families are inverse to each other:
`gram 𝕜 b * gram 𝕜 d = 1`. Taking determinants, `det (gram 𝕜 b) * det (gram 𝕜 d) = 1`.

The span hypothesis cannot be dropped: in `ℝ²`, `b = (e₁)` and `d = (e₁ + e₂)` are biorthogonal,
but their Gram matrices are `(1)` and `(2)`. It holds automatically when `b` is a basis of the
space (`Module.Basis.mem_span`), and then neither family needs to be orthonormal: the real bases
`(2)` and `(1/2)` of `ℝ` are biorthogonal, with Gram determinants `4` and `1/4`. No
finite-dimensionality of the ambient space is assumed.

For a basis of a real inner product space, its dual basis for the inner product is the
biorthogonal family, and `LinearMap.BilinForm.toMatrix_dualBasis` computes its Gram matrix; the
statements here identify the Gram matrix of any biorthogonal family in the span, over `ℝ` or `ℂ`,
without constructing a dual basis. In the geometry of numbers the determinant identity is the
reciprocity of the Gram determinants of a lattice basis and of the dual basis of the dual
lattice.

## Main results

* `Matrix.gram_mul_gram_eq_one`: for biorthogonal `b`, `d` with every `d j` in the span of `b`,
  `gram 𝕜 b * gram 𝕜 d = 1`.
* `Matrix.inv_gram_eq_gram`: under the same hypotheses, `(gram 𝕜 b)⁻¹ = gram 𝕜 d`.
* `Matrix.det_gram_mul_det_gram_eq_one`: under the same hypotheses,
  `det (gram 𝕜 b) * det (gram 𝕜 d) = 1`.

## References

* T. Horesh and Y. Karasik, *Equidistribution of primitive lattices in ℝⁿ*, Q. J. Math. 74
  (2023), 1253–1294, Corollary A.3, p. 1285.
-/

public section

namespace Matrix

open Submodule
open scoped InnerProductSpace

variable {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] {b d : ι → E}

/-- **Gram matrices of biorthogonal families are inverse.** If `⟪b i, d j⟫ = δᵢⱼ` and every `d j`
lies in the span of the family `b`, then `gram 𝕜 b * gram 𝕜 d = 1`. The span hypothesis holds when
`b` is a basis (`Module.Basis.mem_span`); without it the statement fails, for instance for
`b = (e₁)` and `d = (e₁ + e₂)` in `ℝ²`. -/
theorem gram_mul_gram_eq_one (hbd : ∀ i j, ⟪b i, d j⟫_𝕜 = if i = j then 1 else 0)
    (hd : ∀ j, d j ∈ span 𝕜 (Set.range b)) : gram 𝕜 b * gram 𝕜 d = 1 := by
  ext i j
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun 𝕜).mp (hd j)
  -- The coefficients of `d j` in the family `b` are the inner products `⟪d k, d j⟫`.
  have hcoeff (k : ι) : ⟪d k, d j⟫_𝕜 = c k := by
    simp_rw [← hc, inner_sum, inner_smul_right, ← inner_conj_symm (d k), hbd]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply, ← hbd, ← hc, inner_sum]
  simp_rw [gram_apply, hcoeff, inner_smul_right, mul_comm]

/-- **The inverse Gram matrix of a family is the Gram matrix of a biorthogonal family.** If
`⟪b i, d j⟫ = δᵢⱼ` and every `d j` lies in the span of the family `b`, then
`(gram 𝕜 b)⁻¹ = gram 𝕜 d`. -/
theorem inv_gram_eq_gram (hbd : ∀ i j, ⟪b i, d j⟫_𝕜 = if i = j then 1 else 0)
    (hd : ∀ j, d j ∈ span 𝕜 (Set.range b)) : (gram 𝕜 b)⁻¹ = gram 𝕜 d :=
  inv_eq_right_inv (gram_mul_gram_eq_one hbd hd)

/-- **Reciprocal Gram determinants of biorthogonal families.** If `⟪b i, d j⟫ = δᵢⱼ` and every
`d j` lies in the span of the family `b`, then `det (gram 𝕜 b) * det (gram 𝕜 d) = 1`. In
particular this holds for a basis `b` of the space, with no orthonormality of either family. -/
theorem det_gram_mul_det_gram_eq_one (hbd : ∀ i j, ⟪b i, d j⟫_𝕜 = if i = j then 1 else 0)
    (hd : ∀ j, d j ∈ span 𝕜 (Set.range b)) : (gram 𝕜 b).det * (gram 𝕜 d).det = 1 := by
  rw [← det_mul, gram_mul_gram_eq_one hbd hd, det_one]

end Matrix
