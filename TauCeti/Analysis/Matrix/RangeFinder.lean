/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
public import TauCeti.Analysis.Matrix.EuclideanLin.Projection
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The deterministic range-finder bound

The randomized range finder approximates a matrix `A` by `P A`, where `P = Matrix.rangeProj Y`
is the orthogonal projector onto the range of the sample matrix `Y = A Ω` for a test matrix `Ω`.
Its error is controlled by the truncated singular value expansion `A_k = Matrix.truncSVD A k`:
for any `R` with `A_k Ω R = A_k`, and singular values indexed from zero,

* `‖A - P A‖² ≤ ‖A - A_k‖² + ‖(A - A_k) Ω R‖²` in the spectral norm
  (`Matrix.rangeFinder_error_le`), and so `‖A - P A‖ ≤ σ_k + ‖(A - A_k) Ω R‖`
  in the spectral norm (`Matrix.rangeFinder_error_le_add`);
* `‖A - P A‖_F² ≤ ∑_{i ≥ k} σᵢ² + ‖(A - A_k) Ω R‖_F²` in the Frobenius norm
  (`Matrix.rangeFinder_error_le_frobenius`).

When the first `k` right singular coordinates `Ω₁ = V₁ᴴ Ω` of `Ω` have full row rank,
`R = Ω₁† V₁ᴴ` is admissible and `(A - A_k) Ω R` has the norm of `Σ₂ Ω₂ Ω₁†`, which gives the
bound of Halko, Martinsson and Tropp. Here `Σ₂` is the trailing block of the SVD diagonal
matrix, and `Ω₂ = V₂ᴴ Ω`, where `V₂` contains the remaining right singular vectors.

The proof compares `P A` with `A Ω R Q`, where `Q` is the orthogonal projection onto the span of
the first `k` right singular vectors. Since `P` projects onto the range of `A Ω`, applying
`A - P A` to any vector gives a result no longer than applying `A - A Ω R Q` to that vector.
By the hypothesis on `R`,
`A - A Ω R Q = (A - A_k)(1 - Q) - (A - A_k) Ω R Q`, a sum of two matrices whose row spaces are
orthogonal; this gives the Pythagorean bounds in both norms, and `‖X Q‖ ≤ ‖X‖`.

## References

* N. Halko, P.-G. Martinsson, J. A. Tropp, *Finding structure with randomness*, SIAM Review 53
  (2011), Theorem 9.1, p. 260.
* P.-G. Martinsson, J. A. Tropp, *Randomized numerical linear algebra: foundations and
  algorithms*, Acta Numerica 29 (2020), Theorem 11.4, p. 472.

The statement in this form follows B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), `NASC/LowRankApproximation/Matrices.lean`
(`rangeFinder_error_le`), where it is proved for square real matrices in block coordinates; the
proofs here use `Matrix.truncSVD`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq l]

omit [DecidableEq m] in
/-- The truncated-SVD residual vanishes on the leading right singular subspace. -/
private theorem toEuclideanLin_sub_truncSVD_comp_starProjection (A : Matrix m n 𝕜) (k : ℕ) :
    toEuclideanLin (A - truncSVD A k) ∘ₗ
      ((toEuclideanLin A).rightSingularBasis.spanIndices
        {i | (i : ℕ) < k}).starProjection.toLinearMap = 0 := by
  simp only [map_sub, toEuclideanLin_truncSVD, LinearMap.sub_comp,
    LinearMap.comp_assoc, Submodule.starProjection_toLinearMap_comp_self, sub_self]

/-- The range-finder residual is the complementary sample projection applied to the
truncated-SVD residual minus its recovered leading coordinates. -/
private theorem toEuclideanLin_sub_rangeProj_mul_eq_of_truncSVD (A : Matrix m n 𝕜)
    (k : ℕ) (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜)
    (hR : truncSVD A k * Ω * R = truncSVD A k) :
    toEuclideanLin (A - rangeProj (A * Ω) * A) =
      ((LinearMap.range (toEuclideanLin (A * Ω)))ᗮ.starProjection : _ →ₗ[𝕜] _) ∘ₗ
        (toEuclideanLin (A - truncSVD A k) -
          toEuclideanLin ((A - truncSVD A k) * Ω * R) ∘ₗ
            (((toEuclideanLin A).rightSingularBasis.spanIndices
              {i | (i : ℕ) < k}).starProjection : _ →ₗ[𝕜] _)) := by
  set K := (toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < k}
  have hQ : K.starProjection.toLinearMap ∘ₗ K.starProjection.toLinearMap =
      K.starProjection.toLinearMap := K.starProjection_toLinearMap_comp_self
  have hsplit : A * Ω * R = truncSVD A k * Ω * R + (A - truncSVD A k) * Ω * R := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, add_sub_cancel]
  have hid : toEuclideanLin (A - truncSVD A k) -
      toEuclideanLin ((A - truncSVD A k) * Ω * R) ∘ₗ K.starProjection.toLinearMap =
      toEuclideanLin A - toEuclideanLin (A * Ω * R) ∘ₗ K.starProjection.toLinearMap := by
    rw [hsplit, hR]
    simp only [map_sub, map_add, toEuclideanLin_truncSVD, LinearMap.add_comp,
      LinearMap.comp_assoc, hQ, K]
    abel
  rw [hid]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_orthogonal_val, map_sub, toLpLin_mul_same,
    toEuclideanLin_rangeProj]
  have hfix := ContinuousLinearMap.starProjection_range_apply
    (toEuclideanLin (A * Ω)).toContinuousLinearMap
    (toEuclideanLin R (K.starProjection x))
  simp only [LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap',
    toLpLin_mul_same, LinearMap.comp_apply] at hfix
  rw [hfix]
  abel

section L2

open scoped Matrix.Norms.L2Operator

/-- **The deterministic range-finder bound** in the spectral norm: if `A_k Ω R = A_k` for
`A_k = truncSVD A k`, then `‖A - P A‖² ≤ ‖A - A_k‖² + ‖(A - A_k) Ω R‖²`, where `P` is the
orthogonal projector onto the range of `A Ω`. -/
theorem rangeFinder_error_le (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜)
    (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤
      ‖A - truncSVD A k‖ ^ 2 + ‖(A - truncSVD A k) * Ω * R‖ ^ 2 := by
  set K := (toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < k}
  set E := toEuclideanLin (A - truncSVD A k)
  set F := toEuclideanLin ((A - truncSVD A k) * Ω * R)
  let N := TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜
    (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
  set G := -(F ∘ₗ K.starProjection.toLinearMap)
  have hEQ : E ∘ₗ K.starProjection.toLinearMap = 0 :=
    toEuclideanLin_sub_truncSVD_comp_starProjection A k
  have hEG : E ∘ₗ G.adjoint = 0 := by
    simp only [G, map_neg, LinearMap.adjoint_comp,
      K.starProjection_isSymmetric.adjoint_eq, LinearMap.comp_neg,
      ← LinearMap.comp_assoc, hEQ, LinearMap.zero_comp, neg_zero]
  have horth (x y : EuclideanSpace 𝕜 m) : ⟪E.adjoint x, G.adjoint y⟫_𝕜 = 0 := by
    rw [LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, hEG,
      LinearMap.zero_apply, inner_zero_right]
  have hsum := ContinuousLinearMap.norm_sum_le_sqrt_sum_norm_sq_of_orthogonal
    ![E.adjoint.toContinuousLinearMap, G.adjoint.toContinuousLinearMap] Finset.univ
    (by
      intro i _ j _ hij x y
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact horth x y
      · exact inner_eq_zero_symm.mpr (horth y x)
      · exact (hij rfl).elim)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← map_add, LinearMap.adjoint_toContinuousLinearMap,
    ContinuousLinearMap.adjoint.norm_map] at hsum
  have hsum : N (E + G) ≤ √(N E ^ 2 + N G ^ 2) := by
    simpa only [N, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply] using hsum
  have hG : N G ≤ N F := by
    simpa only [G, map_neg_eq_map] using N.map_comp_starProjection_le K F
  have hbound : N (E + G) ≤ √(N E ^ 2 + N F ^ 2) :=
    hsum.trans (Real.sqrt_le_sqrt (add_le_add le_rfl
      (pow_le_pow_left₀ (apply_nonneg N _) hG 2)))
  have hres : N (toEuclideanLin (A - rangeProj (A * Ω) * A)) ≤ √(N E ^ 2 + N F ^ 2) := by
    rw [toEuclideanLin_sub_rangeProj_mul_eq_of_truncSVD A k Ω R hR]
    refine (N.map_starProjection_comp_le _ _).trans ?_
    simpa only [sub_eq_add_neg, E, F, G, K] using hbound
  have hsq := pow_le_pow_left₀ (apply_nonneg N _) hres 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  simpa only [E, F, N, opNorm_toEuclideanLin] using hsq

/-- The unsquared deterministic range-finder bound in the spectral norm: if `A_k Ω R = A_k`, then
`‖A - P A‖ ≤ σ_k + ‖(A - A_k) Ω R‖`, where `A_k = truncSVD A k`,
`P = rangeProj (A * Ω)`, and `σ_k` is the singular value indexed from zero. -/
theorem rangeFinder_error_le_add (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜)
    (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ≤
      (toEuclideanLin A).singularValues k + ‖(A - truncSVD A k) * Ω * R‖ := by
  rw [← l2_opNorm_sub_truncSVD]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    (Real.le_sqrt_of_sq_le (rangeFinder_error_le A k Ω R hR)).trans
      (Real.sqrt_add_le_add_sqrt _ _)

end L2

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **The deterministic range-finder bound** in the Frobenius norm: if `A_k Ω R = A_k` for
`A_k = truncSVD A k`, then `‖A - P A‖_F² ≤ ∑_{i ≥ k} σᵢ² + ‖(A - A_k) Ω R‖_F²`, where `P` is the
orthogonal projector onto the range of `A Ω` and the singular values are indexed from zero. -/
theorem rangeFinder_error_le_frobenius (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜)
    (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤ tailSq A k + ‖(A - truncSVD A k) * Ω * R‖ ^ 2 := by
  let N := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
    (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
  set K := (toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) < k}
  set E := toEuclideanLin (A - truncSVD A k)
  set F := toEuclideanLin ((A - truncSVD A k) * Ω * R)
  have hEQ : E ∘ₗ K.starProjection.toLinearMap = 0 :=
    toEuclideanLin_sub_truncSVD_comp_starProjection A k
  have hQE : K.starProjection.toLinearMap ∘ₗ E.adjoint = 0 := by
    simpa only [LinearMap.adjoint_comp, K.starProjection_isSymmetric.adjoint_eq,
      map_zero] using congrArg LinearMap.adjoint hEQ
  have horth : RCLike.re (LinearMap.trace 𝕜 _
      (E.adjoint ∘ₗ (-(F ∘ₗ K.starProjection.toLinearMap)))) = 0 := by
    have htrace : LinearMap.trace 𝕜 _ (E.adjoint ∘ₗ (-(F ∘ₗ K.starProjection.toLinearMap))) =
        -LinearMap.trace 𝕜 _ ((K.starProjection.toLinearMap ∘ₗ E.adjoint) ∘ₗ F) := by
      rw [LinearMap.comp_neg, map_neg, ← LinearMap.comp_assoc,
        LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
    rw [htrace]
    simp [hQE]
  have hpyth := TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_add_of_re_trace_adjoint_comp_eq_zero
    horth
  rw [← frobenius_norm_sub_truncSVD_sq, ← frobenius_toEuclideanLin,
    ← frobenius_toEuclideanLin, ← frobenius_toEuclideanLin,
    toEuclideanLin_sub_rangeProj_mul_eq_of_truncSVD A k Ω R hR]
  calc
    _ ≤ N (E - F ∘ₗ K.starProjection.toLinearMap) ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg N _) (N.map_starProjection_comp_le _ _) 2
    _ = N E ^ 2 + N (F ∘ₗ K.starProjection.toLinearMap) ^ 2 := by
      simpa only [sub_eq_add_neg, map_neg_eq_map] using hpyth
    _ ≤ N E ^ 2 + N F ^ 2 :=
      add_le_add le_rfl (pow_le_pow_left₀ (apply_nonneg N _)
        (N.map_comp_starProjection_le K F) 2)

end Frobenius

end Matrix
