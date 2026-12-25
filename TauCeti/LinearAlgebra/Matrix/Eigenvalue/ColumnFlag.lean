/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.SubspaceIteration.Basic
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.QRIteration
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Basis.Triangular

/-!
# Column flags of the QR algorithm

Let `B`, `Q`, `R` be the iterates and factors of a QR iteration started at a square matrix `A`,
and let `P k = Q 0 * ⋯ * Q (k - 1)` be the accumulated unitary factor. Since `A ^ k = P k * U k`
with `U k` upper triangular, and an upper triangular matrix maps the span of the first `j`
coordinate vectors onto itself as soon as it is injective there, the first `j` columns of `P k`
span the image under `A ^ k` of the first `j` coordinate vectors whenever `A ^ k` is injective on
that span; in particular for every `j ≤ n` when `A` is nonsingular. So the QR algorithm carries out
subspace iteration on the whole standard flag at once. Some injectivity is needed: for
`A = diag(0, 1)` the image of the first coordinate line under `A` is `0`, while the first column
of `P 1` spans a line.

Subspace iteration then gives the convergence of the column flags. Let `A` be complex, let
`α > 0`, and suppose that exactly `j` eigenvalues of `A`, counted with algebraic multiplicity,
have modulus at least `α`, that the others have modulus less than `r * α`, and that the span of
the first `j` coordinate vectors meets the subdominant invariant subspace of `A` at level `α` only
in `0`. Then the projection gap between the span of the first `j` columns of `P k` and the
dominant invariant subspace of `A` at level `α` is `O(r ^ k)`. No nonsingularity of `A` is needed
here: the kernel of `A ^ k` lies in the subdominant subspace.

## Main results

* `TauCeti.IsQRIteration.span_accumulatedQ_cols_of_disjoint_ker`: the span of the first `j`
  columns of `P k` is the image under `A ^ k` of the first `j` coordinate vectors when `A ^ k` is
  injective on their span.
* `TauCeti.IsQRIteration.span_accumulatedQ_cols`: for nonsingular `A`, the column flags of `P k`
  are the images under `A ^ k` of the standard flag.
* `TauCeti.IsQRIteration.exists_projectionGap_span_accumulatedQ_cols_dominantSubspace_le`: the
  column flags converge to the dominant invariant subspace, with projection gap `O(r ^ k)`.

## References

* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 4.8 and its proof,
  p. 158.
* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (6.6.4.6), p. 418.
* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 28, p. 215.
-/

public section

namespace TauCeti

open Matrix Module

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- **Column flags of the QR algorithm.** If `A ^ k` is injective on the span of the first `j`
coordinate vectors, the first `j` columns of the accumulated unitary factor
`P k = Q 0 * ⋯ * Q (k - 1)` of a QR iteration started at `A` span the image under `A ^ k` of the
first `j` coordinate vectors. -/
theorem IsQRIteration.span_accumulatedQ_cols_of_disjoint_ker {A : Matrix (Fin n) (Fin n) 𝕜}
    {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜} (h : IsQRIteration A B Q R) {k j : ℕ} (hj : j ≤ n)
    (hk : Disjoint (Submodule.span 𝕜 (Set.range fun i : Fin j ↦
        (EuclideanSpace.single (Fin.castLE hj i) (1 : 𝕜))))
      (LinearMap.ker (A ^ k).toEuclideanLin)) :
    Submodule.span 𝕜 (Set.range fun i : Fin j ↦
        (accumulatedQ Q k).toEuclideanLin (EuclideanSpace.single (Fin.castLE hj i) 1)) =
      (Submodule.span 𝕜 (Set.range fun i : Fin j ↦
        (EuclideanSpace.single (Fin.castLE hj i) (1 : 𝕜)))).map (A ^ k).toEuclideanLin := by
  set b := (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
  have hV : Submodule.span 𝕜 (Set.range fun i : Fin j ↦
      (EuclideanSpace.single (Fin.castLE hj i) (1 : 𝕜))) = b.flag ⟨j, Nat.lt_succ_of_le hj⟩ := by
    simp [b, Basis.flag_eq_span_range_castLE b hj]
  have hP : (A ^ k).toEuclideanLin =
      (toLin b b (accumulatedQ Q k)).comp (toLin b b (accumulatedR R k)) := by
    rw [toEuclideanLin_eq_toLin_orthonormal, h.pow_eq_accumulatedQ_mul_accumulatedR,
      toLin_mul b b b]
  rw [hV, hP] at hk
  rw [Set.range_comp' (accumulatedQ Q k).toEuclideanLin, ← Submodule.map_span, hV, hP,
    Submodule.map_comp, (h.isUpperTriangular_accumulatedR k).map_toLin_flag_of_disjoint_ker b
      (hk.mono_right (LinearMap.ker_le_ker_comp _ _)), toEuclideanLin_eq_toLin_orthonormal]

/-- **Column flags of the QR algorithm.** For nonsingular `A`, the first `j` columns of the
accumulated unitary factor `P k = Q 0 * ⋯ * Q (k - 1)` of a QR iteration span the image under
`A ^ k` of the first `j` coordinate vectors, for every `j ≤ n`. -/
theorem IsQRIteration.span_accumulatedQ_cols {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.det ≠ 0)
    {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜} (h : IsQRIteration A B Q R) (k j : ℕ) (hj : j ≤ n) :
    Submodule.span 𝕜 (Set.range fun i : Fin j ↦
        (accumulatedQ Q k).toEuclideanLin (EuclideanSpace.single (Fin.castLE hj i) 1)) =
      (Submodule.span 𝕜 (Set.range fun i : Fin j ↦
        (EuclideanSpace.single (Fin.castLE hj i) (1 : 𝕜)))).map (A ^ k).toEuclideanLin := by
  refine h.span_accumulatedQ_cols_of_disjoint_ker hj ?_
  rw [toEuclideanLin_eq_toLin_orthonormal,
    ker_toLin_eq_bot _ _ (by rw [det_pow]; exact (isUnit_iff_ne_zero.2 hA).pow k)]
  exact disjoint_bot_right

/-- **Convergence of the column flags of the QR algorithm.** Let `A` be a complex square matrix
and `α > 0`. Suppose that exactly `j` eigenvalues of `A`, counted with algebraic multiplicity, have
modulus at least `α`, that every other eigenvalue has modulus less than `r * α`, and that the span
of the first `j` coordinate vectors meets the subdominant invariant subspace of `A` at level `α`
only in `0`. Then for every QR iteration started at `A`, the projection gap between the span of the
first `j` columns of the accumulated unitary factor `P k = Q 0 * ⋯ * Q (k - 1)` and the dominant
invariant subspace of `A` at level `α` is at most `C * r ^ k` for a constant `C`. -/
theorem IsQRIteration.exists_projectionGap_span_accumulatedQ_cols_dominantSubspace_le
    {A : Matrix (Fin n) (Fin n) ℂ} {B Q R : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (h : IsQRIteration A B Q R) {α r : ℝ} (hα : 0 < α) {j : ℕ} (hj : j ≤ n)
    (hcard : Multiset.card (A.charpoly.roots.filter fun μ ↦ α ≤ ‖μ‖) = j)
    (hr : ∀ μ ∈ A.charpoly.roots, ‖μ‖ < α → ‖μ‖ < r * α)
    (hW : Disjoint (Submodule.span ℂ (Set.range fun i : Fin j ↦
        (EuclideanSpace.single (Fin.castLE hj i) (1 : ℂ))))
      (Module.End.subdominantSubspace A.toEuclideanLin α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      Submodule.projectionGap (Submodule.span ℂ (Set.range fun i : Fin j ↦
          (accumulatedQ Q k).toEuclideanLin (EuclideanSpace.single (Fin.castLE hj i) 1)))
        (Module.End.dominantSubspace A.toEuclideanLin α) ≤ C * r ^ k := by
  have hchar : A.toEuclideanLin.charpoly = A.charpoly := by
    rw [toEuclideanLin_eq_toLin_orthonormal,
      ← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun (Fin n) ℂ).toBasis,
      LinearMap.toMatrix_toLin]
  set T : Module.End ℂ (EuclideanSpace ℂ (Fin n)) := A.toEuclideanLin
  set W := Submodule.span ℂ (Set.range fun i : Fin j ↦
    (EuclideanSpace.single (Fin.castLE hj i) (1 : ℂ)))
  have hdim : finrank ℂ W = finrank ℂ (T.dominantSubspace α) := by
    have hli : LinearIndependent ℂ fun i : Fin j ↦
        (EuclideanSpace.single (Fin.castLE hj i) (1 : ℂ)) := by
      simpa [Function.comp_def] using
        (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.linearIndependent.comp _
          (Fin.castLE_injective hj)
    rw [T.finrank_dominantSubspace, hchar, hcard, finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨C, hC, hgap⟩ := T.exists_projectionGap_map_pow_dominantSubspace_le hα
    (fun μ hμ ↦ hr μ <| by
      rw [← hchar, Polynomial.mem_roots T.charpoly_monic.ne_zero]
      exact (T.hasEigenvalue_iff_isRoot_charpoly μ).1 hμ) W hdim hW
  refine ⟨C, hC, fun k ↦ ?_⟩
  -- The kernel of `A ^ k` lies in the generalized eigenspace of `0`, which is subdominant.
  have hker : LinearMap.ker (A ^ k).toEuclideanLin ≤ T.subdominantSubspace α := fun x hx ↦
    T.maxGenEigenspace_le_subdominantSubspace (μ := 0) (by rwa [norm_zero])
      ((Module.End.mem_maxGenEigenspace T 0 x).2 ⟨k, by simpa [T, ← toLpLin_pow] using hx⟩)
  rw [h.span_accumulatedQ_cols_of_disjoint_ker hj (hW.mono_right hker), toLpLin_pow]
  exact hgap k

end TauCeti
