/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Monotonicity of the sorted eigenvalues of Hermitian matrices

Domination of quadratic forms gives domination of the decreasingly sorted eigenvalues
(`Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_of_forall_re_le`). In particular, the
sorted eigenvalues are monotone in the Loewner order
(`Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_of_le`). These are transfers of
`LinearMap.IsSymmetric.eigenvalue_mono` along `Matrix.toEuclideanLin`. Finally, `c • 1 ≤ A`
exactly when every eigenvalue of `A` is at least `c`
(`Matrix.IsHermitian.posSemidef_sub_smul_one_iff`).

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Corollary 7.7.4.
-/

public section

open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}

/-- **Monotonicity of the sorted eigenvalues in the quadratic form.** If
`re (x* A x) ≤ re (x* B x)` for every vector `x`, then `λₖ(A) ≤ λₖ(B)` for every `k`. -/
theorem IsHermitian.eigenvalues₀_le_eigenvalues₀_of_forall_re_le (hA : A.IsHermitian)
    (hB : B.IsHermitian)
    (h : ∀ x : ι → 𝕜, RCLike.re (star x ⬝ᵥ A *ᵥ x) ≤ RCLike.re (star x ⬝ᵥ B *ᵥ x))
    (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  rw [hA.eigenvalues₀_eq_eigenvalues, hB.eigenvalues₀_eq_eigenvalues]
  refine LinearMap.IsSymmetric.eigenvalue_mono _ _ _ (fun x ↦ ?_) k
  simpa only [re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec] using h x.ofLp

/-- A uniform lower bound on the Rayleigh quotient of a Hermitian matrix is a lower
bound on every sorted eigenvalue. -/
theorem IsHermitian.le_eigenvalues₀_of_forall_le_re (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ x : ι → 𝕜, c * RCLike.re (star x ⬝ᵥ x) ≤ RCLike.re (star x ⬝ᵥ A *ᵥ x))
    (k : Fin (Fintype.card ι)) : c ≤ hA.eigenvalues₀ k := by
  rw [← hA.eigenvalues_apply_equivOfCardEq, hA.eigenvalues_eq]
  let j : ι := Fintype.equivOfCardEq (Fintype.card_fin _) k
  have hu := h (hA.eigenvectorBasis j)
  rw [dotProduct_comm (star _), ← EuclideanSpace.inner_eq_star_dotProduct,
    ← norm_sq_eq_re_inner, hA.eigenvectorBasis.orthonormal.1 j, one_pow, mul_one] at hu
  exact hu

/-- **Loewner monotonicity of the sorted eigenvalues.** If `A ≤ B` in the Loewner order, that is
`B - A` is positive semidefinite, then `λₖ(A) ≤ λₖ(B)` for every `k` (Horn–Johnson,
Corollary 7.7.4). -/
theorem IsHermitian.eigenvalues₀_le_eigenvalues₀_of_le (hA : A.IsHermitian) (h : A ≤ B)
    (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤
      (isHermitian_iff_isSelfAdjoint.mpr
        ((IsSelfAdjoint.iff_of_le h).mp hA.isSelfAdjoint)).eigenvalues₀ k := by
  refine hA.eigenvalues₀_le_eigenvalues₀_of_forall_re_le
    (isHermitian_iff_isSelfAdjoint.mpr ((IsSelfAdjoint.iff_of_le h).mp hA.isSelfAdjoint))
    (fun x ↦ ?_) k
  have hx := (le_iff.1 h).re_dotProduct_nonneg x
  rw [sub_mulVec, dotProduct_sub, map_sub] at hx
  linarith

/-- **Shifted positive semidefiniteness from below.** For a Hermitian matrix `A` and a real `c`,
the matrix `A - c • 1` is positive semidefinite, that is `c • 1 ≤ A` in the Loewner order, exactly
when every eigenvalue of `A` is at least `c`. -/
theorem IsHermitian.posSemidef_sub_smul_one_iff (hA : A.IsHermitian) (c : ℝ) :
    (A - c • (1 : Matrix ι ι 𝕜)).PosSemidef ↔ ∀ i, c ≤ hA.eigenvalues₀ i := by
  have hB : (A + (-c) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    hA.add (isHermitian_one.smul (IsSelfAdjoint.all _))
  rw [sub_eq_add_neg, ← neg_smul, hB.posSemidef_iff_eigenvalues₀_nonneg,
    hA.eigenvalues₀_add_smul_one (-c) hB]
  simp only [Pi.add_apply, ← sub_eq_add_neg, sub_nonneg]

end Matrix
