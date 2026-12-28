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
`LinearMap.IsSymmetric.eigenvalue_mono` along `Matrix.toEuclideanLin`. Uniform bounds
`c ‖x‖² ≤ re (x* A x)` or `re (x* A x) ≤ c ‖x‖²` bound every sorted eigenvalue from below or above
(`Matrix.IsHermitian.le_eigenvalues₀_of_forall_le_re`,
`Matrix.IsHermitian.eigenvalues₀_le_of_forall_re_le`). The eigenvalues indexed by
`ι` are monotone as well (`Matrix.IsHermitian.eigenvalues_le_eigenvalues_of_le`); in particular,
adding `c • u uᴴ` with `c ≥ 0` does not decrease any of them
(`Matrix.IsHermitian.eigenvalues_le_eigenvalues_add_smul_vecMulVec`).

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

/-- A uniform upper bound on the Rayleigh quotient of a Hermitian matrix is an upper
bound on every sorted eigenvalue. -/
theorem IsHermitian.eigenvalues₀_le_of_forall_re_le (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ x : ι → 𝕜, RCLike.re (star x ⬝ᵥ A *ᵥ x) ≤ c * RCLike.re (star x ⬝ᵥ x))
    (k : Fin (Fintype.card ι)) : hA.eigenvalues₀ k ≤ c := by
  rw [← hA.eigenvalues_apply_equivOfCardEq, hA.eigenvalues_eq]
  let j : ι := Fintype.equivOfCardEq (Fintype.card_fin _) k
  have hn : RCLike.re (star (hA.eigenvectorBasis j).ofLp ⬝ᵥ (hA.eigenvectorBasis j).ofLp) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, ← norm_sq_eq_re_inner,
      hA.eigenvectorBasis.orthonormal.1 j, one_pow]
  simpa [hn] using h (hA.eigenvectorBasis j)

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

/-- **Loewner monotonicity of the eigenvalues.** If `A ≤ B` in the Loewner order, then
`hA.eigenvalues i ≤ hB.eigenvalues i` for every index `i`. -/
theorem IsHermitian.eigenvalues_le_eigenvalues_of_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A ≤ B) (i : ι) : hA.eigenvalues i ≤ hB.eigenvalues i := by
  obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
  rw [hA.eigenvalues_apply_equivOfCardEq, hB.eigenvalues_apply_equivOfCardEq]
  exact hA.eigenvalues₀_le_eigenvalues₀_of_le h k

/-- **Weyl monotonicity for a rank-one perturbation.** Adding `c • u uᴴ` with `c ≥ 0` to a
Hermitian matrix does not decrease any of its eigenvalues. -/
theorem IsHermitian.eigenvalues_le_eigenvalues_add_smul_vecMulVec (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (u : ι → 𝕜) (hB : (A + (c : 𝕜) • vecMulVec u (star u)).IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ hB.eigenvalues i :=
  hA.eigenvalues_le_eigenvalues_of_le hB (le_add_of_nonneg_right
    ((posSemidef_vecMulVec_self_star u).smul (RCLike.ofReal_nonneg.2 hc)).nonneg) i

end Matrix
