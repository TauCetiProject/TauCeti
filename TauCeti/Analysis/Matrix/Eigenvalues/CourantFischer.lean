/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The Courant–Fischer theorem for Hermitian matrices

For a Hermitian matrix `A` indexed by a finite type `ι`, with decreasingly sorted eigenvalues
`λ₀ ≥ ⋯ ≥ λₙ₋₁` (`Matrix.IsHermitian.eigenvalues₀`, `n = card ι`), and the quadratic form
`x ↦ re (x* A x)` on the Euclidean space `EuclideanSpace 𝕜 ι`:

* `λₖ = max_{dim V = k + 1} min_{x ∈ V, ‖x‖ = 1} re (x* A x)` (max-min form);
* `λₖ = min_{dim V = n - k} max_{x ∈ V, ‖x‖ = 1} re (x* A x)` (min-max form);
* if `re (x* A x) ≤ re (x* B x)` for all `x`, in particular if `A ≤ B` in the Loewner order,
  then `λₖ(A) ≤ λₖ(B)` for every `k` (Loewner monotonicity).

These are the operator statements `LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner`,
`LinearMap.IsSymmetric.eigenvalues_eq_iInf_iSup_re_inner` and
`LinearMap.IsSymmetric.eigenvalue_mono` for the Euclidean operator `Matrix.toEuclideanLin A`,
whose sorted eigenvalues are by definition those of `A`.

## Main results

* `Matrix.IsHermitian.eigenvalues₀_eq_iSup_iInf`: the max-min form.
* `Matrix.IsHermitian.eigenvalues₀_eq_iInf_iSup`: the min-max form.
* `Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_of_forall_re_le`: domination of the quadratic
  forms gives domination of the sorted eigenvalues.
* `Matrix.IsHermitian.of_le`: a matrix above a Hermitian matrix in the Loewner order is
  Hermitian.
* `Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_of_le`: Loewner monotonicity.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 4.2.6 and Corollary 7.7.4.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem A.7.
-/

public section

open Module (finrank)
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}

/-- **Courant–Fischer, max-min form, for Hermitian matrices.** The `k`-th sorted eigenvalue is
the supremum, over the subspaces `V` of dimension `k + 1` of the Euclidean space, of the infimum
of `re (x* A x)` over the unit vectors `x` of `V`. -/
theorem IsHermitian.eigenvalues₀_eq_iSup_iInf (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k =
      ⨆ V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 ι) // finrank 𝕜 V = (k : ℕ) + 1},
        ⨅ x : {x : EuclideanSpace 𝕜 ι // x ∈ (V : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1},
          RCLike.re (star (x : EuclideanSpace 𝕜 ι).ofLp ⬝ᵥ A *ᵥ (x : EuclideanSpace 𝕜 ι).ofLp) := by
  rw [hA.eigenvalues₀_eq_eigenvalues,
    (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_iSup_iInf_re_inner]
  simp_rw [re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]

/-- **Courant–Fischer, min-max form, for Hermitian matrices.** The `k`-th sorted eigenvalue is
the infimum, over the subspaces `V` of dimension `card ι - k` of the Euclidean space, of the
supremum of `re (x* A x)` over the unit vectors `x` of `V`. -/
theorem IsHermitian.eigenvalues₀_eq_iInf_iSup (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k =
      ⨅ V : {V : Submodule 𝕜 (EuclideanSpace 𝕜 ι) // finrank 𝕜 V = Fintype.card ι - k},
        ⨆ x : {x : EuclideanSpace 𝕜 ι // x ∈ (V : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1},
          RCLike.re (star (x : EuclideanSpace 𝕜 ι).ofLp ⬝ᵥ A *ᵥ (x : EuclideanSpace 𝕜 ι).ofLp) := by
  rw [hA.eigenvalues₀_eq_eigenvalues,
    (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_iInf_iSup_re_inner]
  simp_rw [re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec]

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

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix above a Hermitian matrix in the Loewner order is Hermitian: `B = A + (B - A)` with
`B - A` positive semidefinite. -/
theorem IsHermitian.of_le (hA : A.IsHermitian) (h : A ≤ B) : B.IsHermitian := by
  simpa only [add_sub_cancel] using hA.add (le_iff.1 h).isHermitian

/-- **Loewner monotonicity of the sorted eigenvalues.** If `A ≤ B` in the Loewner order, that is
`B - A` is positive semidefinite, then `λₖ(A) ≤ λₖ(B)` for every `k` (Horn–Johnson,
Corollary 7.7.4). -/
theorem IsHermitian.eigenvalues₀_le_eigenvalues₀_of_le (hA : A.IsHermitian) (h : A ≤ B)
    (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ (hA.of_le h).eigenvalues₀ k := by
  refine hA.eigenvalues₀_le_eigenvalues₀_of_forall_re_le (hA.of_le h) (fun x ↦ ?_) k
  have hx := (le_iff.1 h).re_dotProduct_nonneg x
  rw [sub_mulVec, dotProduct_sub, map_sub] at hx
  linarith

end Matrix
