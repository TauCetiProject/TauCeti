/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SchurStable
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.DiscreteLyapunov
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Stein

/-!
# The Stein equation for real matrices

For the iteration `x (k + 1) = A x k`, the Stein equation `Aᵀ * P * A - P = -Q` says that
the quadratic form of `P` decreases by the quadratic form of `Q` in one step.

When `A` is Schur stable, summing those decrements along each orbit gives the solution
`P = ∑' k, Aᵀ ^ k * Q * A ^ k`. The series converges even for nonsymmetric `Q`. The positivity
and stability implications then follow from the discrete Lyapunov inequalities.

## Main results

* `Matrix.IsSchurStable.stein_eq_iff`: the series gives the unique solution.
* `Matrix.isSchurStable_iff_forall_posDef_exists_posDef`: Schur stability is equivalent to
  existence of a positive definite solution for every positive definite `Q`.

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Lemma/Exercise 5.7.19, p. 231.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

section

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpContinuousStar

/-- The series defining the solution of the Stein equation converges for every right-hand
side, without a symmetry or positivity assumption. -/
theorem IsSchurStable.summable_transpose_pow_mul_mul_pow (hA : A.IsSchurStable)
    (Q : Matrix n n ℝ) : Summable fun k : ℕ ↦ Aᵀ ^ k * Q * A ^ k := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using!
    hA.isTopologicallyNilpotent.summable_star_pow_mul_mul_pow Q

/-- For a Schur stable matrix, the Stein equation has a unique solution given by a series. -/
theorem IsSchurStable.stein_eq_iff (hA : A.IsSchurStable) (P Q : Matrix n n ℝ) :
    Aᵀ * P * A - P = -Q ↔ P = ∑' k : ℕ, Aᵀ ^ k * Q * A ^ k := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using!
    hA.isTopologicallyNilpotent.star_mul_mul_sub_eq_neg_iff P Q

end

omit [DecidableEq n] in
private theorem stein_eq_iff_sub_conjTranspose_mul_mul {P Q : Matrix n n ℝ} :
    Aᵀ * P * A - P = -Q ↔ P - Aᴴ * P * A = Q := by
  rw [conjTranspose_eq_transpose_of_trivial, ← neg_sub, neg_inj]

/-- **Stein's theorem.** A real matrix is Schur stable if and only if every positive definite
right-hand side admits a positive definite solution of the Stein equation. -/
theorem isSchurStable_iff_forall_posDef_exists_posDef (A : Matrix n n ℝ) :
    A.IsSchurStable ↔
      ∀ Q : Matrix n n ℝ, Q.PosDef → ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P * A - P = -Q := by
  constructor
  · intro hA Q hQ
    have h := (hA.stein_eq_iff _ Q).mpr rfl
    refine ⟨_, ?_, h⟩
    apply hA.isTopologicallyNilpotent.posDef_of_posDef_sub_conjTranspose_mul_mul
    rwa [stein_eq_iff_sub_conjTranspose_mul_mul.mp h]
  · intro h
    obtain ⟨P, hP, he⟩ := h 1 PosDef.one
    apply isSchurStable_iff_isTopologicallyNilpotent.mpr
    apply isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul hP.posSemidef
    rw [stein_eq_iff_sub_conjTranspose_mul_mul.mp he]
    exact PosDef.one

end Matrix
