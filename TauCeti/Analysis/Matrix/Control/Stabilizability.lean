/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PositivelyStable
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
import TauCeti.LinearAlgebra.Matrix.Control.Hautus
import TauCeti.LinearAlgebra.Matrix.Control.KalmanDecomposition
import TauCeti.LinearAlgebra.Matrix.Control.Pole.Shifting

/-!
# Stabilizability by state feedback

For a real system `(A, B)`, the Hautus test for stabilizability
(`Matrix.exists_isHurwitz_add_mul_iff`) asks for full row rank of `[μI − A, B]` throughout the
closed right half-plane. This includes the imaginary axis because even a purely imaginary
uncontrollable mode prevents decay.

In the Kalman decomposition, the rank condition forces every eigenvalue of the uncontrollable
block to have negative real part. Pole placement moves all the controllable poles to `−1`.

## References

* M. L. J. Hautus, *Controllability and observability conditions of linear autonomous systems*,
  Indag. Math. **31** (1969), 443–448, for the eigenvalue test.
* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Proposition 5.5.6 (3–4), Exercise 5.5.7 (the rank test for
  stabilizability) and Lemma/Exercise 3.3.10.
-/

public section

open Polynomial

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Hautus test for stabilizability.** Some real state feedback makes `A + B * F` Hurwitz
if and only if `[μI − A, B]` has full row rank for every complex `μ` with nonnegative real part. -/
theorem exists_isHurwitz_add_mul_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (∃ F : Matrix m n ℝ, IsHurwitz (A + B * F)) ↔
      ∀ μ : ℂ, 0 ≤ μ.re →
        (fromCols (μ • 1 - A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))).rank =
          Fintype.card n := by
  let φ := algebraMap ℝ ℂ
  simp_rw [← mulVec_surjective_iff_rank_eq_card]
  constructor
  · rintro ⟨F, hF⟩ μ hμ
    have hu : μ ∉ spectrum ℂ ((A + B * F).map φ) := fun h ↦ hμ.not_gt (hF.re_neg h)
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul] at hu
    exact mulVec_fromCols_surjective_of_notMem_spectrum_add_mul hu
  intro hrank
  obtain ⟨r, s, e, P, A₁₁, A₁₂, A₂₂, B₁, -, hA, hB, hc, -⟩ := exists_kalmanDecomposition A B
  -- Place all controllable poles at -1 and extend the feedback by zero.
  obtain ⟨G, hG⟩ := (isControllable_iff_forall_exists_charpoly _ _).mp hc _
    ((monic_X_add_C 1).pow _) (natDegree_pow_X_add_C _ _)
  let H := reindex (α := ℝ) (Equiv.refl m) e.symm
  let F := H.symm (fromCols G 0) * (↑P⁻¹ : Matrix n n ℝ)
  have hF : H (F * (P : Matrix n n ℝ)) = fromCols G 0 := by
    simp only [F, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Equiv.apply_symm_apply]
  refine ⟨F, isHurwitz_iff.mpr fun μ hμ ↦ ?_⟩
  -- A closed-loop eigenvalue is a root of one of the two block polynomials.
  simp only [mem_spectrum_iff_isRoot_charpoly, charpoly_map,
    charpoly_add_mul_eq_of_reindex_eq_fromBlocks hA hB hF, hG, Polynomial.map_mul,
    Polynomial.root_mul] at hμ
  rcases hμ with hμ | hμ
  · simp only [IsRoot.def, Polynomial.map_pow, Polynomial.map_add, map_X, map_one,
      eval_pow, eval_add, eval_X] at hμ
    rw [eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hμ)]
    simp
  -- The Hautus map descends to μI − A₂₂ on the uncontrollable quotient.
  by_contra! h
  obtain ⟨Q, S, hQS, hQA, hQB⟩ := exists_projection_of_reindex_eq_fromBlocks hA hB
  have hQ : Function.Surjective (Q.map φ).mulVec :=
    mulVec_surjective_iff_exists_right_inverse.mpr ⟨S.map φ, Q.map_mul_map_eq_one φ hQS⟩
  refine notMem_spectrum_of_mulVec_fromCols_surjective (D := A₂₂.map φ) hQ ?_ ?_
    (hrank μ h) ?_
  · exact (TauCeti.gradedMatrix_map_mul_map_eq_map_mul_map hQA.symm φ).symm
  · rw [← Matrix.map_mul, hQB, Matrix.map_zero _ (map_zero _)]
  · rwa [mem_spectrum_iff_isRoot_charpoly, charpoly_map]

end Matrix
