/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Hautus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Control.KalmanDecomposition
import TauCeti.LinearAlgebra.Matrix.Control.Pole.Shifting

/-!
# Stabilizability with poles in a prescribed set

For a system over a field `K`, let `s` be a set in a field extension `L` containing the image
of some `a : K`. Surjectivity of the Hautus matrix outside `s` forces the spectrum of the
uncontrollable block in the Kalman decomposition to lie in `s`. Pole placement then moves
every controllable pole to `a`.

## Main result

* `Matrix.exists_spectrum_add_mul_subset_iff` characterizes when feedback over `K` puts the
  closed-loop spectrum over `L` in `s` by surjectivity of the Hautus matrix outside `s`.

## References

* M. L. J. Hautus, *Controllability and observability conditions of linear autonomous systems*,
  Indag. Math. **31** (1969), 443–448, for the eigenvalue test.
* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Proposition 5.5.6 (3–4) and Exercise 5.5.7 for the
  stabilizability test, generalized here to a prescribed set of poles.
-/

public section

namespace Matrix

variable {K n m : Type*} [Fintype n] [DecidableEq n]

open Polynomial in
/-- **Hautus test for a prescribed set of poles.** If `s` contains the image of a point of
`K`, some feedback over `K` places the closed-loop spectrum over `L` in `s` exactly when the
Hautus matrix is surjective at every scalar of `L` outside `s`. -/
theorem exists_spectrum_add_mul_subset_iff {L : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype m] (A : Matrix n n K) (B : Matrix n m K) (s : Set L)
    (hs : ∃ a : K, algebraMap K L a ∈ s) :
    (∃ F : Matrix m n K, spectrum L ((A + B * F).map (algebraMap K L)) ⊆ s) ↔
      ∀ μ ∉ s, Function.Surjective
        (fromCols (μ • 1 - A.map (algebraMap K L)) (B.map (algebraMap K L))).mulVec := by
  let φ := algebraMap K L
  constructor
  · rintro ⟨F, hF⟩ μ hμ
    apply mulVec_fromCols_surjective_of_notMem_spectrum_add_mul (F := F.map φ)
    rw [← Matrix.map_mul, ← Matrix.map_add _ (map_add _)]
    exact Set.notMem_subset hF hμ
  intro hsurj
  obtain ⟨r, _, e, P, A₁₁, A₁₂, A₂₂, B₁, -, hA, hB, hc, -⟩ := exists_kalmanDecomposition A B
  -- Place all controllable poles at the chosen point and extend the feedback by zero.
  obtain ⟨a, ha⟩ := hs
  obtain ⟨G, hG⟩ := (isControllable_iff_forall_exists_charpoly _ _).mp hc ((X - C a) ^ r)
    ((monic_X_sub_C a).pow r) (by simp [natDegree_pow])
  let H := reindex (α := K) (Equiv.refl m) e.symm
  let F := H.symm (fromCols G 0) * (↑P⁻¹ : Matrix n n K)
  have hF : H (F * (P : Matrix n n K)) = fromCols G 0 := by
    simp only [F, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Equiv.apply_symm_apply]
  refine ⟨F, fun μ hμ ↦ ?_⟩
  -- A closed-loop eigenvalue is a root of one of the two block polynomials.
  simp only [mem_spectrum_iff_isRoot_charpoly, charpoly_map,
    charpoly_add_mul_eq_of_reindex_eq_fromBlocks hA hB hF, hG, Polynomial.map_mul,
    Polynomial.root_mul] at hμ
  rcases hμ with hμ | hμ
  · simp only [IsRoot.def, eval_map, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C] at hμ
    rwa [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hμ)]
  -- The Hautus map descends to μI − A₂₂ on the uncontrollable quotient.
  by_contra h
  obtain ⟨Q, S, hQS, hQA, hQB⟩ := exists_projection_of_reindex_eq_fromBlocks hA hB
  refine notMem_spectrum_of_mulVec_fromCols_surjective (Q := Q.map φ) (D := A₂₂.map φ)
    ?_ ?_ ?_ (hsurj μ h) ?_
  · exact mulVec_surjective_iff_exists_right_inverse.mpr ⟨S.map φ, Q.map_mul_map_eq_one φ hQS⟩
  · rw [← Matrix.map_mul, hQA, Matrix.map_mul]
  · rw [← Matrix.map_mul, hQB, Matrix.map_zero _ (map_zero _)]
  · rwa [mem_spectrum_iff_isRoot_charpoly, charpoly_map]

end Matrix
