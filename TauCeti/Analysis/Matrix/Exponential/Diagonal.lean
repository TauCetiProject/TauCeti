/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Diagonal and scalar matrix exponentials

The exponential of a real diagonal matrix is the diagonal matrix of the exponentials of its entries.

A real diagonal matrix with pairwise distinct entries can be an exponential only if every
entry is positive.
The distinctness assumption matters: repeated negative entries can have real matrix logarithms.
Over a Hausdorff topological ring with a rational algebra structure, the exponential of a scalar
matrix is the scalar exponential times the identity.

## Main results

* `Matrix.IsDiag.exp_eq_diagonal`: the exponential of a real diagonal matrix, entrywise.
* `Matrix.diag_pos_of_exp_eq_diagonal`: positivity of a diagonal exponential with distinct entries.
* `Matrix.exp_scalar`: `exp (scalar n β) = NormedSpace.exp β • 1`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, GTM 222
  (2015), Section 2.1, Propositions 2.1 and 2.3, for the matrix exponential.
* Mathlib, `Analysis/Normed/Algebra/MatrixExponential.lean`, for the diagonal exponential.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponential of a real diagonal matrix is the diagonal matrix of the exponentials of its
entries. -/
theorem IsDiag.exp_eq_diagonal {A : Matrix n n ℝ} (hA : A.IsDiag) :
    NormedSpace.exp A = diagonal fun i ↦ Real.exp (A i i) := by
  conv_lhs => rw [← hA.diagonal_diag, exp_diagonal]
  congr 1
  ext i
  simp [Real.exp_eq_exp_ℝ]

/-- A real diagonal exponential with pairwise distinct entries has strictly positive entries. -/
theorem diag_pos_of_exp_eq_diagonal (A : Matrix n n ℝ) {d : n → ℝ}
    (hd : Function.Injective d) (hA : NormedSpace.exp A = diagonal d) (i : n) : 0 < d i := by
  have hc : Commute (NormedSpace.exp A) A := (Commute.refl A).exp_left
  rw [hA] at hc
  rw [(TauCeti.isDiag_of_commute_diagonal hd hc).exp_eq_diagonal] at hA
  rw [← congrFun (diagonal_injective hA) i]
  exact Real.exp_pos (A i i)

/-- The exponential of a scalar matrix is the scalar exponential times the identity. -/
theorem exp_scalar {R : Type*} [Ring R] [Algebra ℚ R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (β : R) :
    NormedSpace.exp (scalar n β) = NormedSpace.exp β • (1 : Matrix n n R) := by
  rw [scalar_apply, exp_diagonal, smul_one_eq_diagonal]
  congr 1
  funext i
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  -- Powers and scalar multiples of a constant function are computed pointwise.
  change (∑' m : ℕ, (m.factorial : ℚ)⁻¹ • (fun _ : n ↦ β) ^ m) i =
    ∑' m : ℕ, (m.factorial : ℚ)⁻¹ • β ^ m
  let g : R →+ (n → R) :=
    { toFun := fun r _ ↦ r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hleft : Function.LeftInverse (fun f : n → R ↦ f i) g := fun _ ↦ rfl
  have hsum := hleft.map_tsum (L := .unconditional ℕ) (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • β ^ m)
    (continuous_pi fun _ ↦ continuous_id) (continuous_apply i)
  exact (congrFun hsum i).symm

end Matrix
