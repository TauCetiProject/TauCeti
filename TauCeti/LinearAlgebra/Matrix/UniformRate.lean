/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Centering
public import TauCeti.LinearAlgebra.Matrix.Metzler
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# The uniform rate matrix

On a finite set `S` with `n` elements, the uniform rate matrix `Matrix.uniformRate S` is
`J - n • 1`, where `J` is the matrix of ones. Its off-diagonal entries are `1` and its diagonal
entries `1 - n`, so it is the Q-matrix of the continuous-time chain that jumps at rate `1` from
every state to every other state (`Matrix.isQMatrix_uniformRate`). Multiples `β • (J - n • 1)`
are the rates of the uniform noising chain of discrete-state diffusion models. As a matrix it is
minus the Laplacian of the complete graph on `S` (`Matrix.uniformRate_eq_neg_lapMatrix_top`);
the name records its role as a rate matrix.

The uniform rate matrix is `-n` times the centering matrix `1 - n⁻¹ • J`
(`Matrix.uniformRate_eq_neg_smul_centeringMatrix`), which is idempotent; this gives its
propagators in closed form, see `TauCeti/Probability/MarkovChain/UniformRates.lean`.

## References

* A. Campbell et al., *A continuous time framework for discrete denoising models*,
  NeurIPS 2022, arXiv:2205.14987v2, §4.1, pp. 4–5 (the uniform rates `β(t) (J - n • 1)`).
-/

public section

namespace Matrix

variable (S : Type*) [Fintype S] [DecidableEq S]

/-- The uniform rate matrix `J - n • 1` on a finite set with `n` elements, where `J` is the
matrix of ones: the rates of the chain that jumps at rate `1` to every other state. -/
noncomputable def uniformRate : Matrix S S ℝ :=
  of (fun _ _ ↦ 1) - (Fintype.card S : ℝ) • 1

/-- The uniform rate matrix is `J - n • 1`. -/
theorem uniformRate_def :
    uniformRate S = of (fun _ _ ↦ 1) - (Fintype.card S : ℝ) • 1 := (rfl)

variable {S}

/-- Off the diagonal, every jump of the uniform rate matrix has rate `1`. -/
@[simp]
theorem uniformRate_apply_of_ne {i j : S} (hij : i ≠ j) : uniformRate S i j = 1 := by
  simp [uniformRate_def, one_apply_ne hij]

/-- The diagonal entries of the uniform rate matrix are `1 - n`. -/
@[simp]
theorem uniformRate_apply_self (i : S) : uniformRate S i i = 1 - Fintype.card S := by
  simp [uniformRate_def]

variable (S)

/-- The uniform rate matrix is `-n` times the centering matrix `1 - n⁻¹ • J`. -/
theorem uniformRate_eq_neg_smul_centeringMatrix :
    uniformRate S = -(Fintype.card S : ℝ) • centeringMatrix S := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact Subsingleton.elim _ _
  have hn : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [uniformRate_def, centeringMatrix_def, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hn,
    neg_smul, neg_smul, one_smul, sub_neg_eq_add, neg_add_eq_sub]

/-- The uniform rate matrix is minus the Laplacian matrix of the complete graph. -/
theorem uniformRate_eq_neg_lapMatrix_top :
    uniformRate S = -(⊤ : SimpleGraph S).lapMatrix ℝ := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [Matrix.natCast_apply]
  · simp [h, Matrix.natCast_apply]

/-- The uniform rate matrix is a Q-matrix: its off-diagonal entries are `1` and its rows sum
to zero. -/
theorem isQMatrix_uniformRate : (uniformRate S).IsQMatrix := by
  refine isQMatrix_iff_isMetzler_and_mulVec_one_eq_zero.2
    ⟨isMetzler_iff.2 fun i j hij ↦ by simp [hij], ?_⟩
  rw [uniformRate_eq_neg_smul_centeringMatrix, smul_mulVec,
    show (1 : S → ℝ) = fun _ ↦ 1 from rfl, centeringMatrix_mulVec_const, smul_zero]

end Matrix
