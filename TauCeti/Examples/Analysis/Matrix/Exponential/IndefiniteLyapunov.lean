/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Indefinite
import TauCeti.LinearAlgebra.Matrix.Block.Spectrum
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Examples of the indefinite Lyapunov equation

A real matrix `A` has a complex eigenvalue of positive real part if and only if
`Aᵀ * P + P * A = c • P + Q` for some symmetric `P` that is positive at some vector, some `c > 0`
and some positive definite `Q` (`Matrix.exists_re_pos_iff_exists_lyapunov_eq_smul_add`). Three
matrices illustrate this, each with `c = 1` and `Q = 1`.

* The block diagonal matrix with blocks `!![0, 1; -1, 0]` and `1` has the eigenvalues `±i` and `1`
  (`TauCeti.IndefiniteLyapunovExample.spectrum_rotationSumOne`), and the block diagonal `P` with
  blocks `-1` and `1` solves the equation
  (`TauCeti.IndefiniteLyapunovExample.lyapunov_eq_rotationSumOne`). So eigenvalues on the
  imaginary axis are allowed.
* For `diag(1, 0)` the solutions are the matrices with diagonal `(1, -1)` and arbitrary
  off-diagonal entries (`TauCeti.IndefiniteLyapunovExample.lyapunov_eq_diagonal_iff`). So, unlike
  the Lyapunov equation of a Hurwitz matrix, the indefinite equation can have many solutions.
* The rotation generator `!![0, 1; -1, 0]` has the eigenvalues `±i` only. Every solution is negative
  definite, for every `c > 0` and every positive definite `Q`
  (`TauCeti.IndefiniteLyapunovExample.posDef_neg_of_lyapunov_eq_rotation`), and for `c = 1` and
  `Q = 1` the only solution is `-1`
  (`TauCeti.IndefiniteLyapunovExample.lyapunov_eq_rotation_iff`). So an eigenvalue of nonnegative
  real part does not suffice for a solution that is positive at some vector.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Texts in Applied Mathematics 6, Springer, 1998, Proposition 5.8.5.
-/

public section

open Matrix

namespace TauCeti.IndefiniteLyapunovExample

/-- The generator `!![0, 1; -1, 0]` of the rotations of the plane. -/
abbrev rotation : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The complex eigenvalues of the rotation generator are `i` and `-i`. -/
theorem spectrum_rotation :
    spectrum ℂ (rotation.map (algebraMap ℝ ℂ)) = {Complex.I, -Complex.I} :=
  spectrum_eq_pair_fin_two (by simp [trace_fin_two]) (by simp [det_fin_two])

/-! ### Eigenvalues on the imaginary axis beside a positive one -/

/-- The block diagonal matrix with blocks `!![0, 1; -1, 0]` and `1`. -/
abbrev rotationSumOne : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fromBlocks rotation 0 0 1

/-- The complex eigenvalues of `rotationSumOne` are `i`, `-i` and `1`. -/
theorem spectrum_rotationSumOne :
    spectrum ℂ (rotationSumOne.map (algebraMap ℝ ℂ)) = {Complex.I, -Complex.I, 1} := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    spectrum_fromBlocks_zero₂₁, spectrum_rotation, Matrix.map_one _ (map_zero _) (map_one _),
    spectrum.one_eq, Set.insert_union, Set.singleton_union]

/-- The block diagonal matrix with blocks `-1` and `1` solves the indefinite Lyapunov equation of
`rotationSumOne` with `c = 1` and `Q = 1`. -/
theorem lyapunov_eq_rotationSumOne :
    rotationSumOneᵀ * fromBlocks (-1) 0 0 1 + fromBlocks (-1) 0 0 1 * rotationSumOne =
      (1 : ℝ) • fromBlocks (-1) 0 0 1 + 1 := by
  have h : rotationᵀ * -1 + -1 * rotation = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one, one_smul,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero, transpose_one, mul_one, h,
    neg_add_cancel]

/-- The solution of `lyapunov_eq_rotationSumOne` is positive at the third basis vector. -/
theorem dotProduct_mulVec_single_rotationSumOne :
    0 < Pi.single (Sum.inr 0) 1 ⬝ᵥ
      (fromBlocks (-1) 0 0 1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) *ᵥ
        Pi.single (Sum.inr 0) 1 := by
  simp

/-! ### Solutions are not unique -/

/-- The solutions `P` of the indefinite Lyapunov equation of `diag(1, 0)` with `c = 1` and `Q = 1`
are the matrices with diagonal `(1, -1)`; the off-diagonal entries are arbitrary. -/
theorem lyapunov_eq_diagonal_iff {P : Matrix (Fin 2) (Fin 2) ℝ} :
    (diagonal ![1, 0])ᵀ * P + P * diagonal ![1, 0] = (1 : ℝ) • P + 1 ↔
      P 0 0 = 1 ∧ P 1 1 = -1 := by
  rw [← Matrix.ext_iff]
  simp [Fin.forall_fin_two]
  grind

/-! ### No eigenvalue of positive real part -/

/-- For `c > 0` and positive definite `Q`, every solution `P` of the equation
`Aᵀ * P + P * A = c • P + Q` of the rotation generator `A` is negative definite. -/
theorem posDef_neg_of_lyapunov_eq_rotation {P Q : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 < c)
    (hQ : Q.PosDef) (h : rotationᵀ * P + P * rotation = c • P + Q) : (-P).PosDef := by
  refine posDef_neg_of_lyapunov_eq_smul_add ?_ hQ h
  rw [spectrum_rotation]
  simpa using hc

/-- For `c = 1` and `Q = 1` the only solution of the equation of the rotation generator is `-1`. -/
theorem lyapunov_eq_rotation_iff {P : Matrix (Fin 2) (Fin 2) ℝ} :
    rotationᵀ * P + P * rotation = (1 : ℝ) • P + 1 ↔ P = -1 := by
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  grind

end TauCeti.IndefiniteLyapunovExample
