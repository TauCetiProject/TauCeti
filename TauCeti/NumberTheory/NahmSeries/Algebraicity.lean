/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Nahm.Clearing
public import TauCeti.NumberTheory.NahmSeries.PositiveSolution
import TauCeti.LinearAlgebra.Matrix.Integer

/-!
# Algebraicity of the solutions of the Nahm equations of a rational matrix

Let `A` be a rational matrix and `x` a solution of the unsigned Nahm equations
`1 - x i = ∏ j, x j ^ A i j` in the open unit cube. The equations involve rational powers. Choose
`d ≠ 0` such that `M = d A` is integral; then the positive root lift `y = positiveRootLift d x`
solves the coherent equations `1 - y i ^ d = ∏ j, y j ^ M i j`, with integer powers
(`TauCeti.NahmEq.one_sub_positiveRootLift_pow_eq`). At `y` the cleared matrix of these equations
is `d (diag (1 - x) A + diag x) = d diag (1 - x) H` (`TauCeti.nahmClearedMatrix_eq_smul`), where
`H = A + diag (x / (1 - x))` is `TauCeti.nahmHessian A x`. So when `H` is nonsingular, the
Jacobian criterion `TauCeti.isIntegral_of_isUnit_det_nahmClearedMatrix` shows that every `y i`,
and hence every `x i = y i ^ d`, is algebraic over `ℚ` (`TauCeti.NahmEq.isIntegral`); then so are
the coordinates of every positive root lift of `x` (`TauCeti.NahmEq.isIntegral_positiveRootLift`).
For `A` positive semidefinite over `ℝ` the matrix `H` is positive definite on the open unit cube
(`TauCeti.posDef_nahmHessian_of_posSemidef`), so the coordinates of `TauCeti.nahmSolution`, the
positive solution or the junk value `0`, are algebraic (`TauCeti.isIntegral_nahmSolution`).

Some nondegeneracy is needed: for the indefinite matrix `((0, 1), (1, 0))` every point `(t, 1 - t)`
with `0 < t < 1`, transcendental `t` included, solves the unsigned Nahm equations, and `H` is
singular there.

## Main results

* `TauCeti.NahmEq.isIntegral`: a solution of the unsigned Nahm equations of a rational matrix at
  which `H` is nonsingular has algebraic coordinates.
* `TauCeti.NahmEq.isIntegral_positiveRootLift`: under the same hypotheses, so does its positive
  root lift `positiveRootLift d x`, for every `d`.
* `TauCeti.isIntegral_nahmSolution`, `TauCeti.isIntegral_positiveRootLift_nahmSolution`: for a
  rational matrix that is positive semidefinite over `ℝ`, the coordinates of `nahmSolution` and of
  its positive root lifts are algebraic.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1.
* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), Chapter II, §3A.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] {x : ι → ℝ}

/-- The cleared-denominator step: if `x` solves the unsigned Nahm equations of a real matrix `A`
at a point where `H` is nonsingular and `M = d A` is integral, then the coordinates of
`positiveRootLift d x` are algebraic over `ℚ`. -/
private theorem NahmEq.isIntegral_positiveRootLift_of_map_intCast_eq_smul [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : NahmEq A x) {d : ℕ} {M : Matrix ι ι ℤ}
    (hM : M.map ((↑) : ℤ → ℝ) = (d : ℝ) • A) (hH : (nahmHessian A x).det ≠ 0) (i : ι) :
    IsIntegral ℚ (positiveRootLift d x i) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using isIntegral_one
  -- The positive root lift is a tuple of units of `ℝ` solving the coherent equations.
  let y (j : ι) : ℝˣ := Units.mk0 (positiveRootLift d x j) (positiveRootLift_pos (h.pos j)).ne'
  have hy (j : ι) : (y j : ℝ) = positiveRootLift d x j := Units.val_mk0 _
  have hpow (j : ι) : positiveRootLift d x j ^ d = x j := positiveRootLift_pow hd (h.pos j).le
  rw [← hy i]
  refine isIntegral_of_isUnit_det_nahmClearedMatrix M d (fun _ ↦ (1 : ℚ)) (y := y)
    (fun k ↦ ?_) ?_ i
  · rw [Units.coe_prod]
    simp only [Units.val_zpow_eq_zpow_val, hy, map_one, one_mul]
    exact h.one_sub_positiveRootLift_pow_eq hd hM k
  · -- Its cleared matrix is `d (diag (1 - x) A + diag x) = d diag (1 - x) H`, which is nonsingular.
    rw [nahmClearedMatrix_eq_smul M d hM, det_smul]
    simp only [hy, hpow]
    rw [det_diagonal_one_sub_mul_add_diagonal A fun k ↦ (h.lt_one k).ne]
    refine (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hd)) (mul_ne_zero ?_ hH)).isUnit
    exact Finset.prod_ne_zero_iff.2 fun k _ ↦ sub_ne_zero.2 (h.lt_one k).ne'

variable {A : Matrix ι ι ℚ}

/-- **Nondegenerate solutions of the Nahm equations of a rational matrix are algebraic.** If `x`
solves the unsigned Nahm equations of a rational matrix `A` at a point where
`H = A + diag (x / (1 - x))` is nonsingular, then every coordinate of `x` is algebraic over
`ℚ`. -/
theorem NahmEq.isIntegral [DecidableEq ι] (h : NahmEq (A.map ((↑) : ℚ → ℝ)) x)
    (hH : (nahmHessian (A.map ((↑) : ℚ → ℝ)) x).det ≠ 0) (i : ι) : IsIntegral ℚ (x i) := by
  rw [← positiveRootLift_pow A.den_ne_zero (h.pos i).le]
  -- Clear the denominators of `A`: `A.num = A.den • A` is integral.
  exact (h.isIntegral_positiveRootLift_of_map_intCast_eq_smul (Matrix.map_num_eq_den_smul_map A)
    hH i).pow _

/-- **The positive root lifts of a nondegenerate solution are algebraic.** If `x` solves the
unsigned Nahm equations of a rational matrix `A` at a point where `H = A + diag (x / (1 - x))` is
nonsingular, then for every `d` the coordinates of `positiveRootLift d x` are algebraic over
`ℚ`. -/
theorem NahmEq.isIntegral_positiveRootLift [DecidableEq ι] (h : NahmEq (A.map ((↑) : ℚ → ℝ)) x)
    (hH : (nahmHessian (A.map ((↑) : ℚ → ℝ)) x).det ≠ 0) (d : ℕ) (i : ι) :
    IsIntegral ℚ (positiveRootLift d x i) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using isIntegral_one
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero hd) ?_
  rw [positiveRootLift_pow hd (h.pos i).le]
  exact h.isIntegral hH i

/-- **The positive solution is algebraic.** For a rational matrix `A` that is positive
semidefinite over `ℝ`, every coordinate of `TauCeti.nahmSolution A` is algebraic over `ℚ`: it is
a coordinate of the unique solution of the unsigned Nahm equations of `A` when there is one, as
for positive definite `A`, and the junk value `0` otherwise. -/
theorem isIntegral_nahmSolution (hA : (A.map ((↑) : ℚ → ℝ)).PosSemidef) (i : ι) :
    IsIntegral ℚ (nahmSolution (A.map ((↑) : ℚ → ℝ)) i) := by
  classical
  by_cases h : ∃! x, NahmEq (A.map ((↑) : ℚ → ℝ)) x
  · have hx := nahmEq_nahmSolution_of_existsUnique h
    exact hx.isIntegral (posDef_nahmHessian_of_posSemidef hA fun j ↦
      ⟨hx.pos j, hx.lt_one j⟩).det_pos.ne' i
  · rw [nahmSolution_of_not_existsUnique h]
    exact isIntegral_zero

/-- For a rational matrix `A` that is positive semidefinite over `ℝ` and every `d`, the coordinates
of the positive root lift `positiveRootLift d (nahmSolution A)` are algebraic over `ℚ`. -/
theorem isIntegral_positiveRootLift_nahmSolution (hA : (A.map ((↑) : ℚ → ℝ)).PosSemidef)
    (d : ℕ) (i : ι) :
    IsIntegral ℚ (positiveRootLift d (nahmSolution (A.map ((↑) : ℚ → ℝ))) i) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using isIntegral_one
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero hd) ?_
  rw [positiveRootLift_pow hd (nahmSolution_nonneg _ i)]
  exact isIntegral_nahmSolution hA i

end TauCeti
