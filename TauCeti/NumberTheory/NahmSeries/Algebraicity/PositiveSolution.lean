/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.Algebraicity.Basic
public import TauCeti.NumberTheory.NahmSeries.PositiveSolution

/-!
# Algebraicity of the positive Nahm solution

For a rational matrix `A` that is positive semidefinite over `ℝ`, the matrix
`H = A + diag (x / (1 - x))` is positive definite on the open unit cube
(`TauCeti.posDef_nahmHessian_of_posSemidef`). So the unique solution of the unsigned Nahm
equations of `A`, when there is one, is nondegenerate, and by
`TauCeti.NahmEq.isIntegral` its coordinates are algebraic. Hence the coordinates of
`TauCeti.nahmSolution`, the positive solution or the junk value `0`, and of its positive root lifts
are algebraic over `ℚ`.

## Main results

* `TauCeti.isIntegral_nahmSolution`, `TauCeti.isIntegral_positiveRootLift_nahmSolution`: for a
  rational matrix that is positive semidefinite over `ℝ`, the coordinates of `nahmSolution` and of
  its positive root lifts are algebraic.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1.
* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Lemma 2.1.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℚ}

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
    IsIntegral ℚ (positiveRootLift d (nahmSolution (A.map ((↑) : ℚ → ℝ))) i) :=
  isIntegral_positiveRootLift (isIntegral_nahmSolution hA i) d

end TauCeti
