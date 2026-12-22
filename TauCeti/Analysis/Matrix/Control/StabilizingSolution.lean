/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Regulator.Stability
import TauCeti.Analysis.Matrix.Control.SteadyState

/-!
# The stabilizing solution of the discrete algebraic Riccati equation

For a Schur stabilizable pair `(A, B)`, a Schur detectable pair `(A, C)` and positive
definite input weight `R`, `Matrix.existsUnique_posSemidef_dare` gives a unique positive
semidefinite solution for state weight `Cᵀ C`. This follows by Kalman's duality from the
filter theorem `Matrix.exists_steadyState_riccatiMap` applied to `Aᵀ`, `Bᵀ` and `Cᵀ`.

The regulator stability results give the converse
(`Matrix.PosDef.isSchurStabilizable_of_posSemidef_dare`), closed-loop stability
(`Matrix.isSchurStable_add_mul_lqrGain`) and convergence from every positive semidefinite
start (`Matrix.tendsto_riccatiMap_iterate`).

## References

* B. D. O. Anderson and J. B. Moore, *Optimal Filtering* (1979), §4.4, pp. 77–82,
  for the dual filter equation.
-/

public section

namespace Matrix

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]

/-- If `R` is positive definite, `(A, B)` is Schur stabilizable and `(A, C)` is Schur
detectable, the discrete algebraic Riccati equation with state weight `Cᵀ C` has exactly
one positive semidefinite solution. -/
theorem existsUnique_posSemidef_dare (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (R : Matrix m m ℝ) (hR : R.PosDef) (hs : IsSchurStabilizable A B)
    (hd : IsSchurDetectable A C) :
    ∃! P : Matrix n n ℝ, P.PosSemidef ∧ riccatiMap Aᵀ Bᵀ (Cᵀ * C) R P = P := by
  obtain ⟨P, hP, huniq, _⟩ := exists_steadyState_riccatiMap Aᵀ Bᵀ Cᵀ R hR
    ((isSchurDetectable_transpose A B).mpr hs) ((isSchurDetectable_iff A C).mp hd)
  simp only [transpose_transpose] at hP huniq
  exact ⟨P, hP, fun S hS => huniq S hS.1 hS.2⟩

end Matrix
