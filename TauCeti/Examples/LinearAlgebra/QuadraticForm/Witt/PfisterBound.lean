/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.Algebra.MvPolynomial.Motzkin
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.RationalFunctionField

/-!
# Checks for Pfister's bound on the number of squares

Small cases of `MvPolynomial.exists_eq_sum_sq_of_forall_eval_nonneg`: no variables, one variable,
and the Motzkin polynomial in two variables, which is a sum of four squares of rational functions.
Over an arbitrary ordered field the bound can fail: over `ℚ`, with no variables, the constant `2` is
nonnegative and a sum of squares, but not a square.
-/

open MvPolynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- With no variables, a nonnegative polynomial is a square. -/
example (f : MvPolynomial (Fin 0) R) (hf : ∀ x, 0 ≤ eval x f) :
    ∃ v, algebraMap _ (FractionRing (MvPolynomial (Fin 0) R)) f = v ^ 2 := by
  obtain ⟨v, hv⟩ := f.exists_eq_sum_sq_of_forall_eval_nonneg
    (F := FractionRing (MvPolynomial (Fin 0) R)) (n := 0) (by simp) hf
  exact ⟨v 0, by simpa using hv⟩

/-- A nonnegative polynomial in one variable is a sum of two squares of rational functions. -/
example (f : MvPolynomial (Fin 1) R) (hf : ∀ x, 0 ≤ eval x f) :
    ∃ v w, algebraMap _ (FractionRing (MvPolynomial (Fin 1) R)) f = v ^ 2 + w ^ 2 := by
  obtain ⟨v, hv⟩ := f.exists_eq_sum_sq_of_forall_eval_nonneg
    (F := FractionRing (MvPolynomial (Fin 1) R)) (n := 1) (by simp) hf
  exact ⟨v 0, v 1, hv.trans (Fin.sum_univ_two fun i ↦ v i ^ 2)⟩

/-- The Motzkin polynomial is a sum of four squares of rational functions. -/
example : ∃ v : Fin 4 → FractionRing (MvPolynomial (Fin 2) R),
    algebraMap _ (FractionRing (MvPolynomial (Fin 2) R)) (TauCeti.motzkin R) = ∑ i, v i ^ 2 := by
  refine (TauCeti.motzkin R).exists_eq_sum_sq_of_forall_eval_nonneg (n := 2) (by simp) fun x ↦ ?_
  rw [← TauCeti.dehomogenize_motzkinForm, TauCeti.eval_dehomogenize]
  exact TauCeti.eval_motzkinForm_nonneg _

/-- In `ℚ` the number `2` is a sum of squares and not a square. -/
example : IsSumSq (2 : ℚ) ∧ ¬ IsSquare (2 : ℚ) :=
  ⟨by simpa using IsSumSq.natCast (R := ℚ) 2, by norm_num⟩
