/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.Polynomial.Eval.Degree
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Nonnegative multivariate polynomials over ordered fields

Each variable has even degree. In degree at most two, specializing the remaining variables
gives nonnegative outer coefficients and a nonpositive discriminant.
-/

public section

namespace MvPolynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A polynomial nonnegative everywhere has even degree in each variable. -/
theorem even_degreeOf_of_forall_eval_nonneg {σ : Type*} {f : MvPolynomial σ R}
    (hnn : ∀ x, 0 ≤ eval x f) (i : σ) : Even (f.degreeOf i) := by
  classical
  rw [degreeOf_eq_natDegree]
  set F := optionEquivLeft R _ (rename (Equiv.optionSubtypeNe i).symm f)
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hz : F.leadingCoeff = 0 := by
    refine MvPolynomial.funext fun s ↦ ?_
    rw [map_zero]
    by_contra hs
    rw [← Polynomial.natDegree_map_of_leadingCoeff_ne_zero (eval s) hs] at ho
    obtain ⟨a, b, -, hab⟩ := Polynomial.exists_lt_and_eval_mul_eval_neg_of_odd_natDegree ho
    rw [← optionEquivLeft_elim_eval, ← optionEquivLeft_elim_eval, eval_rename, eval_rename] at hab
    exact hab.not_ge (mul_nonneg (hnn _) (hnn _))
  simp [Polynomial.leadingCoeff_eq_zero.mp hz] at he

/-- For a polynomial nonnegative everywhere and at most quadratic in the first variable,
the constant and quadratic coefficients are nonnegative and the discriminant is nonpositive
at every specialization of the remaining variables. -/
theorem finSuccEquiv_coeff_nonneg_and_discrim_le_zero {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    (hnn : ∀ x, 0 ≤ eval x f) (hdeg : (finSuccEquiv R n f).natDegree ≤ 2) (s : Fin n → R) :
    0 ≤ eval s ((finSuccEquiv R n f).coeff 2) ∧ 0 ≤ eval s ((finSuccEquiv R n f).coeff 0) ∧
      eval s ((finSuccEquiv R n f).coeff 1) ^ 2 ≤
        4 * eval s ((finSuccEquiv R n f).coeff 2) * eval s ((finSuccEquiv R n f).coeff 0) := by
  set F := finSuccEquiv R n f
  have h (w : R) : 0 ≤ eval s (F.coeff 2) * (w * w) + eval s (F.coeff 1) * w +
      eval s (F.coeff 0) := by
    have hw := hnn (Fin.cons w s)
    rw [eval_eq_eval_mv_eval',
      Polynomial.eval_eq_of_natDegree_le_two (Polynomial.natDegree_map_le.trans hdeg)] at hw
    simp only [Polynomial.coeff_map, sq] at hw
    rw [add_comm, add_comm _ (eval s (F.coeff 1) * w), ← add_assoc] at hw
    exact hw
  refine ⟨TauCeti.nonneg_of_forall_quadratic_nonneg h, by simpa using h 0, ?_⟩
  exact sub_nonpos.mp (discrim_le_zero h)

end MvPolynomial
