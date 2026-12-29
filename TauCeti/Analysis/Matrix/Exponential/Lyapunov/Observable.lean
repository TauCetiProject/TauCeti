/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.ObservableLyapunov
import TauCeti.Analysis.Matrix.Exponential.ReachabilityGramian

/-!
# Positive definite Gramians and Lyapunov stability

For a real Hurwitz matrix, a solution of the observability Lyapunov equation is positive
definite exactly when the system is observable. Dually, a solution of the controllability
equation is positive definite exactly when the system is controllable. Neither equation
requires a separate symmetry hypothesis. The first criterion uses
`Matrix.posDef_reachabilityGramian_iff` on the complexified transpose system.

For a real observable pair `(A, C)`, the matrix `A` is Hurwitz if and only if
`Aᵀ P + P A = -(Cᵀ C)` admits a positive definite solution `P`, even when `Cᵀ C` is singular
(`Matrix.IsObservable.isHurwitz_iff_exists_posDef_lyapunov`).

To conclude stability it suffices to have a positive semidefinite `P` with
`Aᵀ P + P A ≤ -Cᵀ C` (`Matrix.IsObservable.isHurwitz_of_lyapunov`).

## References

* P. Benner, S. Gugercin, K. Willcox, *A survey of projection-based model reduction methods for
  parametric dynamical systems*, SIAM Review 57 (2015), 483–531: (3.10)–(3.11) and (3.15).
* E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Exercise 5.7.9, p. 227.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- For a Hurwitz matrix `A`, the solution of the observability Lyapunov equation is positive
definite if and only if `(A, C)` is observable. -/
theorem IsHurwitz.posDef_iff_isObservable_of_lyapunov {A Q : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hA : A.IsHurwitz) (hQ : Aᵀ * Q + Q * A = -(Cᵀ * C)) :
    Q.PosDef ↔ IsObservable A C := by
  rw [(TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral hA _ _).mp hQ,
    ← TauCeti.Matrix.posDef_map_ofReal_iff, ← lyapunovIntegral_map_ofReal_transpose,
    map_ofReal_mul]
  rw [← TauCeti.Matrix.isObservable_map_ofReal_iff, isObservable_iff_isControllable_transpose]
  simpa only [reachabilityGramian_def, conjTranspose_map_ofReal_transpose, ← transpose_map] using
    posDef_reachabilityGramian_iff hA.re_neg_transpose_map_ofReal (Cᵀ.map ((↑) : ℝ → ℂ))

/-- For a Hurwitz matrix `A`, the solution of the controllability Lyapunov equation is positive
definite if and only if `(A, B)` is controllable. -/
theorem IsHurwitz.posDef_iff_isControllable_of_lyapunov {A P : Matrix n n ℝ} {B : Matrix n p ℝ}
    (hA : A.IsHurwitz) (hP : A * P + P * Aᵀ = -(B * Bᵀ)) :
    P.PosDef ↔ IsControllable A B := by
  have ht := (isHurwitz_transpose A).mpr hA
  have he : Aᵀᵀ * P + P * Aᵀ = -(Bᵀᵀ * Bᵀ) := by simpa only [transpose_transpose] using hP
  rw [ht.posDef_iff_isObservable_of_lyapunov he, isObservable_iff_isControllable_transpose,
    transpose_transpose, transpose_transpose]

/-- **Lyapunov criterion with an observable output.** For an observable pair `(A, C)`, the
real matrix `A` is Hurwitz exactly when the equation `Aᵀ P + P A = -(Cᵀ C)` has a positive
definite solution `P`. The forcing weight `Cᵀ C` may be singular. -/
theorem IsObservable.isHurwitz_iff_exists_posDef_lyapunov {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hC : IsObservable A C) :
    A.IsHurwitz ↔ ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -(Cᵀ * C) := by
  constructor
  · intro hA
    have he := (TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral hA _ (Cᵀ * C)).mpr rfl
    exact ⟨_, (hA.posDef_iff_isObservable_of_lyapunov he).mpr hC, he⟩
  · rintro ⟨P, hP, he⟩
    apply hC.isHurwitz_of_lyapunov hP.posSemidef
    rw [he, neg_add_cancel, neg_zero]
    exact PosSemidef.zero

/-- **Positive definite Gramians.** For a Hurwitz, controllable and observable system
`(A, B, C)`, the solutions `P` of `A P + P Aᵀ + B Bᵀ = 0` and `Q` of `Aᵀ Q + Q A + Cᵀ C = 0`
are positive definite. -/
theorem posDef_gramians {m : Type*} [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} (hA : A.IsHurwitz) (hc : IsControllable A B)
    (ho : IsObservable A C) {P Q : Matrix n n ℝ}
    (hP : A * P + P * Aᵀ + B * Bᵀ = 0) (hQ : Aᵀ * Q + Q * A + Cᵀ * C = 0) :
    P.PosDef ∧ Q.PosDef :=
  ⟨(hA.posDef_iff_isControllable_of_lyapunov (eq_neg_of_add_eq_zero_left hP)).mpr hc,
    (hA.posDef_iff_isObservable_of_lyapunov (eq_neg_of_add_eq_zero_left hQ)).mpr ho⟩

end Matrix
