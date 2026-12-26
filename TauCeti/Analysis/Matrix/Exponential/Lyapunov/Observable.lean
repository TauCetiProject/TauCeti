/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.ObservableLyapunov
import TauCeti.Analysis.Matrix.Exponential.ReachabilityGramian

/-!
# Lyapunov stability with an observable output

For a real observable pair `(A, C)`, the matrix `A` is Hurwitz if and only if
`Aᵀ P + P A = -(Cᵀ C)` admits a positive definite solution `P`, even when `Cᵀ C` is singular
(`Matrix.IsObservable.isHurwitz_iff_exists_posDef_lyapunov`).

To conclude stability it suffices to have a positive semidefinite `P` with
`Aᵀ P + P A ≤ -Cᵀ C` (`Matrix.IsObservable.isHurwitz_of_lyapunov`).

Conversely, for Hurwitz `A` every solution of `Aᵀ Q + Q A + Cᵀ C = 0` is positive definite when
`(A, C)` is observable (`Matrix.IsObservable.posDef_of_lyapunov`), and every solution of
`A P + P Aᵀ + B Bᵀ = 0` is positive definite when `(A, B)` is controllable
(`Matrix.IsControllable.posDef_of_lyapunov`). Together they give `Matrix.posDef_gramians`: the
Gramians of a Hurwitz, controllable and observable system are positive definite.

## References

* E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Exercise 5.7.9, p. 227.
* P. Benner, S. Gugercin and K. Willcox, *A Survey of Projection-Based Model Reduction Methods
  for Parametric Dynamical Systems*, SIAM Review 57 (2015), pp. 500–501, (3.10)–(3.15).
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- For an observable pair `(A, C)` with `A` Hurwitz, every solution `Q` of the observability
Lyapunov equation `Aᵀ Q + Q A + Cᵀ C = 0` is positive definite. -/
theorem IsObservable.posDef_of_lyapunov {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hC : IsObservable A C) (hA : A.IsHurwitz) {Q : Matrix n n ℝ}
    (hQ : Aᵀ * Q + Q * A + Cᵀ * C = 0) : Q.PosDef := by
  -- `Q` is the Lyapunov integral, a reachability Gramian of the complexified dual pair.
  rw [(TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral hA Q _).mp (eq_neg_of_add_eq_zero_left hQ),
    ← TauCeti.Matrix.posDef_map_ofReal_iff, ← lyapunovIntegral_map_ofReal_transpose,
    map_ofReal_mul]
  have ho := TauCeti.Matrix.isObservable_map_ofReal_iff.mpr hC
  have hc := (isObservable_iff_isControllable_transpose _ _).mp ho
  simp only [← transpose_map] at hc
  have h := (posDef_reachabilityGramian_iff hA.re_neg_transpose_map_ofReal
    (Cᵀ.map ((↑) : ℝ → ℂ))).mpr hc
  simpa only [reachabilityGramian_def, conjTranspose_map_ofReal_transpose] using h

/-- **Lyapunov criterion with an observable output.** For an observable pair `(A, C)`, the
real matrix `A` is Hurwitz exactly when the equation `Aᵀ P + P A = -(Cᵀ C)` has a positive
definite solution `P`. The forcing weight `Cᵀ C` may be singular. -/
theorem IsObservable.isHurwitz_iff_exists_posDef_lyapunov {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hC : IsObservable A C) :
    A.IsHurwitz ↔ ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -(Cᵀ * C) := by
  constructor
  · intro hA
    have he := (TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral hA _ (Cᵀ * C)).mpr rfl
    exact ⟨_, hC.posDef_of_lyapunov hA (by rw [he, neg_add_cancel]), he⟩
  · rintro ⟨P, hP, he⟩
    apply hC.isHurwitz_of_lyapunov hP.posSemidef
    rw [he, neg_add_cancel, neg_zero]
    exact PosSemidef.zero

/-- For a controllable pair `(A, B)` with `A` Hurwitz, every solution `P` of the
controllability Lyapunov equation `A P + P Aᵀ + B Bᵀ = 0` is positive definite. -/
theorem IsControllable.posDef_of_lyapunov {m : Type*} [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hc : IsControllable A B) (hA : A.IsHurwitz) {P : Matrix n n ℝ}
    (hP : A * P + P * Aᵀ + B * Bᵀ = 0) : P.PosDef :=
  hc.isObservable_transpose.posDef_of_lyapunov ((isHurwitz_transpose A).mpr hA)
    (by simpa only [transpose_transpose] using hP)

/-- **Positive definite Gramians.** For a Hurwitz, controllable and observable system
`(A, B, C)`, the solutions `P` of `A P + P Aᵀ + B Bᵀ = 0` and `Q` of `Aᵀ Q + Q A + Cᵀ C = 0`
are positive definite. -/
theorem posDef_gramians {m : Type*} [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} (hA : A.IsHurwitz) (hc : IsControllable A B)
    (ho : IsObservable A C) {P Q : Matrix n n ℝ}
    (hP : A * P + P * Aᵀ + B * Bᵀ = 0) (hQ : Aᵀ * Q + Q * A + Cᵀ * C = 0) :
    P.PosDef ∧ Q.PosDef :=
  ⟨hc.posDef_of_lyapunov hA hP, ho.posDef_of_lyapunov hA hQ⟩

end Matrix
