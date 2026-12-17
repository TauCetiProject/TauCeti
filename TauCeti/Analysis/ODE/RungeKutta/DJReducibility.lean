/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# DJ-reducibility and the weights of algebraically stable Runge–Kutta methods

A Runge–Kutta tableau is *DJ-reducible* (after Dahlquist and Jeltsch) when a nonempty set `S` of
its stages has zero weights and no stage outside `S` depends on a stage in `S`. Those stages
then influence neither the other stages nor the step, and can be deleted without changing the
method.

An algebraically stable method has nonnegative weights, and the diagonal entry of its
algebraic-stability matrix `M` at a stage with weight `b j = 0` is
`M j j = 2 b_j a_jj - b_j² = 0`. Since `M` is positive semidefinite its whole column `j` then
vanishes, and `M i j = b_i a_ij` says that every stage of nonzero weight is independent of the
stage `j`. So the stages of zero weight form a set `S` as above: a positive-semidefinite `M`
together with some zero weight makes the tableau DJ-reducible
(`ButcherTableau.isDJReducible_iff_exists_b_eq_zero`), and a DJ-irreducible algebraically stable
method has positive weights (`ButcherTableau.pos_b_of_isAlgebraicallyStable`).

## Main declarations

* `TauCeti.ButcherTableau.IsDJReducible`: DJ-reducibility of a tableau.
* `TauCeti.ButcherTableau.isDJReducible_iff_exists_b_eq_zero`: when the algebraic-stability
  matrix is positive semidefinite, the tableau is DJ-reducible exactly when some weight vanishes.
* `TauCeti.ButcherTableau.pos_b_of_isAlgebraicallyStable`: a DJ-irreducible algebraically stable
  tableau has positive weights.
* `TauCeti.ButcherTableau.not_isDJReducible_iff_forall_pos_b`: an algebraically stable tableau
  is DJ-irreducible exactly when all its weights are positive.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer Series in Computational Mathematics 14,
  Springer, 1996, Section IV.12, Definition 12.15 and Theorem 12.16, p. 187.
-/

public section

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- A tableau is **DJ-reducible** when some nonempty set `S` of stages has zero weights and
`A i j = 0` whenever `i ∉ S` and `j ∈ S`, so that the stages in `S` enter neither the other stages
nor the step (Hairer and Wanner, Definition IV.12.15). -/
def IsDJReducible : Prop :=
  ∃ S : Finset (Fin s), S.Nonempty ∧ (∀ j ∈ S, T.b j = 0) ∧ ∀ i ∉ S, ∀ j ∈ S, T.A i j = 0

variable {T}

/-- Unfolding `IsDJReducible`. -/
theorem isDJReducible_iff : T.IsDJReducible ↔
    ∃ S : Finset (Fin s), S.Nonempty ∧ (∀ j ∈ S, T.b j = 0) ∧ ∀ i ∉ S, ∀ j ∈ S, T.A i j = 0 :=
  Iff.rfl

/-- A DJ-reducible tableau has a stage of weight zero. -/
theorem IsDJReducible.exists_b_eq_zero (hT : T.IsDJReducible) : ∃ j, T.b j = 0 := by
  obtain ⟨S, ⟨j, hj⟩, hb, -⟩ := hT
  exact ⟨j, hb j hj⟩

/-- If the algebraic-stability matrix is positive semidefinite and the stage `j` has weight zero,
then every stage `i` of nonzero weight satisfies `A i j = 0`, in the form `b i * A i j = 0`. -/
theorem b_mul_A_eq_zero_of_b_eq_zero (hM : T.algStabMatrix.PosSemidef) {j : Fin s}
    (hj : T.b j = 0) (i : Fin s) : T.b i * T.A i j = 0 := by
  simpa [hj] using hM.eq_zero_of_apply_self_eq_zero_right (a := i) (b := j) (by simp [hj])

/-- A tableau whose algebraic-stability matrix is positive semidefinite and which has a stage of
weight zero is DJ-reducible, with `S` the set of stages of weight zero. -/
theorem isDJReducible_of_b_eq_zero (hM : T.algStabMatrix.PosSemidef) {j : Fin s}
    (hj : T.b j = 0) : T.IsDJReducible := by
  classical
  refine ⟨Finset.univ.filter (T.b · = 0), ⟨j, by simpa using hj⟩, fun k hk ↦ by simpa using hk,
    fun i hi k hk ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
  exact (mul_eq_zero.1 (b_mul_A_eq_zero_of_b_eq_zero hM hk i)).resolve_left hi

/-- When the algebraic-stability matrix is positive semidefinite, a tableau is DJ-reducible
exactly when some weight vanishes. -/
theorem isDJReducible_iff_exists_b_eq_zero (hM : T.algStabMatrix.PosSemidef) :
    T.IsDJReducible ↔ ∃ j, T.b j = 0 :=
  ⟨IsDJReducible.exists_b_eq_zero, fun ⟨_, hj⟩ ↦ isDJReducible_of_b_eq_zero hM hj⟩

/-- **Positivity of the weights** (Hairer and Wanner, Theorem IV.12.16): a DJ-irreducible
algebraically stable tableau has positive weights. -/
theorem pos_b_of_isAlgebraicallyStable (hDJ : ¬T.IsDJReducible)
    (hT : T.IsAlgebraicallyStable) : ∀ i, 0 < T.b i :=
  fun i ↦ (hT.weights_nonneg i).lt_of_ne' fun hi ↦ hDJ (isDJReducible_of_b_eq_zero hT.posSemidef hi)

/-- An algebraically stable tableau is DJ-irreducible exactly when all its weights are
positive. -/
theorem not_isDJReducible_iff_forall_pos_b (hT : T.IsAlgebraicallyStable) :
    ¬T.IsDJReducible ↔ ∀ i, 0 < T.b i := by
  rw [isDJReducible_iff_exists_b_eq_zero hT.posSemidef, not_exists]
  exact forall_congr' fun i ↦ ⟨fun hi ↦ (hT.weights_nonneg i).lt_of_ne' hi, ne_of_gt⟩

end TauCeti.ButcherTableau
