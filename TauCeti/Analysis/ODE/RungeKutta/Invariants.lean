/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability

/-!
# Invariants of Runge–Kutta steps

A linear map `ℓ` with `ℓ (f t u) = 0` for all `t`, `u` is constant along the solutions of
`y' = f (t, y)`, and so is the quadratic form of a bilinear form `B` with
`B (f t u) u + B u (f t u) = 0`. Every step of every Runge–Kutta method conserves the linear
invariants. By **Cooper's theorem**, it conserves the quadratic invariants if the coefficients of
the method satisfy

  `b i * A i j + b j * A j i = b i * b j` for all `i`, `j`,

that is, if the algebraic-stability matrix of the tableau vanishes. The implicit midpoint method and
the Gauss methods satisfy this condition; on Hamiltonian systems it characterizes the symplectic
Runge–Kutta methods.

No Lipschitz condition on `f` is assumed, and the stage equations may have several solutions: the
theorems hold for the step of every stage vector. The form `B` need not be symmetric, and the vector
space carries no topology.

## Main results

* `TauCeti.ButcherTableau.map_add_smul_sum_eq_of_isStage`: linear invariants, for every tableau.
* `TauCeti.ButcherTableau.algStabMatrix_eq_zero_iff`: the condition on the coefficients.
* `TauCeti.ButcherTableau.bilin_add_smul_sum_eq_of_isStage`: Cooper's theorem.
* `TauCeti.ButcherTableau.map_add_smul_increment` and
  `TauCeti.ButcherTableau.bilin_add_smul_increment`: the same for the step
  `y + h • T.increment f t y h`.

## References

* G. J. Cooper, *Stability of Runge–Kutta methods for trajectory problems*, IMA J. Numer. Anal. 7
  (1987), 1–13.
* J. M. Sanz-Serna, *Symplectic Runge–Kutta schemes for adjoint equations, automatic
  differentiation, optimal control, and more*, SIAM Review 58 (2016), 3–33, Theorem 2.1 and
  equation (2.8).
-/

public section

namespace TauCeti.ButcherTableau

variable {s : ℕ} {T : ButcherTableau s}

/-- The algebraic-stability matrix vanishes exactly when `b i * A i j + b j * A j i = b i * b j` for
all `i`, `j`. -/
theorem algStabMatrix_eq_zero_iff :
    T.algStabMatrix = 0 ↔ ∀ i j, T.b i * T.A i j + T.b j * T.A j i = T.b i * T.b j := by
  simp only [← Matrix.ext_iff, algStabMatrix_apply, Matrix.zero_apply, sub_eq_zero]

variable {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
  {f : ℝ → E → E}

/-- **Runge–Kutta methods conserve linear invariants.** If the linear map `ℓ` vanishes on all values
of the field, then a step of any Runge–Kutta method does not change `ℓ`. -/
theorem map_add_smul_sum_eq_of_isStage {ℓ : E →ₗ[ℝ] G} (hℓ : ∀ t u, ℓ (f t u) = 0) {t h : ℝ} {y : E}
    {k : Fin s → E} (hk : T.IsStage f t y h k) : ℓ (y + h • ∑ i, T.b i • k i) = ℓ y := by
  have hki (i : Fin s) : ℓ (k i) = 0 := by rw [isStage_iff.mp hk i, hℓ]
  simp [hki]

/-- **Cooper's theorem: conservation of quadratic invariants.** If the algebraic-stability matrix of
the tableau vanishes and the bilinear form `B` satisfies `B (f t u) u + B u (f t u) = 0` for all
`t`, `u`, then a step of the Runge–Kutta method does not change `B u u`. -/
theorem bilin_add_smul_sum_eq_of_isStage (hT : T.algStabMatrix = 0) {B : LinearMap.BilinForm ℝ E}
    (hB : ∀ t u, B (f t u) u + B u (f t u) = 0) {t h : ℝ} {y : E} {k : Fin s → E}
    (hk : T.IsStage f t y h k) :
    B (y + h • ∑ i, T.b i • k i) (y + h • ∑ i, T.b i • k i) = B y y := by
  have hki (i : Fin s) : B (k i) (y + h • ∑ j, T.A i j • k j) +
      B (y + h • ∑ j, T.A i j • k j) (k i) = 0 := by
    rw [isStage_iff.mp hk i]
    exact hB _ _
  simp only [bilin_add_weighted_sum, hki, hT, Matrix.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, sub_zero]

/-- The step `y + h • T.increment f t y h` conserves linear invariants. The stage equations need not
be solvable: if they do not have exactly one solution, the increment is `0` by convention. -/
theorem map_add_smul_increment {ℓ : E →ₗ[ℝ] G} (hℓ : ∀ t u, ℓ (f t u) = 0) (t h : ℝ) (y : E) :
    ℓ (y + h • T.increment f t y h) = ℓ y := by
  by_cases hk : ∃! k, T.IsStage f t y h k
  · rw [increment_def]
    exact map_add_smul_sum_eq_of_isStage hℓ (isStage_stages hk)
  · simp [increment_def, stages_of_not_existsUnique hk]

/-- The step `y + h • T.increment f t y h` conserves quadratic invariants if the algebraic-stability
matrix vanishes. The stage equations need not be solvable: if they do not have exactly one solution,
the increment is `0` by convention. -/
theorem bilin_add_smul_increment (hT : T.algStabMatrix = 0) {B : LinearMap.BilinForm ℝ E}
    (hB : ∀ t u, B (f t u) u + B u (f t u) = 0) (t h : ℝ) (y : E) :
    B (y + h • T.increment f t y h) (y + h • T.increment f t y h) = B y y := by
  by_cases hk : ∃! k, T.IsStage f t y h k
  · rw [increment_def]
    exact bilin_add_smul_sum_eq_of_isStage hT hB (isStage_stages hk)
  · simp [increment_def, stages_of_not_existsUnique hk]

end TauCeti.ButcherTableau
