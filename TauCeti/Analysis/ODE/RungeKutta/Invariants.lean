/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.Analysis.ODE.OneStep.Basic
public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability

/-!
# Linear and quadratic invariants of Runge–Kutta steps

A function `I` of the state is an invariant of the field `f` when it is constant along every
solution of `y' = f (t, y)`. For a linear function `ℓ` this means `ℓ (f t u) = 0`, and for the
quadratic function `u ↦ B u u` of a bilinear map `B` it means `B (f t u) u + B u (f t u) = 0`.
This file proves that every Runge–Kutta step preserves the linear invariants of the field, and
that the steps of a tableau whose algebraic-stability matrix
`ButcherTableau.algStabMatrix` (with entries `b i * A i j + b j * A j i - b i * b j`) vanishes
preserve its quadratic invariants (Cooper's theorem). No uniqueness of the stage vector and no
Lipschitz, continuity or symmetry condition is assumed: the statements hold for every stage
vector of every field on a real vector space, and the bilinear map need not be symmetric.

Cooper's theorem rests on the algebraic identity
`TauCeti.ButcherTableau.bilin_add_smul_sum_eq`. For a bilinear map `B`, initial values `d`, `d'`
and slopes `v`, `v'`, write `Y i = d + h • ∑ j, A i j • v j` and
`Y' i = d' + h • ∑ j, A i j • v' j` for the stage values; then
`B (d + h • ∑ i, b i • v i) (d' + h • ∑ i, b i • v' i)` equals

  `B d d' + h • ∑ i, b i • (B (v i) (Y' i) + B (Y i) (v' i)) - h² • ∑ i j, M i j • B (v i) (v' j)`

with `M = algStabMatrix`. For a stage vector `k`, so that `k i = f (t + c i * h) (Y i)`, and an
invariant `B` of `f`, the middle sum vanishes; when `M = 0` the last one does too. With two
different pairs `(d, v)` and `(d', v')` the identity also applies to the two variations of a step
that enter its symplecticity. If `M = 0`, a step preserves the value of `B` as soon as each term
`B (v i) (Y' i) + B (Y i) (v' i)` vanishes
(`TauCeti.ButcherTableau.bilin_add_smul_sum_add_smul_sum_eq`). The two arguments of `B` may lie in
different spaces, so this also applies to pairs of solutions of two systems, such as a variational
equation and its adjoint.

## Main results

* `TauCeti.ButcherTableau.map_add_smul_sum_eq_of_isStage`: every Runge–Kutta step preserves
  every linear invariant of the field.
* `TauCeti.ButcherTableau.bilin_add_smul_sum_add_smul_sum_eq`: a sufficient condition for a step to
  preserve a bilinear form.
* `TauCeti.ButcherTableau.bilin_add_smul_sum_eq_of_isStage`: **Cooper's theorem**. If
  `algStabMatrix = 0`, every step preserves every quadratic invariant `u ↦ B u u` of the field.
* `TauCeti.ButcherTableau.norm_add_smul_sum_eq_of_isStage`: in particular, if
  `algStabMatrix = 0` and `⟪f t u, u⟫ = 0` for all `t`, `u`, every step preserves the norm.
* `TauCeti.ButcherTableau.map_add_smul_increment` and
  `TauCeti.ButcherTableau.bilin_add_smul_increment`: linear and quadratic invariants for the step
  `y + h • T.increment f t y h`.
* `TauCeti.ButcherTableau.map_oneStepSeq_increment` and
  `TauCeti.ButcherTableau.bilin_oneStepSeq_increment`: linear and quadratic invariants along the
  numerical solution on any mesh.
* `TauCeti.ButcherTableau.algStabMatrix_eq_zero_iff`: Cooper's condition entrywise,
  `b i * A i j + b j * A j i = b i * b j`.

## References

* G. J. Cooper, *Stability of Runge–Kutta methods for trajectory problems*, IMA J. Numer. Anal.
  **7** (1987), 1–13.
* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  Sections IV.1 and IV.2.
* J. M. Sanz-Serna, *Symplectic Runge–Kutta schemes for adjoint equations, automatic
  differentiation, optimal control, and more*, SIAM Review **58** (2016), 3–33, arXiv:1503.04021,
  Theorem 2.1, (2.8) and Lemma 2.5.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- **Cooper's condition** `b i * A i j + b j * A j i = b i * b j`, for all `i` and `j`, says
that the algebraic-stability matrix vanishes. -/
theorem algStabMatrix_eq_zero_iff :
    T.algStabMatrix = 0 ↔ ∀ i j, T.b i * T.A i j + T.b j * T.A j i = T.b i * T.b j := by
  simp only [← Matrix.ext_iff, algStabMatrix_apply, Matrix.zero_apply, sub_eq_zero]

variable {E P : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup P] [Module ℝ P] {T}
  {f : ℝ → E → E} {t h : ℝ} {y : E} {k : Fin s → E}

/-- **Conservation of a bilinear form.** Suppose that the algebraic-stability matrix of the tableau
vanishes and that the slopes `k` and `l` satisfy `B (k i) (Z i) + B (Y i) (l i) = 0` at the stage
points `Y i = y + h • ∑ j, A i j • k j` and `Z i = z + h • ∑ j, A i j • l j`. Then one step from
`(y, z)` preserves the value of `B` (Sanz-Serna, 2015, Lemma 2.5, for a partitioned method with
equal weights and coefficients). -/
theorem bilin_add_smul_sum_add_smul_sum_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hT : T.algStabMatrix = 0) (B : E →ₗ[ℝ] F →ₗ[ℝ] P) {z : F} {l : Fin s → F}
    (hB : ∀ i, B (k i) (z + h • ∑ j, T.A i j • l j) + B (y + h • ∑ j, T.A i j • k j) (l i) = 0) :
    B (y + h • ∑ i, T.b i • k i) (z + h • ∑ i, T.b i • l i) = B y z := by
  simp only [bilin_add_smul_sum_eq, hT, hB, Matrix.zero_apply, smul_zero, zero_smul,
    Finset.sum_const_zero, add_zero, sub_zero]

/-- **Linear invariants.** Every Runge–Kutta step preserves every linear invariant of the
field: if `ℓ (f t u) = 0` for all `t` and `u`, then `ℓ` takes the same value at the step
`y + h • ∑ i, b i • k i` as at `y`, for every stage vector `k`. -/
theorem map_add_smul_sum_eq_of_isStage {F : Type*} [FunLike F E P] [LinearMapClass F ℝ E P]
    (ℓ : F) (hℓ : ∀ t u, ℓ (f t u) = 0) (hk : T.IsStage f t y h k) :
    ℓ (y + h • ∑ i, T.b i • k i) = ℓ y := by
  have hki (i : Fin s) : ℓ (k i) = 0 := by
    rw [isStage_iff.mp hk i]
    exact hℓ _ _
  simp only [map_add, map_smul, map_sum, hki, smul_zero, Finset.sum_const_zero, add_zero]

/-- **Cooper's theorem.** If the algebraic-stability matrix of the tableau vanishes, that is
`b i * A i j + b j * A j i = b i * b j` for all `i` and `j`, every Runge–Kutta step preserves
every quadratic invariant of the field: if `B (f t u) u + B u (f t u) = 0` for all `t` and `u`,
then `B z z = B y y` for the step `z = y + h • ∑ i, b i • k i` and every stage vector `k`. -/
theorem bilin_add_smul_sum_eq_of_isStage (hT : T.algStabMatrix = 0) (B : E →ₗ[ℝ] E →ₗ[ℝ] P)
    (hB : ∀ t u, B (f t u) u + B u (f t u) = 0) (hk : T.IsStage f t y h k) :
    B (y + h • ∑ i, T.b i • k i) (y + h • ∑ i, T.b i • k i) = B y y := by
  refine bilin_add_smul_sum_add_smul_sum_eq hT B fun i ↦ ?_
  have hi := hB (t + T.c i * h) (y + h • ∑ j, T.A i j • k j)
  rwa [← isStage_iff.mp hk i] at hi

/-- If the algebraic-stability matrix of the tableau vanishes and the field is orthogonal to the
state, `⟪f t u, u⟫ = 0` for all `t` and `u`, every Runge–Kutta step preserves the norm:
`‖y + h • ∑ i, b i • k i‖ = ‖y‖` for every stage vector `k`. -/
theorem norm_add_smul_sum_eq_of_isStage {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : ℝ → F → F} {y : F} {k : Fin s → F} (hT : T.algStabMatrix = 0)
    (hf : ∀ t u, ⟪f t u, u⟫_ℝ = 0) (hk : T.IsStage f t y h k) :
    ‖y + h • ∑ i, T.b i • k i‖ = ‖y‖ := by
  have hB (t : ℝ) (u : F) : innerₗ F (f t u) u + innerₗ F u (f t u) = 0 := by
    rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_comm (f t u) u, hf, add_zero]
  have hnorm := bilin_add_smul_sum_eq_of_isStage hT (innerₗ F) hB hk
  rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hnorm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm

/-- The step `y + h • T.increment f t y h` preserves every linear invariant of the field. The stage
equations need not be solvable: if they do not have exactly one solution, the increment is `0` by
convention. -/
theorem map_add_smul_increment {F : Type*} [FunLike F E P] [LinearMapClass F ℝ E P]
    (ℓ : F) (hℓ : ∀ t u, ℓ (f t u) = 0) (t h : ℝ) (y : E) :
    ℓ (y + h • T.increment f t y h) = ℓ y := by
  by_cases hk : ∃! k, T.IsStage f t y h k
  · rw [increment_def]
    exact map_add_smul_sum_eq_of_isStage ℓ hℓ (isStage_stages hk)
  · simp [increment_def, stages_of_not_existsUnique hk]

/-- The step `y + h • T.increment f t y h` preserves every quadratic invariant of the field if the
algebraic-stability matrix vanishes. The stage equations need not be solvable: if they do not have
exactly one solution, the increment is `0` by convention. -/
theorem bilin_add_smul_increment (hT : T.algStabMatrix = 0) (B : E →ₗ[ℝ] E →ₗ[ℝ] P)
    (hB : ∀ t u, B (f t u) u + B u (f t u) = 0) (t h : ℝ) (y : E) :
    B (y + h • T.increment f t y h) (y + h • T.increment f t y h) = B y y := by
  by_cases hk : ∃! k, T.IsStage f t y h k
  · rw [increment_def]
    exact bilin_add_smul_sum_eq_of_isStage hT B hB (isStage_stages hk)
  · simp [increment_def, stages_of_not_existsUnique hk]

/-- Every linear invariant of the field is constant along the numerical solution, on every mesh.
The steps may have any sign and size. -/
theorem map_oneStepSeq_increment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FunLike F E P] [LinearMapClass F ℝ E P] {f : ℝ → E → E} (ℓ : F) (hℓ : ∀ t u, ℓ (f t u) = 0)
    (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (n : ℕ) :
    ℓ (oneStepSeq (T.increment f) t₀ h y₀ n) = ℓ y₀ := by
  induction n with
  | zero => rw [oneStepSeq_zero]
  | succ n ih => rw [oneStepSeq_succ, map_add_smul_increment ℓ hℓ, ih]

/-- If the algebraic-stability matrix vanishes, every quadratic invariant of the field is constant
along the numerical solution, on every mesh. The steps may have any sign and size. -/
theorem bilin_oneStepSeq_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} (hT : T.algStabMatrix = 0) (B : E →ₗ[ℝ] E →ₗ[ℝ] P)
    (hB : ∀ t u, B (f t u) u + B u (f t u) = 0) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (n : ℕ) :
    B (oneStepSeq (T.increment f) t₀ h y₀ n) (oneStepSeq (T.increment f) t₀ h y₀ n) = B y₀ y₀ := by
  induction n with
  | zero => rw [oneStepSeq_zero]
  | succ n ih => rw [oneStepSeq_succ, bilin_add_smul_increment hT B hB, ih]

end TauCeti.ButcherTableau
