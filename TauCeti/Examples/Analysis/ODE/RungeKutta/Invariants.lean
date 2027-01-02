/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Analysis.ODE.RungeKutta.Embedded
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Invariants
public import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability
import TauCeti.Analysis.ODE.RungeKutta.StageBranch

/-!
# Checks for linear and quadratic invariants of Runge–Kutta steps

The first examples test Cooper's theorem `TauCeti.ButcherTableau.bilin_add_smul_sum_eq_of_isStage`
and its norm form `TauCeti.ButcherTableau.norm_add_smul_sum_eq_of_isStage` on the rotation field
`f t u = I u` of `ℂ`, the harmonic oscillator `q' = p`, `p' = -q` written in the variable
`u = p + i q`. Its quadratic invariant is `|u|² = q² + p²`, and `⟪I u, u⟫ = 0`.

* The implicit midpoint tableau satisfies Cooper's condition, so every step of the method on
  the rotation field preserves `|u|`.
* The explicit Euler tableau does not, and its step of size `1` from `1` is `1 + I`, of
  modulus `√2`: the condition on the tableau cannot be dropped. In general its step of size `h`
  multiplies `|u|²` by `1 + h²`.
* An explicit tableau satisfies Cooper's condition only when all its weights vanish, in which
  case every step is the identity, so no explicit tableau of positive order satisfies the
  condition. In particular the algebraic-stability matrix does not vanish for the explicit Euler
  and Heun tableaux. For the implicit Euler and trapezoidal tableaux see
  `implicitEuler_algStabMatrix` and `trapezoid_algStabMatrix` in
  `TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability`.

Two further systems have other invariants.

* The free rigid body `u' = u × (w u)` on `ℝ³`, with `w` the vector of inverse principal moments of
  inertia, conserves `|u|²` and `∑ w i * u i ^ 2`. So does every step of a method with vanishing
  algebraic-stability matrix, such as the implicit midpoint method and the two-stage Gauss method:
  this condition on the tableau guarantees conservation, for steps of any size. For every tableau
  and every initial time `t` and state `y` there is a `δ > 0`, depending on `t` and `y`, such that
  the stage equations from `y` at time `t` have a solution for every step `h` with `|h| < δ`.
* For `f t u = M u` with all column sums of `M` equal to `0`, every step of every tableau conserves
  the sum of the coordinates.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau
open scoped InnerProductSpace Matrix

/-- **The implicit midpoint method conserves energy on the rotation field.** Every step
`y + h • ∑ i, b i • k i` of the implicit midpoint method for `f t u = I u` has modulus `|y|`. -/
theorem implicitMidpoint_norm_step_I_mul {t h : ℝ} {y : ℂ} {k : Fin 1 → ℂ}
    (hk : implicitMidpoint.IsStage (fun _ u ↦ Complex.I * u) t y h k) :
    ‖y + h • ∑ i, implicitMidpoint.b i • k i‖ = ‖y‖ :=
  norm_add_smul_sum_eq_of_isStage implicitMidpoint_algStabMatrix (fun _ u ↦ by
    -- `⟪I u, u⟫ = Re (u conj (I u)) = Re (-I |u|²) = 0`
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring) hk

/-- **Cooper's condition cannot be dropped.** The explicit Euler step of size `1` from `1` on
the rotation field `f t u = I u` is `1 + I`, of modulus `√2 ≠ 1`. -/
theorem explicitEuler_norm_step_I_mul :
    ‖(1 : ℂ) + (1 : ℝ) • ∑ i, explicitEuler.b i • explicitEuler.stages
      (fun _ u ↦ Complex.I * u) 0 1 1 i‖ = Real.sqrt 2 := by
  have hstep : (1 : ℂ) + (1 : ℝ) • ∑ i, explicitEuler.b i • explicitEuler.stages
      (fun _ u ↦ Complex.I * u) 0 1 1 i = 1 + Complex.I := by
    simp [explicitEuler_stages_apply]
  rw [hstep, Complex.norm_eq_sqrt_sq_add_sq]
  norm_num

/-- An explicit tableau satisfies Cooper's condition only when all its weights vanish: the
diagonal entries of its algebraic stability matrix are `-(b i)²`. -/
theorem b_eq_zero_of_isExplicit_of_algStabMatrix_eq_zero {s : ℕ}
    {T : TauCeti.ButcherTableau s} (hT : T.IsExplicit) (hM : T.algStabMatrix = 0) : T.b = 0 := by
  funext i
  have hi := (algStabMatrix_eq_zero_iff T).mp hM i i
  rw [isExplicit_iff.mp hT i i le_rfl, mul_zero, add_zero, eq_comm, mul_self_eq_zero] at hi
  exact hi

/-- The algebraic-stability matrix of the explicit Euler tableau does not vanish. -/
theorem explicitEuler_algStabMatrix_ne_zero : explicitEuler.algStabMatrix ≠ 0 := fun h ↦ by
  have := (algStabMatrix_eq_zero_iff _).mp h 0 0
  norm_num at this

/-- The algebraic-stability matrix of Heun's tableau does not vanish. -/
theorem heun_algStabMatrix_ne_zero : heun.algStabMatrix ≠ 0 := fun h ↦ by
  have := (algStabMatrix_eq_zero_iff _).mp h 0 0
  norm_num [heun_A, heun_b] at this

/-- For the rotation field on `ℂ` the explicit Euler step multiplies `|u|²` by `1 + h²`. -/
theorem normSq_explicitEuler_rotation (t h : ℝ) (y : ℂ) :
    Complex.normSq (y + h • explicitEuler.increment (fun _ u ↦ Complex.I * u) t y h) =
      (1 + h ^ 2) * Complex.normSq y := by
  rw [explicitEuler_increment]
  simp [Complex.normSq_apply]
  ring

/-- For every tableau, every `w` and every initial time `t` and state `y` there is a `δ > 0`,
depending on all of them, such that the stage equations for the free rigid body `u' = u × (w u)`
from `y` at time `t` have a solution for every step `h` with `|h| < δ`. -/
theorem exists_isStage_rigidBody {s : ℕ} (T : ButcherTableau s) (w : Fin 3 → ℝ) (t : ℝ)
    (y : Fin 3 → ℝ) :
    ∃ δ > 0, ∀ h : ℝ, |h| < δ → ∃ k, T.IsStage (fun _ u ↦ u ⨯₃ (w * u)) t y h k := by
  have hf : ContDiff ℝ (1 : ℕ) (Function.uncurry fun (_ : ℝ) (u : Fin 3 → ℝ) ↦ u ⨯₃ (w * u)) := by
    simp only [Function.uncurry_def, cross_apply]
    refine contDiff_pi.2 fun i ↦ ?_
    fin_cases i <;> dsimp <;> fun_prop
  obtain ⟨δ, hδ, k, -, hk, -⟩ := T.exists_stageBranch le_rfl hf t y
  exact ⟨δ, hδ, fun h hh ↦ ⟨k h, hk h (by simpa using hh)⟩⟩

/-- **Conservation laws of the rigid body.** If the algebraic-stability matrix of the tableau
vanishes, every step for the free rigid body `u' = u × (w u)` conserves both of its quadratic
invariants `∑ i, u i ^ 2` and `∑ i, w i * u i ^ 2`. No condition on `w` or on the step size is
needed. This applies to the implicit midpoint method (`implicitMidpoint_algStabMatrix`) and to the
two-stage Gauss method (`gaussLegendre_algStabMatrix`). -/
theorem sum_sq_and_sum_mul_sq_rigidBody {s : ℕ} {T : ButcherTableau s} (hT : T.algStabMatrix = 0)
    (w : Fin 3 → ℝ) {t h : ℝ} {y : Fin 3 → ℝ} {k : Fin s → Fin 3 → ℝ}
    (hk : T.IsStage (fun _ u ↦ u ⨯₃ (w * u)) t y h k) :
    (∑ i, (y + h • ∑ j, T.b j • k j) i ^ 2 = ∑ i, y i ^ 2) ∧
      ∑ i, w i * (y + h • ∑ j, T.b j • k j) i ^ 2 = ∑ i, w i * y i ^ 2 := by
  -- Both invariants are quadratic forms `∑ i, d i * u i ^ 2`, with `d = 1` and `d = w`.
  have key (d : Fin 3 → ℝ) (hd : ∀ u : Fin 3 → ℝ, (d * u) ⬝ᵥ u ⨯₃ (w * u) = 0) :
      ∑ i, d i * (y + h • ∑ j, T.b j • k j) i ^ 2 = ∑ i, d i * y i ^ 2 := by
    have hform (u v : Fin 3 → ℝ) : Matrix.toBilin' (Matrix.diagonal d) u v = (d * u) ⬝ᵥ v := by
      simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec_diagonal, mul_left_comm, mul_assoc]
    have hB (_ : ℝ) (u : Fin 3 → ℝ) :
        Matrix.toBilin' (Matrix.diagonal d) (u ⨯₃ (w * u)) u +
          Matrix.toBilin' (Matrix.diagonal d) u (u ⨯₃ (w * u)) = 0 := by
      rw [hform, hform, hd, add_zero, ← hd u]
      simp only [dotProduct, Pi.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have := bilin_add_smul_sum_eq_of_isStage hT _ hB hk
    rw [hform, hform] at this
    simp only [dotProduct, Pi.mul_apply] at this
    convert this using 2 <;> ring
  exact ⟨by simpa using key 1 fun u ↦ by rw [one_mul, dot_self_cross],
    key w fun u ↦ dot_cross_self u (w * u)⟩

/-- If all column sums of `M` are `0`, then every step of every Runge–Kutta method for `u' = M u`
conserves the sum of the coordinates. -/
theorem sum_add_smul_increment_mulVec_of_sum_col_eq_zero {s : ℕ}
    (T : ButcherTableau s) {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : ∀ j, ∑ i, M i j = 0) (t h : ℝ) (y : ι → ℝ) :
    ∑ i, (y + h • T.increment (fun _ u ↦ M *ᵥ u) t y h) i = ∑ i, y i := by
  let ℓ : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hℓ (u : ι → ℝ) : ℓ u = ∑ i, u i := by simp [ℓ, LinearMap.sum_apply]
  have hM' (_ : ℝ) (u : ι → ℝ) : ℓ (M *ᵥ u) = 0 := by
    simp only [hℓ, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hM]
  rw [← hℓ, ← hℓ]
  exact map_add_smul_increment (f := fun _ u ↦ M *ᵥ u) ℓ hM' t h y

end TauCeti.Examples.ButcherTableau

