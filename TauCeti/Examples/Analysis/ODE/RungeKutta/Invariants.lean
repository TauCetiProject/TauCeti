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
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Euler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Trapezoid
public import TauCeti.Analysis.ODE.RungeKutta.Invariants
import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability

/-!
# Examples: invariants of Runge–Kutta steps

* The algebraic-stability matrix does not vanish for the explicit Euler, Heun, implicit Euler and
  trapezoidal tableaux.
* For the rotation field `f t u = i u` of the plane `ℂ`, which conserves `|u|²`, the explicit Euler
  step multiplies `|u|²` by `1 + h²`. The condition on the tableau in Cooper's theorem cannot be
  dropped.
* The free rigid body `u' = u × (w u)` on `ℝ³`, with `w` the vector of inverse principal moments of
  inertia, conserves `|u|²` and `∑ w i * u i ^ 2`. So does every step of the implicit midpoint
  method.
* For `f t u = M u` with all column sums of `M` equal to `0`, every step of every tableau conserves
  the sum of the coordinates.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau
open scoped Matrix

/-- The algebraic-stability matrix of the explicit Euler tableau does not vanish. -/
theorem explicitEuler_algStabMatrix_ne_zero : explicitEuler.algStabMatrix ≠ 0 := fun h ↦ by
  have := algStabMatrix_eq_zero_iff.mp h 0 0
  norm_num at this

/-- The algebraic-stability matrix of Heun's tableau does not vanish. -/
theorem heun_algStabMatrix_ne_zero : heun.algStabMatrix ≠ 0 := fun h ↦ by
  have := algStabMatrix_eq_zero_iff.mp h 0 0
  norm_num [heun_A, heun_b] at this

/-- The algebraic-stability matrix of the implicit Euler tableau does not vanish. -/
theorem implicitEuler_algStabMatrix_ne_zero : implicitEuler.algStabMatrix ≠ 0 := fun h ↦ by
  have := algStabMatrix_eq_zero_iff.mp h 0 0
  norm_num at this

/-- The algebraic-stability matrix of the trapezoidal tableau does not vanish. -/
theorem trapezoid_algStabMatrix_ne_zero : trapezoid.algStabMatrix ≠ 0 := fun h ↦ by
  have := algStabMatrix_eq_zero_iff.mp h 0 0
  norm_num at this

/-- For the rotation field on `ℂ` the explicit Euler step multiplies `|u|²` by `1 + h²`. -/
theorem normSq_explicitEuler_rotation (t h : ℝ) (y : ℂ) :
    Complex.normSq (y + h • explicitEuler.increment (fun _ u ↦ Complex.I * u) t y h) =
      (1 + h ^ 2) * Complex.normSq y := by
  rw [explicitEuler_increment]
  simp [Complex.normSq_apply]
  ring

/-- The implicit midpoint method conserves both quadratic invariants of the free rigid body
`u' = u × (w u)`. No condition on `w` or on the step size is needed. -/
theorem implicitMidpoint_rigidBody (w : Fin 3 → ℝ) {t h : ℝ} {y : Fin 3 → ℝ}
    {k : Fin 1 → Fin 3 → ℝ} (hk : implicitMidpoint.IsStage (fun _ u ↦ u ⨯₃ (w * u)) t y h k) :
    (∑ i, (y + h • ∑ j, implicitMidpoint.b j • k j) i ^ 2 = ∑ i, y i ^ 2) ∧
      ∑ i, w i * (y + h • ∑ j, implicitMidpoint.b j • k j) i ^ 2 = ∑ i, w i * y i ^ 2 := by
  -- Both invariants are quadratic forms `∑ i, d i * u i ^ 2`, with `d = 1` and `d = w`.
  have key (d : Fin 3 → ℝ) (hd : ∀ u : Fin 3 → ℝ, u ⬝ᵥ (d * (u ⨯₃ (w * u))) = 0) :
      ∑ i, d i * (y + h • ∑ j, implicitMidpoint.b j • k j) i ^ 2 = ∑ i, d i * y i ^ 2 := by
    have hform (u v : Fin 3 → ℝ) : Matrix.toBilin' (Matrix.diagonal d) u v = u ⬝ᵥ (d * v) := by
      rw [Matrix.toBilin'_apply']
      congr 1
      ext i
      simp [Matrix.mulVec_diagonal]
    have hB (_ : ℝ) (u : Fin 3 → ℝ) :
        Matrix.toBilin' (Matrix.diagonal d) (u ⨯₃ (w * u)) u +
          Matrix.toBilin' (Matrix.diagonal d) u (u ⨯₃ (w * u)) = 0 := by
      rw [hform, hform, hd, add_zero, ← hd u]
      simp only [dotProduct, Pi.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have := bilin_add_smul_sum_eq_of_isStage implicitMidpoint_algStabMatrix hB hk
    rw [hform, hform] at this
    simp only [dotProduct, Pi.mul_apply] at this
    convert this using 2 <;> ring
  constructor
  · simpa using key 1 fun u ↦ by
      simp [dotProduct, Fin.sum_univ_three, cross_apply]
      ring
  · exact key w fun u ↦ by
      simp [dotProduct, Fin.sum_univ_three, cross_apply]
      ring

/-- If all column sums of `M` are `0`, then every step of every Runge–Kutta method for `u' = M u`
conserves the sum of the coordinates. -/
theorem sum_apply_step_of_columnSums {s : ℕ} (T : ButcherTableau s) {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : ∀ j, ∑ i, M i j = 0) (t h : ℝ) (y : ι → ℝ) :
    ∑ i, (y + h • T.increment (fun _ u ↦ M *ᵥ u) t y h) i = ∑ i, y i := by
  let ℓ : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hℓ (u : ι → ℝ) : ℓ u = ∑ i, u i := by simp [ℓ, LinearMap.sum_apply]
  have hM' (_ : ℝ) (u : ι → ℝ) : ℓ (M *ᵥ u) = 0 := by
    simp only [hℓ, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hM]
  rw [← hℓ, ← hℓ]
  exact map_add_smul_increment (f := fun _ u ↦ M *ᵥ u) hM' t h y

end TauCeti.Examples.ButcherTableau
