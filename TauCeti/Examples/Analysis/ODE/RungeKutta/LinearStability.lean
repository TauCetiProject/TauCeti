/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.RungeKutta.ClassicalRK4
public import TauCeti.Analysis.ODE.RungeKutta.LinearStability
public import TauCeti.Examples.Analysis.ODE.RungeKutta.OrderConditions

/-!
# Checks for stability regions, A-stability and L-stability

* `z = -2` lies in the stability region of the explicit Euler method and `z = -21/10` does not.
  Heun's method has `R (-2) = 1` and `R (-21/10) = 221/200`.
* Kutta's third-order method has `R (-5/2) = -47/48` and `R (-13/5) = -431/375`, and the
  classical Runge–Kutta method `R (-27/10) = 70307/80000` and `R (-14/5) = 639/625`. So the first
  point of each pair lies in the stability region and the second does not; they bracket the left
  ends, about `-2.51` and `-2.79`, of the real stability intervals.
* `z = 1` is not in the stability region of the implicit Euler method, because `det (1 - A) = 0`,
  although the junk value `R 1 = 1` has norm `1`: without the determinant condition the region
  would contain it. The implicit Euler method has `R (-1) = 1/2` and `R (1/2) = 2`.
* The tableau `A = (1, 0; 0, -1)`, `b = (1, 0)` has `det (1 - z A) = (1 - z) (1 + z)`, which
  vanishes at `z = -1`, so it is not A-stable, although its stability function is `(1 - z)⁻¹`
  away from `z = ±1`, like that of the implicit Euler method.
* The stability region of Heun's method is bounded, and Heun's method is not A-stable. The condition
  on `b` cannot be dropped: the explicit tableau with `b = 0` has the stability region `ℂ` and is
  A-stable. It is not necessary either: for `A = (0, 0; 1, 0)` and `b = (-1, 1)`, `∑ i, b i = 0` and
  `R z = 1 + z ^ 2`, whose region is bounded. The stability region of the implicit Euler method,
  which is not explicit, is unbounded.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau Matrix

/-! ### The explicit Euler and Heun methods -/

example : (-2 : ℂ) ∈ explicitEuler.stabilityRegion := by
  rw [stabilityRegion_explicitEuler, Metric.mem_closedBall, dist_eq_norm]
  norm_num

example : (-21 / 10 : ℂ) ∉ explicitEuler.stabilityRegion := by
  rw [stabilityRegion_explicitEuler, Metric.mem_closedBall, dist_eq_norm]
  norm_num

example : heun.stabilityFunction (-2) = 1 := by
  norm_num

example : heun.stabilityFunction (-21 / 10) = 221 / 200 := by
  norm_num

/-! ### Kutta's third-order method and the classical Runge–Kutta method -/

open TauCeti.Examples.OrderConditions in
/-- The stability function of Kutta's third-order method is the Taylor polynomial
`1 + z + z ^ 2 / 2 + z ^ 3 / 6`. -/
theorem stabilityFunction_kutta3 (z : ℂ) :
    kutta3.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  rw [stabilityFunction_eq_sum_of_orderConditions kutta3_isExplicit kutta3_c_eq_sum (by norm_num)
    kutta3_orderConditions.1]
  simp [Finset.sum_range_succ, Nat.factorial]

open TauCeti.Examples.OrderConditions in
example : kutta3.stabilityFunction (-5 / 2) = -47 / 48 ∧
    kutta3.stabilityFunction (-13 / 5) = -431 / 375 := by
  norm_num [stabilityFunction_kutta3]

open TauCeti.Examples.OrderConditions in
example : (-5 / 2 : ℂ) ∈ kutta3.stabilityRegion ∧ (-13 / 5 : ℂ) ∉ kutta3.stabilityRegion := by
  simp only [mem_stabilityRegion_iff_of_isExplicit kutta3_isExplicit, stabilityFunction_kutta3]
  norm_num [Complex.norm_real]

example : rk4.stabilityFunction (-27 / 10) = 70307 / 80000 ∧
    rk4.stabilityFunction (-14 / 5) = 639 / 625 := by
  norm_num

example : (-27 / 10 : ℂ) ∈ rk4.stabilityRegion ∧ (-14 / 5 : ℂ) ∉ rk4.stabilityRegion := by
  simp only [mem_stabilityRegion_iff_of_isExplicit rk4_isExplicit, stabilityFunction_rk4]
  norm_num [Complex.norm_real]

/-! ### The implicit Euler method -/

/-- The point `1` is not in the stability region of the implicit Euler method, although the junk
value of the stability function there has norm `1`. -/
example : (1 : ℂ) ∉ implicitEuler.stabilityRegion ∧ ‖implicitEuler.stabilityFunction 1‖ = 1 := by
  simp

example : implicitEuler.stabilityFunction (-1) = 1 / 2 := by
  rw [stabilityFunction_implicitEuler (by norm_num)]
  norm_num

example : implicitEuler.stabilityFunction (1 / 2) = 2 := by
  rw [stabilityFunction_implicitEuler (by norm_num)]
  norm_num

/-! ### The determinant condition -/

/-- The tableau `A = (1, 0; 0, -1)`, `b = (1, 0)`, `c = (1, -1)`. -/
noncomputable def diagonalOneNegOne : TauCeti.ButcherTableau 2 :=
  ⟨!![1, 0; 0, -1], ![1, 0], ![1, -1]⟩

/-- `det (1 - z A) = (1 - z) (1 + z)` for the tableau `A = (1, 0; 0, -1)`. -/
theorem det_one_sub_smul_diagonalOneNegOne (z : ℂ) :
    (1 - z • diagonalOneNegOne.A.map ((↑) : ℝ → ℂ)).det = (1 - z) * (1 + z) := by
  simp [diagonalOneNegOne, det_fin_two]

/-- Away from `z = ±1` the tableau `A = (1, 0; 0, -1)`, `b = (1, 0)` has the stability function
`(1 - z)⁻¹` of the implicit Euler method. -/
example {z : ℂ} (hz : (1 - z) * (1 + z) ≠ 0) :
    diagonalOneNegOne.stabilityFunction z = (1 - z)⁻¹ := by
  have h₁ : 1 - z ≠ 0 := left_ne_zero_of_mul hz
  have h₂ : 1 + z ≠ 0 := right_ne_zero_of_mul hz
  rw [stabilityFunction_eq_of_forall_eq (u := ![(1 - z)⁻¹, (1 + z)⁻¹])
    (by rwa [det_one_sub_smul_diagonalOneNegOne]) fun i ↦ by
      fin_cases i <;> simp [diagonalOneNegOne, Fin.sum_univ_two] <;> field_simp <;> ring]
  simp [diagonalOneNegOne, Fin.sum_univ_two]
  field_simp
  ring

/-- The tableau `A = (1, 0; 0, -1)`, `b = (1, 0)` is not A-stable: at `z = -1` the matrix
`1 - z A` is singular. -/
example : ¬diagonalOneNegOne.IsAStable := fun h ↦
  (mem_stabilityRegion_iff.mp (isAStable_iff.mp h (-1) (by norm_num))).1
    (by rw [det_one_sub_smul_diagonalOneNegOne]; norm_num)

/-! ### Explicit methods -/

/-- The stability region of Heun's method is bounded. -/
example : Bornology.IsBounded heun.stabilityRegion :=
  isBounded_stabilityRegion_of_isExplicit heun_isExplicit
    (by norm_num [heun_b, Fin.sum_univ_two])

/-- Heun's method is not A-stable. -/
example : ¬heun.IsAStable :=
  not_isAStable_of_isExplicit heun_isExplicit (by norm_num [heun_b, Fin.sum_univ_two])

/-- The explicit tableau with one stage, `A = 0`, `b = 0` and `c = 0`. -/
def zeroWeights : TauCeti.ButcherTableau 1 := ⟨0, 0, 0⟩

/-- With `b = 0` the method leaves every initial value fixed: its stability region is `ℂ` and it is
A-stable. -/
example : zeroWeights.stabilityRegion = Set.univ ∧ zeroWeights.IsAStable := by
  have hT : zeroWeights.IsExplicit := isExplicit_iff.mpr fun _ _ _ ↦ rfl
  have h (m : ℕ) : zeroWeights.b ⬝ᵥ (zeroWeights.A ^ m *ᵥ fun _ ↦ 1) = 0 := by
    simp [zeroWeights]
  exact ⟨stabilityRegion_eq_univ_of_isExplicit hT h, (isAStable_iff_of_isExplicit hT).mpr h⟩

/-- The explicit tableau `A = (0, 0; 1, 0)`, `b = (-1, 1)`, `c = (0, 1)`. -/
def differenceWeights : TauCeti.ButcherTableau 2 := ⟨!![0, 0; 1, 0], ![-1, 1], ![0, 1]⟩

/-- The weights of `differenceWeights` have sum `0`, but its stability region is bounded, since
`bᵀ A 𝟙 = 1`. -/
example : ∑ i, differenceWeights.b i = 0 ∧
    Bornology.IsBounded differenceWeights.stabilityRegion := by
  have hT : differenceWeights.IsExplicit := isExplicit_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [differenceWeights]
  refine ⟨by simp [differenceWeights], (isBounded_stabilityRegion_iff_of_isExplicit hT).mpr
    ⟨1, ?_⟩⟩
  simp [differenceWeights, dotProduct, mulVec, Fin.sum_univ_two]

/-- The stability region of the implicit Euler method is unbounded, since the method is A-stable. -/
example : ¬Bornology.IsBounded implicitEuler.stabilityRegion :=
  implicitEuler_isAStable.not_isBounded_stabilityRegion

end TauCeti.Examples.ButcherTableau
