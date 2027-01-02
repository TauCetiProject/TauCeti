/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.OneStep.Basic
public import TauCeti.Analysis.ODE.RungeKutta.ANStability
public import TauCeti.Analysis.ODE.RungeKutta.Embedded
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Order.Conditions
public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The stability function of a Runge–Kutta method

The **stability function** of a Butcher tableau `(A, b, c)` with `s` stages is

  `R z = 1 + z bᵀ (1 - z A)⁻¹ 𝟙`,

with `A` and `b` mapped to `ℂ` and `𝟙` the vector with all entries `1`. Where `det (1 - z A)` is
not a unit the matrix inverse is Mathlib's junk value `0`, and `R z = 1`.

On the linear test equation `y' = λ y`, in any complex vector space, one step of size `h` of the
Runge–Kutta method multiplies the initial value by `R (h λ)`: when `det (1 - h λ A) ≠ 0` the stage
equations have exactly one solution, and every stage vector `k` gives
`y + h • ∑ i, b i • k i = R (h λ) • y`. Where the determinant vanishes the increment function has
the junk value `0`, which agrees with `R (h λ) = 1`. Linear stability of a method is therefore read
off from `R`, which is what stability regions, A-stability and L-stability are built from.

Where `det (1 - z A) ≠ 0`, the stability function is the quotient of two determinants,
`R z = det (1 - z A + z 𝟙 bᵀ) / det (1 - z A)`, a rational function of `z` with numerator and
denominator of degree at most `s`. For an explicit tableau `A` is strictly lower triangular, so
`det (1 - z A) = 1`, the inverse is the finite geometric series `∑ m < s, (z A) ^ m`, and `R` is the
polynomial `1 + ∑ m < s, (bᵀ A ^ m 𝟙) z ^ (m + 1)`. If the tableau satisfies the tree conditions
through `s`, the coefficients are `bᵀ A ^ m 𝟙 = 1 / (m + 1)!` and `R` is the Taylor polynomial of
degree `s` of the exponential. The same holds for an explicit tableau with `s ≤ 4` stages and
`c = A 𝟙` that satisfies the order conditions through `s`, since these give the same coefficients.

The stability function is the AN-stability function `TauCeti.ButcherTableau.anStabilityFunction`
at the constant vector `(z, …, z)`, that is, for an autonomous test equation.

## Main declarations

* `TauCeti.ButcherTableau.stabilityFunction`: the stability function `R`.

## Main results

* `TauCeti.ButcherTableau.anStabilityFunction_const`: `R` is the AN-stability function at a
  constant vector.
* `TauCeti.ButcherTableau.norm_stabilityFunction_eq_one_of_algStabMatrix_eq_zero`: `‖R z‖ = 1` on
  the imaginary axis if the algebraic-stability matrix vanishes.
* `TauCeti.ButcherTableau.stabilityFunction_eq_of_forall_eq`: `R z = 1 + z ∑ i, b i u i` for every
  solution `u` of `u = 𝟙 + z A u`, when `det (1 - z A) ≠ 0`.
* `TauCeti.ButcherTableau.existsUnique_isStage_smul`: the stage equations of the test equation
  have exactly one solution when `det (1 - h λ A) ≠ 0`, and by
  `TauCeti.ButcherTableau.existsUnique_isStage_smul_iff` on a nonzero complex vector space only
  then.
* `TauCeti.ButcherTableau.add_smul_sum_eq_stabilityFunction_smul`,
  `TauCeti.ButcherTableau.add_smul_increment_eq_stabilityFunction_smul`: one step of the method on
  the test equation multiplies by `R (h λ)`;
  `TauCeti.ButcherTableau.add_smul_sum_eq_stabilityFunction_mul` is the form on `ℂ`.
* `TauCeti.ButcherTableau.oneStepSeq_increment_smul_eq_prod_smul`,
  `TauCeti.ButcherTableau.oneStepSeq_increment_smul_const_eq_pow_smul`: on the test equation the
  numerical solution on a mesh with steps `h m` is
  `Y n = (∏ m < n, R (h m λ)) • Y 0`, and `Y n = R (h λ) ^ n • Y 0` for a constant step `h`.
* `TauCeti.ButcherTableau.stabilityFunction_eq_det_div`: the determinant quotient.
* `TauCeti.ButcherTableau.stabilityFunction_of_stages_one`: a one-stage tableau `A = (a)`,
  `b = (β)` has `R z = 1 + z β / (1 - z a)`.
* `TauCeti.ButcherTableau.det_one_sub_smul_eq_one_of_isExplicit`,
  `TauCeti.ButcherTableau.stabilityFunction_eq_of_isExplicit`: for an explicit tableau,
  `det (1 - z A) = 1` and `R` is the polynomial above.
* `TauCeti.ButcherTableau.stabilityFunction_eq_sum_of_treeConditions`: an explicit tableau that
  satisfies the tree conditions through its number of stages `s` has
  `R z = ∑ k ≤ s, z ^ k / k!`.
* `TauCeti.ButcherTableau.stabilityFunction_eq_sum_of_orderConditions`: the same for an explicit
  tableau with `s ≤ 4` stages and `c = A 𝟙` that satisfies the order conditions through `s`.
* `TauCeti.ButcherTableau.stabilityFunction_explicitEuler`,
  `TauCeti.ButcherTableau.stabilityFunction_heun`: the explicit Euler method has `R z = 1 + z`, and
  Heun's method `R z = 1 + z + z ^ 2 / 2`.

## References

* J. C. Butcher, *Runge–Kutta methods*, Scholarpedia **2**(9):3147, 2007, section Stability.
* E. Süli, *Numerical solution of ordinary differential equations*, lecture notes, University of
  Oxford, 2022, Section 2.5.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, 2nd ed., Springer, 1996,
  Section IV.3.
-/

public section

open Finset Matrix

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The **stability function** `R z = 1 + z bᵀ (1 - z A)⁻¹ 𝟙` of a tableau, with `A` and `b`
mapped to `ℂ`. Where `det (1 - z A)` is not a unit the matrix inverse is the junk value `0`, and
`R z = 1`. -/
noncomputable def stabilityFunction (z : ℂ) : ℂ :=
  1 + z * ∑ i, (T.b i : ℂ) * ((1 - z • T.A.map ((↑) : ℝ → ℂ))⁻¹ *ᵥ fun _ ↦ (1 : ℂ)) i

/-- Unfolding `stabilityFunction`, with no condition on `det (1 - z A)`. -/
theorem stabilityFunction_def (z : ℂ) :
    T.stabilityFunction z =
      1 + z * ∑ i, (T.b i : ℂ) * ((1 - z • T.A.map ((↑) : ℝ → ℂ))⁻¹ *ᵥ fun _ ↦ (1 : ℂ)) i :=
  (rfl)

/-- The stability function at `z = 0` is `1`. -/
@[simp]
theorem stabilityFunction_zero : T.stabilityFunction 0 = 1 := by
  simp [stabilityFunction_def]

/-- Where `det (1 - z A) = 0` the stability function takes the junk value `1`. -/
theorem stabilityFunction_of_det_eq_zero {z : ℂ} (hz : (1 - z • T.A.map ((↑) : ℝ → ℂ)).det = 0) :
    T.stabilityFunction z = 1 := by
  rw [stabilityFunction_def, nonsing_inv_apply_not_isUnit _ (by simp [hz])]
  simp

/-- For a constant vector `(z, …, z)`, the matrix `1 - A Z` of the AN-stability function is
`1 - z A`. -/
private theorem one_sub_mul_diagonal_const (z : ℂ) :
    1 - T.A.map ((↑) : ℝ → ℂ) * diagonal (fun _ ↦ z) = 1 - z • T.A.map ((↑) : ℝ → ℂ) := by
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]

/-- The stability function is the AN-stability function at the constant vector `(z, …, z)`. -/
@[simp]
theorem anStabilityFunction_const (z : ℂ) :
    T.anStabilityFunction (fun _ ↦ z) = T.stabilityFunction z := by
  rw [anStabilityFunction_def, stabilityFunction_def, one_sub_mul_diagonal_const, mul_sum]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)

variable {T}

/-- **Unit modulus on the imaginary axis.** If the algebraic-stability matrix of the tableau
vanishes, its stability function satisfies `‖R z‖ = 1` for every `z` with real part `0`. Where
`det (1 - z A) = 0`, `R z` is `1` by convention. -/
theorem norm_stabilityFunction_eq_one_of_algStabMatrix_eq_zero (hT : T.algStabMatrix = 0) {z : ℂ}
    (hz : z.re = 0) : ‖T.stabilityFunction z‖ = 1 := by
  rw [← anStabilityFunction_const]
  exact norm_anStabilityFunction_eq_one_of_algStabMatrix_eq_zero hT fun _ ↦ hz

/-- The vector `u = (1 - z A)⁻¹ 𝟙` solves `u = 𝟙 + z A u` when `det (1 - z A) ≠ 0`. -/
theorem one_sub_smul_inv_mulVec_apply {z : ℂ}
    (hz : (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) (i : Fin s) :
    ((1 - z • T.A.map ((↑) : ℝ → ℂ))⁻¹ *ᵥ fun _ ↦ (1 : ℂ)) i =
      1 + z * ∑ j, (T.A i j : ℂ) * ((1 - z • T.A.map ((↑) : ℝ → ℂ))⁻¹ *ᵥ fun _ ↦ (1 : ℂ)) j := by
  have h := T.one_sub_mul_diagonal_inv_mulVec_apply (z := fun _ ↦ z)
    (by rwa [one_sub_mul_diagonal_const]) i
  rw [one_sub_mul_diagonal_const] at h
  rw [h, mul_sum]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)

/-- `R z` computed from any solution `u` of `u = 𝟙 + z A u`, when `det (1 - z A) ≠ 0`:
`R z = 1 + z ∑ i, b i u i`. -/
theorem stabilityFunction_eq_of_forall_eq {z : ℂ} {u : Fin s → ℂ}
    (hz : (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0)
    (hu : ∀ i, u i = 1 + z * ∑ j, (T.A i j : ℂ) * u j) :
    T.stabilityFunction z = 1 + z * ∑ i, (T.b i : ℂ) * u i := by
  rw [← anStabilityFunction_const, anStabilityFunction_eq_of_forall_eq
    (by rwa [one_sub_mul_diagonal_const]) fun i ↦ (hu i).trans ?_, mul_sum]
  · exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)
  · rw [mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)

/-! ### The linear test equation -/

section TestEquation

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {lam : ℂ} {t h : ℝ} {y : E} {k : Fin s → E}

/-- The scaled stages of the test equation: if `k` is a stage vector of `y' = λ y` and
`det (1 - h λ A) ≠ 0`, then `h • k i = (h λ u i) • y`, where `u = (1 - h λ A)⁻¹ 𝟙`. -/
theorem smul_eq_of_isStage_smul
    (hdet : (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0)
    (hk : T.IsStage (fun _ u ↦ lam • u) t y h k) (i : Fin s) :
    h • k i = ((h * lam) * ((1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ))⁻¹ *ᵥ
      fun _ ↦ (1 : ℂ)) i) • y := by
  set M := 1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ) with hM
  -- The scaled stages `w = h • k` satisfy `∑ j, M i j • w j = (h λ) • y`.
  have hw (l : Fin s) : ∑ j, M l j • (h • k j) = ((h : ℂ) * lam) • y := by
    have hl : h • k l = ((h : ℂ) * lam) • y + ∑ j, ((h : ℂ) * lam * T.A l j) • (h • k j) := by
      conv_lhs => rw [isStage_iff.mp hk l]
      simp only [smul_add, smul_sum, ← Complex.coe_smul, smul_smul]
      exact congrArg _ (sum_congr rfl fun j _ ↦ congrArg (· • k j) (by ring))
    have hMl (j : Fin s) : M l j = (if l = j then 1 else 0) - (h : ℂ) * lam * T.A l j := by
      simp [hM, Matrix.one_apply]
    simp only [hMl, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ,
      ite_true]
    rw [hl]
    abel
  calc h • k i = ∑ j, (M⁻¹ * M) i j • (h • k j) := by
        rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
        simp [Matrix.one_apply, ite_smul]
    _ = ∑ l, M⁻¹ i l • ∑ j, M l j • (h • k j) := by
        simp only [Matrix.mul_apply, sum_smul, smul_sum, smul_smul]
        exact sum_comm
    _ = _ := by
        simp only [hw, smul_smul, ← sum_smul, mulVec, dotProduct, mul_one]
        congr 1
        rw [← sum_mul]
        ring

/-- **The stage equations of the test equation.** If `det (1 - h λ A) ≠ 0`, the stage equations of
`y' = λ y` have exactly one solution, in every complex vector space. -/
theorem existsUnique_isStage_smul
    (hdet : (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) :
    ∃! k, T.IsStage (fun _ u ↦ lam • u) t y h k := by
  obtain ⟨u, hu_def⟩ : ∃ u, (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ))⁻¹ *ᵥ
      (fun _ ↦ (1 : ℂ)) = u := ⟨_, rfl⟩
  have hu (i : Fin s) : u i = 1 + (h * lam) * ∑ j, (T.A i j : ℂ) * u j := by
    simpa only [hu_def] using one_sub_smul_inv_mulVec_apply hdet i
  -- With `k j = (λ u j) • y`, the stage argument `y + h • ∑ j, A i j • k j` is `u i • y`.
  have hsum (i : Fin s) : y + h • ∑ j, T.A i j • ((lam * u j) • y) = u i • y := by
    rw [hu i, add_smul, one_smul, mul_sum, sum_smul, smul_sum]
    refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
    rw [← Complex.coe_smul h, ← Complex.coe_smul (T.A i j), smul_smul, smul_smul]
    exact congrArg (· • y) (by ring)
  refine ⟨fun i ↦ (lam * u i) • y, isStage_iff.mpr fun i ↦ ?_, fun k' hk' ↦ funext fun i ↦ ?_⟩
  · simp only [hsum, smul_smul]
  · have hk'' (j : Fin s) : h • k' j = h • ((lam * u j) • y) := by
      rw [smul_eq_of_isStage_smul hdet hk', hu_def, ← Complex.coe_smul, smul_smul, mul_assoc]
    have hsum' : h • ∑ j, T.A i j • k' j = h • ∑ j, T.A i j • ((lam * u j) • y) := by
      simp only [smul_sum, smul_comm h (T.A i _), hk'']
    rw [isStage_iff.mp hk' i]
    simp only [hsum', hsum, smul_smul]

/-- On a nonzero complex vector space the stage equations of `y' = λ y` have exactly one solution
if and only if `det (1 - h λ A) ≠ 0`. -/
theorem existsUnique_isStage_smul_iff [Nontrivial E] :
    (∃! k, T.IsStage (fun _ u ↦ lam • u) t y h k) ↔
      (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0 := by
  refine ⟨fun hk hdet ↦ ?_, existsUnique_isStage_smul⟩
  obtain ⟨k, hk, huniq⟩ := hk
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at hv
  have hv' (i : Fin s) : v i = h * lam * ∑ j, (T.A i j : ℂ) * v j := by
    simpa [mulVec, dotProduct] using congrFun hv i
  -- Adding the null vector `v` to a stage vector gives another one.
  refine hv0 (funext fun i ↦ (smul_eq_zero.1 ?_).resolve_right hw)
  refine left_eq_add.1 (congrFun (huniq (fun i ↦ k i + v i • w) (isStage_iff.2 fun i ↦ ?_)) i).symm
  have hsum : lam • h • ∑ j, T.A i j • v j • w = v i • w := by
    conv_rhs => rw [hv' i]
    simp only [mul_sum, sum_smul, smul_sum, ← Complex.coe_smul, smul_smul]
    exact sum_congr rfl fun j _ ↦ congrArg (· • w) (by ring)
  conv_lhs => rw [isStage_iff.1 hk i, ← hsum]
  simp only [smul_add, sum_add_distrib, add_assoc]

/-- **One step on the test equation.** If `k` is a stage vector of `y' = λ y` and
`det (1 - h λ A) ≠ 0`, one step of the method multiplies the initial value by the stability
function: `y + h • ∑ i, b i • k i = R (h λ) • y`. -/
theorem add_smul_sum_eq_stabilityFunction_smul
    (hdet : (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0)
    (hk : T.IsStage (fun _ u ↦ lam • u) t y h k) :
    y + h • ∑ i, T.b i • k i = T.stabilityFunction (h * lam) • y := by
  rw [stabilityFunction_def, add_smul, one_smul, smul_sum]
  congr 1
  simp only [smul_comm h (T.b _), smul_eq_of_isStage_smul hdet hk, mul_sum, sum_smul]
  exact sum_congr rfl fun i _ ↦ by
    rw [← Complex.coe_smul, smul_smul]
    exact congrArg (· • y) (by ring)

/-- **One step on the test equation**, in terms of the increment function:
`y + h • T.increment (fun _ u ↦ λ • u) t y h = R (h λ) • y`. Where `det (1 - h λ A) = 0` the
increment is `0` and `R (h λ) = 1`, both by convention, so the formula holds there as well. -/
theorem add_smul_increment_eq_stabilityFunction_smul :
    y + h • T.increment (fun _ u ↦ lam • u) t y h = T.stabilityFunction (h * lam) • y := by
  nontriviality E
  by_cases hdet : (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det = 0
  · rw [stabilityFunction_of_det_eq_zero _ hdet, increment_def,
      stages_of_not_existsUnique fun hk ↦ existsUnique_isStage_smul_iff.1 hk hdet]
    simp
  · rw [increment_def]
    exact add_smul_sum_eq_stabilityFunction_smul hdet
      (isStage_stages (existsUnique_isStage_smul hdet))

/-- **One step on the test equation on `ℂ`**: if `k` is a stage vector of `y' = λ y` on `ℂ` and
`det (1 - h λ A) ≠ 0`, then `y + h • ∑ i, b i • k i = R (h λ) * y`. -/
theorem add_smul_sum_eq_stabilityFunction_mul {lam y : ℂ} {k : Fin s → ℂ}
    (hdet : (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0)
    (hk : T.IsStage (fun _ u ↦ lam * u) t y h k) :
    y + h • ∑ i, T.b i • k i = T.stabilityFunction (h * lam) * y :=
  add_smul_sum_eq_stabilityFunction_smul (E := ℂ) hdet hk

end TestEquation

/-! ### Numerical solutions of the test equation -/

section NumericalSolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {lam : ℂ} {t₀ : ℝ} {y₀ : E}

/-- **The numerical solution of the test equation.** On `y' = λ y` the numerical solution of a
Runge–Kutta method on a mesh with steps `h m` is `Y n = (∏ m < n, R (h m λ)) • Y 0`. -/
theorem oneStepSeq_increment_smul_eq_prod_smul (h : ℕ → ℝ) (n : ℕ) :
    oneStepSeq (T.increment fun _ u ↦ lam • u) t₀ h y₀ n =
      (∏ m ∈ range n, T.stabilityFunction (h m * lam)) • y₀ := by
  induction n with
  | zero => simp [oneStepSeq_zero]
  | succ n ih =>
    rw [oneStepSeq_succ, add_smul_increment_eq_stabilityFunction_smul, ih, prod_range_succ,
      smul_smul, mul_comm]

/-- With a constant step `h` the numerical solution of `y' = λ y` is `Y n = R (h λ) ^ n • Y 0`. -/
theorem oneStepSeq_increment_smul_const_eq_pow_smul (h : ℝ) (n : ℕ) :
    oneStepSeq (T.increment fun _ u ↦ lam • u) t₀ (fun _ ↦ h) y₀ n =
      T.stabilityFunction (h * lam) ^ n • y₀ := by
  rw [oneStepSeq_increment_smul_eq_prod_smul, prod_const, card_range]

end NumericalSolution

/-! ### The determinant quotient -/

/-- **The stability function as a quotient of determinants.** Where `det (1 - z A) ≠ 0`,
`R z = det (1 - z A + z 𝟙 bᵀ) / det (1 - z A)`. -/
theorem stabilityFunction_eq_det_div {z : ℂ} (hz : (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) :
    T.stabilityFunction z =
      (1 - z • T.A.map ((↑) : ℝ → ℂ) +
          vecMulVec (fun _ ↦ z) (fun j ↦ (T.b j : ℂ))).det /
        (1 - z • T.A.map ((↑) : ℝ → ℂ)).det := by
  rw [eq_div_iff hz, vecMulVec_eq (Fin 1),
    det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hz), mul_comm]
  congr 1
  simp only [Matrix.det_unique, stabilityFunction_def, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, mulVec, dotProduct,
    mul_one, mul_sum, sum_mul]
  rw [sum_comm]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

/-! ### One-stage tableaux -/

/-- **The stability function of a one-stage tableau** `A = (a)`, `b = (β)`:
`R z = 1 + z β / (1 - z a)`. Where `1 - z a = 0` both sides are the junk value `1`. -/
theorem stabilityFunction_of_stages_one (T : ButcherTableau 1) (z : ℂ) :
    T.stabilityFunction z = 1 + z * T.b 0 / (1 - z * T.A 0 0) := by
  simp [stabilityFunction_def, Matrix.inv_subsingleton, Matrix.mulVec_diagonal, Ring.inverse_eq_inv,
    div_eq_mul_inv, mul_assoc]

/-! ### Explicit tableaux -/

/-- For an explicit tableau `det (1 - z A) = 1` for every `z`: the matrix `1 - z A` is lower
triangular with ones on its diagonal. -/
theorem det_one_sub_smul_eq_one_of_isExplicit (hT : T.IsExplicit) (z : ℂ) :
    (1 - z • T.A.map ((↑) : ℝ → ℂ)).det = 1 :=
  det_eq_one_of_apply_eq_ite_of_le id fun i j hij ↦ by
    simp [Matrix.one_apply, isExplicit_iff.mp hT i j hij]

/-- **The stability function of an explicit tableau** is the polynomial
`R z = 1 + ∑ m < s, (bᵀ A ^ m 𝟙) z ^ (m + 1)`. -/
theorem stabilityFunction_eq_of_isExplicit (hT : T.IsExplicit) (z : ℂ) :
    T.stabilityFunction z =
      1 + ∑ m ∈ range s, ((T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) : ℝ) : ℂ) * z ^ (m + 1) := by
  have hpow (m : ℕ) : T.A.map ((↑) : ℝ → ℂ) ^ m = (T.A ^ m).map ((↑) : ℝ → ℂ) :=
    (map_pow Complex.ofRealHom.mapMatrix T.A m).symm
  have hN : (z • T.A.map ((↑) : ℝ → ℂ)) ^ s = 0 := by
    rw [smul_pow, hpow, hT.pow_eq_zero, Matrix.map_zero _ Complex.ofReal_zero, smul_zero]
  -- `(1 - z A)⁻¹ = ∑ m < s, (z A) ^ m`, the finite geometric series.
  have hinv : (1 - z • T.A.map ((↑) : ℝ → ℂ))⁻¹ =
      ∑ m ∈ range s, (z • T.A.map ((↑) : ℝ → ℂ)) ^ m := by
    refine inv_eq_right_inv ?_
    rw [mul_neg_geom_sum, hN, sub_zero]
  have hi (m : ℕ) (i : Fin s) : ((z • T.A.map ((↑) : ℝ → ℂ)) ^ m *ᵥ fun _ ↦ (1 : ℂ)) i =
      z ^ m * (((T.A ^ m) *ᵥ fun _ ↦ (1 : ℝ)) i : ℂ) := by
    rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul, hpow]
    congr 1
    have h := (RingHom.map_mulVec Complex.ofRealHom (T.A ^ m) (fun _ ↦ 1) i).symm
    simp only [Function.comp_def, map_one] at h
    exact h
  rw [stabilityFunction_def, hinv, sum_mulVec]
  simp only [Finset.sum_apply, hi, mul_sum, sum_mul, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

/-- The stability function of an explicit tableau with `bᵀ A ^ m 𝟙 = 1 / (m + 1)!` for `m < s` is
the Taylor polynomial of degree `s` of the exponential, `R z = ∑ k ≤ s, z ^ k / k!`. -/
theorem stabilityFunction_eq_sum_of_forall_dotProduct_pow_mulVec_one (hT : T.IsExplicit)
    (hb : ∀ m < s, T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) = 1 / (m + 1).factorial) (z : ℂ) :
    T.stabilityFunction z = ∑ k ∈ range (s + 1), z ^ k / (k.factorial : ℂ) := by
  rw [stabilityFunction_eq_of_isExplicit hT, sum_range_succ', pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, add_comm]
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  rw [hb m (mem_range.mp hm)]
  push_cast
  ring

/-- **The stability function and the tree conditions.** An explicit tableau with `s` stages that
satisfies the tree conditions through `s` has `R z = ∑ k ≤ s, z ^ k / k!`: the tall trees give
`bᵀ A ^ m 𝟙 = 1 / (m + 1)!` for `m < s`. -/
theorem stabilityFunction_eq_sum_of_treeConditions (hT : T.IsExplicit) (hTC : T.TreeConditions s)
    (z : ℂ) : T.stabilityFunction z = ∑ k ∈ range (s + 1), z ^ k / (k.factorial : ℂ) :=
  stabilityFunction_eq_sum_of_forall_dotProduct_pow_mulVec_one hT
    (fun _ hm ↦ hTC.dotProduct_pow_mulVec_one hm) z

/-- **The stability function and the order conditions.** An explicit tableau with `s ≤ 4` stages
and `c = A 𝟙` that satisfies the order conditions through `s` has `R z = ∑ k ≤ s, z ^ k / k!`: the
order conditions through `s` give `bᵀ A ^ m 𝟙 = 1 / (m + 1)!` for `m < s`. -/
theorem stabilityFunction_eq_sum_of_orderConditions (hT : T.IsExplicit)
    (hc : ∀ i, T.c i = ∑ j, T.A i j) (hs : s ≤ 4) (hord : T.OrderConditions s) (z : ℂ) :
    T.stabilityFunction z = ∑ k ∈ range (s + 1), z ^ k / (k.factorial : ℂ) :=
  stabilityFunction_eq_sum_of_forall_dotProduct_pow_mulVec_one hT
    (fun _ hm ↦ hord.dotProduct_pow_mulVec_one hc hm (by omega)) z

/-- The stability function of the explicit Euler method is `R z = 1 + z`. -/
@[simp]
theorem stabilityFunction_explicitEuler (z : ℂ) : explicitEuler.stabilityFunction z = 1 + z := by
  simp [stabilityFunction_eq_of_isExplicit explicitEuler_isExplicit, dotProduct]

/-- The stability function of Heun's method is `R z = 1 + z + z ^ 2 / 2`. -/
@[simp]
theorem stabilityFunction_heun (z : ℂ) : heun.stabilityFunction z = 1 + z + z ^ 2 / 2 := by
  have hTC : heun.TreeConditions 2 := treeConditions_two_iff.mpr
    ⟨by norm_num [heun_b, Fin.sum_univ_two], by simp [Fin.sum_univ_two, heun_A, heun_b]⟩
  rw [stabilityFunction_eq_sum_of_treeConditions heun_isExplicit hTC]
  simp [sum_range_succ]

end TauCeti.ButcherTableau
