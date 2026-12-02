/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Energy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.IntervalCases
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Checks: the hypotheses of the one-step energy inequality are needed

* **Symmetry.** For `n = 1`, `N = 2`, `A¹ = [[0, 1], [−1, 0]]` (so `⟪A¹ξ, ξ⟫ = 0` and the CFL
  condition holds with `μ = 1`, `L = M = 0`), `B = F = 0`, `h = k = 1` and the state
  `v(j) = (cos(jπ/4), −sin(jπ/4))` for `0 ≤ j ≤ 7` (`counterexampleState`), one has
  `‖v‖²_h = 8` (`gridNormSq_counterexampleState`) and `‖Q v‖²_h = 14`
  (`gridNormSq_friedrichsStep_counterexampleState`): the one-step inequality
  `‖Q v‖_h ≤ ‖v‖_h` of `gridNorm_friedrichsStep_le` fails without symmetry of `A¹`.
* **The CFL condition.** For the Lax–Friedrichs scheme
  `u_j ↦ ½(1 − μa) u_{j+1} + ½(1 + μa) u_{j−1}` (`friedrichsStep_laxFriedrichs`), the mode
  `u_j = e^{ijθ}` is multiplied by `cos θ − iμa sin θ` (`laxFriedrichs_amplification`), of
  modulus `μ|a|` at `θ = π/2` (`norm_laxFriedrichs_amplification_pi_div_two`); for `μ|a| > 1`
  one of the weights `½(1 ∓ μa)` is negative (`laxFriedrichs_weight_neg`).

See Lax, *Hyperbolic Partial Differential Equations* (2006), Theorem 8.1 and (8.11), p. 85.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

/-! ### Symmetry is needed -/

/-- The values `(cos(jπ/4), −sin(jπ/4))` for `0 ≤ j ≤ 7`, and `0` elsewhere. -/
noncomputable def counterexampleValue : ℤ → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![√2 / 2, -(√2 / 2)]
  | 2 => ![0, -1]
  | 3 => ![-(√2 / 2), -(√2 / 2)]
  | 4 => ![-1, 0]
  | 5 => ![-(√2 / 2), √2 / 2]
  | 6 => ![0, 1]
  | 7 => ![√2 / 2, √2 / 2]
  | _ => 0

/-- `counterexampleValue` vanishes outside `0 ≤ z ≤ 7`. -/
theorem counterexampleValue_eq_zero {z : ℤ} (hz : z < 0 ∨ 7 < z) : counterexampleValue z = 0 := by
  unfold counterexampleValue
  split <;> first | rfl | omega

/-- `counterexampleValue` is `(cos(zπ/4), −sin(zπ/4))` for `0 ≤ z ≤ 7`. -/
theorem counterexampleValue_eq_cos_sin {z : ℤ} (h0 : 0 ≤ z) (h7 : z ≤ 7) :
    counterexampleValue z =
      ![Real.cos (z * (Real.pi / 4)), -Real.sin (z * (Real.pi / 4))] := by
  interval_cases z
  · simp [counterexampleValue]
  · simp [counterexampleValue]
  · simp [counterexampleValue, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring]
  · simp [counterexampleValue, show (3 : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub]
  · simp [counterexampleValue, show (4 : ℝ) * (Real.pi / 4) = Real.pi by ring]
  · simp [counterexampleValue, show (5 : ℝ) * (Real.pi / 4) = Real.pi / 4 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi]
  · simp [counterexampleValue, show (6 : ℝ) * (Real.pi / 4) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi]
  · simp [counterexampleValue,
      show (7 : ℝ) * (Real.pi / 4) = -(Real.pi / 4) + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.sin_add_two_pi]

/-- The lattice function `j ↦ counterexampleValue (j 0)` has finite support. -/
theorem finite_support_counterexampleValue :
    (Function.support fun j : Fin 1 → ℤ ↦ counterexampleValue (j 0)).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) 7).image fun z _ ↦ z).subset fun j hj ↦ ?_
  have h0 : 0 ≤ j 0 ∧ j 0 ≤ 7 := by
    by_contra h
    exact hj (counterexampleValue_eq_zero (by omega))
  exact ⟨j 0, h0, funext fun i ↦ by rw [Subsingleton.elim i 0]⟩

/-- The state `v(j) = (cos(jπ/4), −sin(jπ/4))` for `0 ≤ j ≤ 7`, and `0` elsewhere, on the
one-dimensional lattice. -/
noncomputable def counterexampleState : State 1 2 :=
  Finsupp.ofSupportFinite _ finite_support_counterexampleValue

/-- Evaluation of `counterexampleState`. -/
theorem counterexampleState_apply (j : Fin 1 → ℤ) :
    counterexampleState j = counterexampleValue (j 0) := by
  rw [counterexampleState, Finsupp.ofSupportFinite_coe]

/-- The rotation generator `[[0, 1], [−1, 0]]`, which is not symmetric. -/
def rotationMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The rotation generator is not symmetric. -/
theorem not_isSymm_rotationMatrix : ¬ rotationMatrix.IsSymm := fun h ↦ by
  have := congrFun (congrFun h 0) 1
  norm_num [rotationMatrix, transpose_apply] at this

/-- The quadratic form of the rotation generator vanishes: `⟪A¹ξ, ξ⟫ = 0`. -/
theorem dotProduct_rotationMatrix_mulVec (ξ : Fin 2 → ℝ) : ξ ⬝ᵥ (rotationMatrix *ᵥ ξ) = 0 := by
  simp [rotationMatrix, dotProduct, Fin.sum_univ_two, mulVec]
  ring

/-- The CFL condition holds for the rotation generator with `n = 1`, `μ = k/h = 1`. -/
theorem cfl_rotationMatrix (ξ : Fin 2 → ℝ) :
    ((1 : ℕ) : ℝ) * (1 / 1) * |ξ ⬝ᵥ (rotationMatrix *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ := by
  rw [dotProduct_rotationMatrix_mulVec, abs_zero, mul_zero]
  exact dotProduct_self_nonneg ξ

/-- The lattice indices `-1 ≤ j ≤ 8`. -/
def counterexampleBox : Finset (Fin 1 → ℤ) :=
  (Finset.Icc (-1 : ℤ) 8).map ⟨fun z _ ↦ z, fun _ _ h ↦ congrFun h 0⟩

private theorem sum_counterexampleBox {M : Type*} [AddCommMonoid M] (f : (Fin 1 → ℤ) → M) :
    ∑ j ∈ counterexampleBox, f j = ∑ z ∈ Finset.Icc (-1 : ℤ) 8, f fun _ ↦ z := by
  rw [counterexampleBox, Finset.sum_map]
  rfl

private theorem mem_counterexampleBox {j : Fin 1 → ℤ} (h : -1 ≤ j 0 ∧ j 0 ≤ 8) :
    j ∈ counterexampleBox := by
  simp only [counterexampleBox, Finset.mem_map, Finset.mem_Icc]
  exact ⟨j 0, h, funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl⟩

/-- **Check.** `‖v‖²_h = 8` for `h = 1`. -/
theorem gridNormSq_counterexampleState : gridNormSq 1 counterexampleState = 8 := by
  rw [gridNormSq_eq_sum_of_subset 1 _ (s := counterexampleBox) ?_, sum_counterexampleBox]
  · have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [counterexampleState_apply]
    rw [show Finset.Icc (-1 : ℤ) 8 = {-1, 0, 1, 2, 3, 4, 5, 6, 7, 8} by decide]
    simp [counterexampleValue, dotProduct, Fin.sum_univ_two]
    ring_nf
    rw [h2]
    norm_num
  · intro j hj
    rw [Finsupp.mem_support_iff, counterexampleState_apply] at hj
    refine mem_counterexampleBox ?_
    by_contra h
    exact hj (counterexampleValue_eq_zero (by omega))

/-- One step of the scheme with `A¹ = [[0, 1], [−1, 0]]`, `B = F = 0`, `h = k = 1` applied to
`counterexampleState`. -/
theorem friedrichsStep_counterexampleState_apply (j : Fin 1 → ℤ) :
    friedrichsStep 1 1 (fun _ _ ↦ rotationMatrix) 0 0 counterexampleState j =
      (1 / 2 : ℝ) • (counterexampleValue (j 0 + 1) + counterexampleValue (j 0 - 1)) -
        (1 / 2 : ℝ) •
          (rotationMatrix *ᵥ (counterexampleValue (j 0 + 1) - counterexampleValue (j 0 - 1))) := by
  rw [friedrichsStep_apply, Fin.sum_univ_one]
  simp only [counterexampleState_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
    Finsupp.coe_zero, Pi.zero_apply, zero_mulVec, sub_zero, smul_zero, add_zero, Nat.cast_one]
  norm_num

/-- **Check.** Without symmetry of `A¹` the one-step inequality fails: with
`A¹ = [[0, 1], [−1, 0]]` (CFL condition with `μ = 1`, `L = M = 0`), `B = F = 0` and
`h = k = 1`, `‖Q v‖²_h = 14 > 8 = ‖v‖²_h`. -/
theorem gridNormSq_friedrichsStep_counterexampleState :
    gridNormSq 1 (friedrichsStep 1 1 (fun _ _ ↦ rotationMatrix) 0 0 counterexampleState) = 14 := by
  rw [gridNormSq_eq_sum_of_subset 1 _ (s := counterexampleBox) ?_, sum_counterexampleBox]
  · have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [friedrichsStep_counterexampleState_apply]
    rw [show Finset.Icc (-1 : ℤ) 8 = {-1, 0, 1, 2, 3, 4, 5, 6, 7, 8} by decide]
    simp [counterexampleValue, rotationMatrix, dotProduct, Fin.sum_univ_two]
    ring_nf
    rw [h2]
    norm_num
  · intro j hj
    rw [Finsupp.mem_support_iff, friedrichsStep_counterexampleState_apply] at hj
    refine mem_counterexampleBox ?_
    by_contra h
    refine hj ?_
    rw [counterexampleValue_eq_zero (by omega), counterexampleValue_eq_zero (by omega)]
    simp

/-- **Check.** The one-step inequality `‖Q v‖_h ≤ ‖v‖_h` fails for the non-symmetric rotation
generator. -/
theorem not_gridNorm_friedrichsStep_counterexampleState_le :
    ¬ gridNorm 1 (friedrichsStep 1 1 (fun _ _ ↦ rotationMatrix) 0 0 counterexampleState) ≤
      gridNorm 1 counterexampleState := by
  rw [gridNorm_def, gridNorm_def, gridNormSq_counterexampleState,
    gridNormSq_friedrichsStep_counterexampleState, not_le]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### The CFL condition is needed -/

/-- **Amplification factor of Lax–Friedrichs.** The weights `½(1 − μa)` and `½(1 + μa)` of
`friedrichsStep_laxFriedrichs` multiply the mode `e^{ijθ}` by `cos θ − iμa sin θ`. -/
theorem laxFriedrichs_amplification (μa θ : ℝ) :
    ((1 - μa) / 2 : ℂ) * Complex.exp (θ * Complex.I) +
        ((1 + μa) / 2 : ℂ) * Complex.exp (-(θ * Complex.I)) =
      Real.cos θ - μa * Real.sin θ * Complex.I := by
  rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- At `θ = π/2` the amplification factor of Lax–Friedrichs has modulus `μ|a|`. -/
theorem norm_laxFriedrichs_amplification_pi_div_two (μa : ℝ) :
    ‖((Real.cos (Real.pi / 2) - μa * Real.sin (Real.pi / 2) * Complex.I : ℂ))‖ = |μa| := by
  simp

/-- If `μ|a| > 1`, one of the Lax–Friedrichs weights `½(1 ∓ μa)` is negative. -/
theorem laxFriedrichs_weight_neg {μa : ℝ} (h : 1 < |μa|) : (1 - μa) / 2 < 0 ∨ (1 + μa) / 2 < 0 := by
  rcases lt_abs.1 h with h | h
  · left; linarith
  · right; linarith

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
