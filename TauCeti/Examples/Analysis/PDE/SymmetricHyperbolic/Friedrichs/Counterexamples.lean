/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Energy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Checks: symmetry is needed for the one-step energy inequality; Lax–Friedrichs beyond CFL

* **Symmetry.** For `n = 1`, `N = 2`, `A¹ = [[0, 1], [−1, 0]]` (so `⟪A¹ξ, ξ⟫ = 0` and the CFL
  condition holds with `μ = 1`, `L = M = 0`), `B = F = 0`, `h = k = 1` and the state
  `v(j) = (cos(jπ/4), −sin(jπ/4))` for `0 ≤ j ≤ 7` (`counterexampleState`), one has
  `‖v‖²_h = 8` (`gridNormSq_counterexampleState`) and `‖Q v‖²_h = 14`
  (`gridNormSq_friedrichsStep_counterexampleState`): the one-step inequality
  `‖Q v‖_h ≤ ‖v‖_h` of `gridNorm_friedrichsStep_le` fails without symmetry of `A¹`.
* **Lax–Friedrichs beyond the CFL condition.** The weights `½(1 − μa)` and `½(1 + μa)` of the
  Lax–Friedrichs scheme (`friedrichsStep_laxFriedrichs`) satisfy
  `½(1 − μa) e^{iθ} + ½(1 + μa) e^{−iθ} = cos θ − iμa sin θ`
  (`laxFriedrichs_amplification`); this amplification factor has modulus `μ|a|` at `θ = π/2`
  (`norm_laxFriedrichs_amplification_pi_div_two`), so it exceeds `1` in modulus when
  `μ|a| > 1`, and then one of the weights is negative (`laxFriedrichs_weight_neg`). These are
  scalar statements about the weights; no finitely supported state violating
  `gridNorm_friedrichsStep_le` is constructed here.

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
  refine ((Set.finite_Icc (0 : ℤ) 7).preimage
    (Equiv.funUnique (Fin 1) ℤ).injective.injOn).subset fun j hj ↦ ?_
  by_contra h
  exact hj (counterexampleValue_eq_zero (by
    simp only [Set.mem_preimage, Equiv.funUnique_apply, Fin.default_eq_zero, Set.mem_Icc] at h
    omega))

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

/-- For a state on the one-dimensional lattice supported in `-1 ≤ j ≤ 8`, the squared norm
with mesh `1` is the finite sum `∑_{z = -1}^{8} ⟪v(z), v(z)⟫`. -/
private theorem gridNormSq_one_eq_sum_Icc {N : ℕ} (v : State 1 N)
    (hv : ∀ j, v j ≠ 0 → -1 ≤ j 0 ∧ j 0 ≤ 8) :
    gridNormSq 1 v = ∑ z ∈ Finset.Icc (-1 : ℤ) 8, v (fun _ ↦ z) ⬝ᵥ v (fun _ ↦ z) := by
  rw [gridNormSq_eq_sum_of_subset 1 v
      (s := (Finset.Icc (-1 : ℤ) 8).map (Equiv.funUnique (Fin 1) ℤ).symm.toEmbedding)
      fun j hj ↦ Finset.mem_map_equiv.2 (by simpa using hv j (Finsupp.mem_support_iff.1 hj)),
    Finset.sum_map, one_pow, one_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Equiv.coe_toEmbedding, Equiv.funUnique_symm_apply, funext (uniqueElim_const z)]

/-- **Check.** `‖v‖²_h = 8` for `h = 1`. -/
theorem gridNormSq_counterexampleState : gridNormSq 1 counterexampleState = 8 := by
  rw [gridNormSq_one_eq_sum_Icc _ fun j hj ↦ ?_]
  · simp only [counterexampleState_apply]
    rw [show Finset.Icc (-1 : ℤ) 8 = {-1, 0, 1, 2, 3, 4, 5, 6, 7, 8} by decide]
    simp [counterexampleValue, dotProduct, Fin.sum_univ_two]
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · rw [counterexampleState_apply] at hj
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
  rw [gridNormSq_one_eq_sum_Icc _ fun j hj ↦ ?_]
  · simp only [friedrichsStep_counterexampleState_apply]
    rw [show Finset.Icc (-1 : ℤ) 8 = {-1, 0, 1, 2, 3, 4, 5, 6, 7, 8} by decide]
    simp [counterexampleValue, rotationMatrix, dotProduct, Fin.sum_univ_two]
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · rw [friedrichsStep_counterexampleState_apply] at hj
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

/-! ### Lax–Friedrichs beyond the CFL condition -/

/-- **Amplification factor of Lax–Friedrichs.**
`½(1 − μa) e^{iθ} + ½(1 + μa) e^{−iθ} = cos θ − iμa sin θ`, the symbol of the Lax–Friedrichs
weights `½(1 − μa)` and `½(1 + μa)` of `friedrichsStep_laxFriedrichs`. -/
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
