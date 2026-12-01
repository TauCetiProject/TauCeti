/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.EvolutionFamily.OneSidedGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Examples of evolution families and the one-sided growth bound

These examples illustrate the definitions, growth bounds, and counterexamples for evolution
families, mild solutions, and the one-sided inner-product growth bound:

* For `U t s = 1` and `b = 1`, `TauCeti.IsMildSolutionOn` reduces to the integral equation
  `x t = x s + ∫ r in s..t, F r (x r)`.
* For `A = -K • 1` (`K ≥ 0`), `U t s = exp ((t - s) • A)` satisfies the growth bound `(0, 1)` for
  every `K ≥ 0`, whereas `TauCeti.hasGrowthBound_exp_smul` gives `(K, 1)` which grows with `K`.
* `U t s = (t - s + 1) • 1` on `ℝ` satisfies `U t t = 1` and strong continuity, yet fails the
  cocycle property at `s = 0`, `r = 1`, `t = 2`, so it is not an evolution family.
* The scalar linear part `a t = -20 * (1 + Real.sin (5 * t)) + 1 / 2` induces an evolution family
  with growth bound `(1 / 2, 1)`, even though `|a (Real.pi / 10)| = 39.5`.
* The Jordan block `J = !![0, 1; 0, 0]` on `EuclideanSpace ℝ (Fin 2)` satisfies
  `⟪J v, v⟫ ≤ (1 / 2) * ‖v‖ ^ 2`, giving growth bound `(1 / 2, 1)`, whereas `‖exp (2 • J)‖ > 1`
  rules out the spectral-abscissa bound `(0, 1)`.
* The time-dependent matrix `A t = !![-3, 5 * cos t; -5 * cos t, -1 + sin t]` satisfies
  `⟪A t v, v⟫ ≤ 0`, so `TauCeti.propagator A` has growth bound `(0, 1)` despite `‖A 0‖ ≥ 5`.
-/

public section

open MeasureTheory NormedSpace Set
open scoped InnerProductSpace

noncomputable section

namespace TauCeti.Examples.ExponentialIntegrator

section MildIntegralEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- With `U t s = 1` and `b = 1`, a mild solution is simply a solution of the integral equation
`x t = x s + ∫ r in s..t, F r (x r)` with `r ↦ F r (x r)` interval integrable on `s..t`. -/
theorem isMildSolutionOn_one_iff (F : ℝ → E → E) (x : ℝ → E) (a c : ℝ) :
    IsMildSolutionOn (fun _ _ : ℝ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F x a c ↔
      ∀ s t, a ≤ s → s ≤ t → t ≤ c →
        IntervalIntegrable (fun r ↦ F r (x r)) volume s t ∧
          x t = x s + ∫ r in s..t, F r (x r) := by
  simp [isMildSolutionOn_iff]

end MildIntegralEquation

section NegMultipleId

/-- For `A = -K • 1` with `K ≥ 0`, `t ↦ exp ((t - s) • A)` has growth bound `(0, 1)` independently
of `K`, whereas `‖A‖ = K`. -/
theorem hasGrowthBound_exp_smul_neg_smul_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : ℝ} (hK : 0 ≤ K) :
    HasGrowthBound (fun t s ↦ exp ((t - s) • (-K • (1 : H →L[ℝ] H)))) 0 1 :=
  hasGrowthBound_exp_smul_of_inner_le fun v ↦ by
    simp only [smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, zero_mul, neg_mul, neg_nonpos]
    exact mul_nonneg hK (sq_nonneg _)

end NegMultipleId

section CocycleCounterexample

/-- The family `U t s = (t - s + 1) • 1` on `ℝ`, which satisfies `U t t = 1` and continuity but
fails the cocycle law. -/
def nonCocycleFamily (t s : ℝ) : ℝ →L[ℝ] ℝ :=
  (t - s + 1) • (1 : ℝ →L[ℝ] ℝ)

/-- `nonCocycleFamily` is the identity on the diagonal `s = t`. -/
theorem nonCocycleFamily_self (t : ℝ) : nonCocycleFamily t t = 1 := by
  simp [nonCocycleFamily]

/-- `nonCocycleFamily` is strongly continuous on `{(t, s) | s ≤ t}`. -/
theorem continuousOn_nonCocycleFamily (v : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ nonCocycleFamily p.1 p.2 v) {p | p.2 ≤ p.1} :=
  ((continuous_fst.sub continuous_snd).add continuous_const |>.smul continuous_const).continuousOn

/-- `nonCocycleFamily` fails the cocycle law `U 2 1 ∘ U 1 0 = U 2 0` (`4 ≠ 3`), so it is not an
evolution family. -/
theorem not_isEvolutionFamily_nonCocycleFamily : ¬ IsEvolutionFamily nonCocycleFamily := by
  intro hU
  have hcomp := hU.comp 0 1 2 (by norm_num) (by norm_num)
  have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) hcomp
  norm_num [nonCocycleFamily, ContinuousLinearMap.comp_apply] at h1

end CocycleCounterexample

section ScalarOscillating

/-- The scalar linear part `a t = -20 * (1 + Real.sin (5 * t)) + 1 / 2`. -/
def oscScalar (t : ℝ) : ℝ :=
  -20 * (1 + Real.sin (5 * t)) + 1 / 2

/-- Pointwise upper bound `oscScalar t ≤ 1 / 2`. -/
theorem oscScalar_le (t : ℝ) : oscScalar t ≤ 1 / 2 := by
  have hsin : -1 ≤ Real.sin (5 * t) := Real.neg_one_le_sin (5 * t)
  dsimp [oscScalar]
  linarith

/-- At `t = π / 10`, `|oscScalar t| = 39.5`, much larger than the one-sided upper bound `1 / 2`. -/
theorem abs_oscScalar_pi_div_ten : |oscScalar (Real.pi / 10)| = 79 / 2 := by
  have harg : (5 : ℝ) * (Real.pi / 10) = Real.pi / 2 := by ring
  have hsin : Real.sin (5 * (Real.pi / 10)) = 1 := by
    rw [harg, Real.sin_pi_div_two]
  simp only [oscScalar, hsin]
  norm_num

/-- `oscScalar` is continuous on `ℝ`. -/
theorem continuous_oscScalar : Continuous oscScalar := by
  unfold oscScalar
  fun_prop

/-- `oscScalar` induces an evolution family on every real normed space. -/
theorem isEvolutionFamily_oscScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsEvolutionFamily (fun t s ↦ Real.exp (∫ r in s..t, oscScalar r) • (1 : E →L[ℝ] E)) :=
  isEvolutionFamily_exp_integral_smul_one continuous_oscScalar.locallyIntegrable

/-- The evolution family of `oscScalar` has growth bound `(1 / 2, 1)`. -/
theorem hasGrowthBound_oscScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasGrowthBound (fun t s ↦ Real.exp (∫ r in s..t, oscScalar r) • (1 : E →L[ℝ] E)) (1 / 2) 1 :=
  hasGrowthBound_exp_integral_smul_one continuous_oscScalar.locallyIntegrable oscScalar_le

end ScalarOscillating

section JordanBlock

/-- The `2 × 2` nilpotent Jordan block `!![0, 1; 0, 0]` as an operator on `ℝ²`. -/
def jordanOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![0, 1; 0, 0]

/-- One-sided inner-product bound `⟪jordanOp v, v⟫ ≤ (1 / 2) * ‖v‖ ^ 2`. -/
theorem inner_jordanOp_le (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪jordanOp v, v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hinner : ⟪jordanOp v, v⟫_ℝ = v 0 * v 1 := by
    rw [real_inner_comm, jordanOp, Matrix.inner_toEuclideanCLM]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_comm]
  have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [hinner, hnorm]
  nlinarith [sq_nonneg (v 0 - v 1)]

/-- `jordanOp` generates an evolution family with growth bound `(1 / 2, 1)`. -/
theorem hasGrowthBound_jordanOp :
    HasGrowthBound (fun t s ↦ exp ((t - s) • jordanOp)) (1 / 2) 1 :=
  hasGrowthBound_exp_smul_of_inner_le inner_jordanOp_le

/-- At time `t = 2`, the one-sided bound gives `‖exp (2 • jordanOp)‖ ≤ exp 1`. -/
theorem norm_exp_two_jordanOp_le : ‖exp ((2 : ℝ) • jordanOp)‖ ≤ Real.exp 1 := by
  simpa using norm_exp_smul_le_of_inner_le inner_jordanOp_le (by norm_num : (0 : ℝ) ≤ 2)

/-- `jordanOp` is nilpotent of index `2`. -/
theorem jordanOp_sq : jordanOp ^ 2 = 0 := by
  rw [jordanOp, sq, ← map_mul]
  have hm : !![(0 : ℝ), 1; 0, 0] * !![0, 1; 0, 0] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hm, map_zero]

/-- Although `jordanOp` has eigenvalues `0`, `‖exp (2 • jordanOp) e₁‖ = √5 > 1`, so the growth
bound `(0, 1)` fails. -/
theorem not_hasGrowthBound_jordanOp_zero :
    ¬ HasGrowthBound (fun t s ↦ exp ((t - s) • jordanOp)) 0 1 := by
  intro hg
  have hexp : exp ((2 : ℝ) • jordanOp) = 1 + (2 : ℝ) • jordanOp := by
    have h2sq : ((2 : ℝ) • jordanOp) ^ 2 = 0 := by
      rw [Algebra.smul_def (2 : ℝ) jordanOp, Commute.mul_pow (Algebra.commutes (2 : ℝ) jordanOp),
        jordanOp_sq, mul_zero]
    rw [exp_eq_one_add_of_sq_eq_zero ℝ h2sq]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_norm : ‖e₁‖ = 1 := by
    simp [e₁, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hbound : ‖exp ((2 : ℝ) • jordanOp) e₁‖ ≤ 1 := by
    simpa [he₁_norm] using hg.norm_apply_le (by norm_num : (0 : ℝ) ≤ 2) e₁
  have himg_sq : ‖exp ((2 : ℝ) • jordanOp) e₁‖ ^ 2 = 5 := by
    rw [hexp, add_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, smul_apply, jordanOp]
    dsimp only [e₁]
    rw [Matrix.toEuclideanCLM_toLp]
    simp only [Matrix.mulVec_cons, Nat.succ_eq_add_one, Nat.reduceAdd, zero_smul, one_smul,
      Matrix.mulVec_empty, add_zero, zero_add, EuclideanSpace.norm_sq_eq, PiLp.add_apply,
      PiLp.smul_apply, Function.comp_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons,
      mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, one_pow]
    norm_num
  have : (5 : ℝ) ≤ 1 := by
    calc (5 : ℝ) = ‖exp ((2 : ℝ) • jordanOp) e₁‖ ^ 2 := himg_sq.symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = 1 := by norm_num
  linarith

end JordanBlock

section OscillatingMatrix

/-- A time-dependent matrix family whose symmetric part is negative semidefinite everywhere
despite large antisymmetric off-diagonal entries `± 5 cos t`. -/
def oscMatrix (t : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![-3, 5 * Real.cos t; -5 * Real.cos t, -1 + Real.sin t]

/-- `oscMatrix` depends continuously on time `t`. -/
theorem continuous_oscMatrix : Continuous oscMatrix := by
  refine Matrix.continuous_toEuclideanCLM.comp (continuous_matrix fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

/-- `oscMatrix r` is dissipative at every time `r` (`⟪oscMatrix r v, v⟫ ≤ 0`). -/
theorem inner_oscMatrix_nonpos (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪oscMatrix r v, v⟫_ℝ ≤ 0 * ‖v‖ ^ 2 := by
  have hinner : ⟪oscMatrix r v, v⟫_ℝ =
      -3 * v 0 ^ 2 + (-1 + Real.sin r) * v 1 ^ 2 := by
    rw [real_inner_comm, oscMatrix, Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hsin : -1 + Real.sin r ≤ 0 := by linarith [Real.sin_le_one r]
  rw [hinner, zero_mul]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- The propagator of `oscMatrix` satisfies the contraction growth bound `(0, 1)`. -/
theorem hasGrowthBound_propagator_oscMatrix :
    HasGrowthBound (propagator oscMatrix) 0 1 :=
  hasGrowthBound_propagator_of_inner_le continuous_oscMatrix.locallyIntegrable
    (.of_forall inner_oscMatrix_nonpos)

/-- At `t = 0`, `‖oscMatrix 0‖ ≥ 5` because `‖oscMatrix 0 (1, 0)‖ = √34`. -/
theorem five_le_norm_oscMatrix_zero : (5 : ℝ) ≤ ‖oscMatrix 0‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have himg : ‖oscMatrix 0 e₀‖ ^ 2 = 34 := by
    dsimp only [oscMatrix, e₀]
    rw [Matrix.toEuclideanCLM_toLp]
    simp only [Real.cos_zero, mul_one, Real.sin_zero, add_zero, Matrix.mulVec_cons,
      Nat.succ_eq_add_one, Nat.reduceAdd, one_smul, zero_smul, Matrix.mulVec_empty,
      EuclideanSpace.norm_sq_eq, Function.comp_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.head_cons, even_two, Even.neg_pow,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hle : ‖oscMatrix 0 e₀‖ ≤ ‖oscMatrix 0‖ := by
    simpa [he₀] using (oscMatrix 0).le_opNorm e₀
  have hsq : (25 : ℝ) ≤ ‖oscMatrix 0‖ ^ 2 := by
    calc (25 : ℝ) ≤ 34 := by norm_num
      _ = ‖oscMatrix 0 e₀‖ ^ 2 := himg.symm
      _ ≤ ‖oscMatrix 0‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith)

end OscillatingMatrix

end TauCeti.Examples.ExponentialIntegrator
