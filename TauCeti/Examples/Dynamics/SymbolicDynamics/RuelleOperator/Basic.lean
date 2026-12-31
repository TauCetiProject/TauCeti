/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator
public import TauCeti.Examples.Dynamics.Entropy.FiniteType
import all TauCeti.Examples.LinearAlgebra.Matrix.Irreducible.Period

/-!
# Worked examples: the Ruelle operator

* **Full shift.** For a potential `φ x = p (x 0)` on the full shift, the constant function `1` is an
  eigenfunction of the Ruelle operator, with eigenvalue `∑ i, exp (p i)`.
* **Golden-mean shift.** For the zero potential on the golden-mean shift, the Ruelle operator has
  eigenvalue `φ = (1 + √5) / 2`, with eigenfunction `x ↦ u (x 0)` for the left Perron vector
  `u = (φ, 1)` of the transition matrix. The normalized iterates `φ^(-n) L^n` applied to a function
  `x ↦ w (x 0)` converge uniformly to `(φ w₀ + w₁) / (φ² + 1)` times this eigenfunction.
-/

public section

open Filter Topology Real
open scoped Matrix goldenRatio

namespace TauCeti.RuelleOperatorExamples

/-- For a potential depending on the first coordinate on the full shift, the constant function `1`
is an eigenfunction of the Ruelle operator, with eigenvalue `∑ i, exp (p i)`. -/
theorem ruelleOperator_fullShift_one {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [Fintype α] (p : α → ℝ) :
    ruelleOperator (fun _ _ ↦ true) (sftEvalZero _ p) 1 = (∑ i, exp (p i)) • 1 := by
  ext x
  simp [ruelleOperator_apply]

/-- For a potential depending on the first coordinate on the full shift, the function `L^n 1` is the
constant `(∑ i, exp (p i)) ^ n`. -/
theorem ruelleOperator_fullShift_pow_one {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [Fintype α] (p : α → ℝ) (n : ℕ) :
    (ruelleOperator (fun _ _ ↦ true) (sftEvalZero _ p) ^ n) 1 =
      (∑ i, exp (p i)) ^ n • 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ruelleOperator_fullShift_one, map_smul, ih, smul_smul,
      ← pow_succ']

open FiniteTypeEntropyExamples

/-- The left Perron vector of the golden-mean matrix. -/
theorem vecMul_sftWeightMatrix_goldenMean :
    ![φ, 1] ᵥ* sftWeightMatrix goldenMean 0 = φ • ![φ, 1] := by
  rw [sftWeightMatrix_zero, sftTransitionMatrix_goldenMean]
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ← sq, goldenRatio_sq]

/-- The right Perron vector of the golden-mean matrix. -/
theorem sftWeightMatrix_goldenMean_mulVec :
    sftWeightMatrix goldenMean 0 *ᵥ ![φ, 1] = φ • ![φ, 1] := by
  rw [sftWeightMatrix_zero]
  exact sftTransitionMatrix_goldenMean_mulVec

/-- Every weight matrix of the golden-mean shift is primitive, since the golden-mean matrix is:
its square `!![2, 1; 1, 1]` is entrywise positive. -/
theorem isPrimitive_sftWeightMatrix_goldenMean (p : Fin 2 → Fin 2 → ℝ) :
    (sftWeightMatrix goldenMean p).IsPrimitive := by
  rw [isPrimitive_sftWeightMatrix_iff, sftTransitionMatrix_goldenMean]
  simpa only [PeriodExamples.fib] using PeriodExamples.isPrimitive_fib

/-- On the golden-mean shift with zero potential, `x ↦ u (x 0)` with `u = (φ, 1)` is an
eigenfunction of the Ruelle operator, with eigenvalue the golden ratio. -/
theorem ruelleOperator_goldenMean :
    ruelleOperator goldenMean 0 (sftEvalZero _ ![φ, 1]) = φ • sftEvalZero _ ![φ, 1] := by
  rw [ruelleOperator_sftEvalZero (p := 0) (fun _ ↦ by simp), vecMul_sftWeightMatrix_goldenMean,
    map_smul]

/-- On the golden-mean shift with zero potential, the normalized iterates of the Ruelle operator
applied to `x ↦ w (x 0)` converge uniformly to a multiple of the eigenfunction. -/
theorem tendsto_inv_pow_smul_ruelleOperator_pow_goldenMean (w : Fin 2 → ℝ) :
    Tendsto (fun n : ℕ ↦ (φ ^ n)⁻¹ • (ruelleOperator goldenMean 0 ^ n) (sftEvalZero _ w))
      atTop (𝓝 (((φ * w 0 + w 1) / (φ ^ 2 + 1)) • sftEvalZero _ ![φ, 1])) := by
  have hpos (i : Fin 2) : 0 < (![φ, 1] : Fin 2 → ℝ) i := by
    fin_cases i
    exacts [goldenRatio_pos, one_pos]
  have hzero (x : sftOneSided goldenMean) : (0 : C(sftOneSided goldenMean, ℝ)) x =
      (0 : Fin 2 → Fin 2 → ℝ) (x.val 0) (x.val 1) := by simp
  convert tendsto_inv_pow_smul_ruelleOperator_pow_sftEvalZero hzero
    (isPrimitive_sftWeightMatrix_goldenMean 0) hpos sftWeightMatrix_goldenMean_mulVec hpos
    vecMul_sftWeightMatrix_goldenMean w using 4
  · simp [dotProduct, Fin.sum_univ_two, mul_comm]
  · simp [dotProduct, Fin.sum_univ_two, -goldenRatio_sq, sq]

end TauCeti.RuelleOperatorExamples
