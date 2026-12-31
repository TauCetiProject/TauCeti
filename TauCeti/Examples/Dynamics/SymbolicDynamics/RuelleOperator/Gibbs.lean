/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Gibbs.Parry
public import TauCeti.Examples.Dynamics.SymbolicDynamics.RuelleOperator.Eigentriple

/-!
# Worked examples: Gibbs measures of the Ruelle operator

* **Full shift.** For a potential `φ x = p (x 0)` on the full shift, the Gibbs measure is the
  eigenmeasure `ν`, since the eigenfunction is `1`. It is the Bernoulli measure with the weights
  `exp (p i) / ∑ j, exp (p j)`.
* **Golden-mean shift.** For the zero potential on the golden-mean shift, the Gibbs measure is the
  Parry measure: the cylinder `[x 0, …, x n]` has mass `u (x 0) u (x n) / (φ ^ n (φ ^ 2 + 1))`, with
  `φ` the golden ratio and `u = (φ, 1)`.
-/

public section

open MeasureTheory Real
open scoped goldenRatio

namespace TauCeti.RuelleOperatorExamples

section FullShift

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {p : α → ℝ} {r : ℝ}
  {h : C(sftOneSided fun _ _ : α ↦ true, ℝ)} {ν : Measure (sftOneSided fun _ _ : α ↦ true)}

/-- For a potential `x ↦ p (x 0)` on the full shift, the Gibbs measure is the eigenmeasure. -/
theorem ruelleGibbsMeasure_fullShift (H : IsRuelleEigentriple (sftEvalZero _ p) r h ν) :
    ruelleGibbsMeasure h ν = ν := by
  rw [eigenfunction_fullShift H, ruelleGibbsMeasure_one]

/-- For a potential `x ↦ p (x 0)` on the full shift, the Gibbs measure is the Bernoulli measure with
the weights `exp (p i) / ∑ j, exp (p j)`: the integral of a product of functions of the first `n`
coordinates is the product of their means for these weights. -/
theorem integral_prod_ruelleGibbsMeasure_fullShift
    (H : IsRuelleEigentriple (sftEvalZero _ p) r h ν) (n : ℕ) (g : ℕ → α → ℝ) :
    ∫ x, ∏ k ∈ Finset.range n, g k (x.val k) ∂ruelleGibbsMeasure h ν =
      ∏ k ∈ Finset.range n, ∑ i, g k i * (exp (p i) / ∑ j, exp (p j)) := by
  rw [ruelleGibbsMeasure_fullShift H, integral_prod_fullShift H]

end FullShift

section GoldenMean

open FiniteTypeEntropyExamples

/-- The Perron data of the golden-mean matrix: the eigenvalue is the golden ratio `φ`, and both
Perron vectors are `(φ, 1)`. -/
noncomputable def goldenMeanParryData : ParryData goldenMean where
  root := φ
  root_pos := goldenRatio_pos
  left := ![φ, 1]
  right := ![φ, 1]
  left_pos i := by
    fin_cases i
    exacts [goldenRatio_pos, one_pos]
  right_pos i := by
    fin_cases i
    exacts [goldenRatio_pos, one_pos]
  left_eigen := by
    rw [Matrix.mulVec_transpose, ← sftWeightMatrix_zero]
    exact vecMul_sftWeightMatrix_goldenMean
  right_eigen := sftTransitionMatrix_goldenMean_mulVec

@[simp]
theorem goldenMeanParryData_root : goldenMeanParryData.root = φ :=
  (rfl)

@[simp]
theorem goldenMeanParryData_left : goldenMeanParryData.left = ![φ, 1] :=
  (rfl)

@[simp]
theorem goldenMeanParryData_right : goldenMeanParryData.right = ![φ, 1] :=
  (rfl)

variable {r : ℝ} {h : C(sftOneSided goldenMean, ℝ)} {ν : Measure (sftOneSided goldenMean)}

/-- For the zero potential on the golden-mean shift, the Gibbs measure of the cylinder
`[x 0, …, x n]` is `u (x 0) u (x n) / (φ ^ n (φ ^ 2 + 1))`, for the Perron vector `u = (φ, 1)`. -/
theorem ruelleGibbsMeasure_real_sftCylinder_goldenMean (H : IsRuelleEigentriple 0 r h ν)
    (x : sftOneSided goldenMean) (n : ℕ) :
    (ruelleGibbsMeasure h ν).real (sftCylinder x (n + 1)) =
      (![φ, 1] : Fin 2 → ℝ) (x.val 0) * (![φ, 1] : Fin 2 → ℝ) (x.val n) /
        (φ ^ n * (φ ^ 2 + 1)) := by
  have hA : (sftTransitionMatrix ℝ goldenMean).IsPrimitive := by
    simpa using isPrimitive_sftWeightMatrix_goldenMean 0
  have hdot : (![φ, 1] : Fin 2 → ℝ) ⬝ᵥ ![φ, 1] = φ ^ 2 + 1 := by
    simp [dotProduct, Fin.sum_univ_two, -goldenRatio_sq, sq]
  rw [H.ruelleGibbsMeasure_real_sftCylinder_succ hA goldenMeanParryData, goldenMeanParryData_root,
    goldenMeanParryData_left, goldenMeanParryData_right, hdot]

end GoldenMean

end TauCeti.RuelleOperatorExamples
