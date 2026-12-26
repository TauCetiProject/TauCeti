/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Eigentriple
public import TauCeti.Examples.Dynamics.SymbolicDynamics.RuelleOperator.Basic

/-!
# Worked examples: eigentriples of the Ruelle operator

* **Full shift.** For a potential `φ x = p (x 0)` on the full shift, the eigentriple `(r, h, ν)` has
  `r = ∑ i, exp (p i)` and `h = 1`, and `ν` is the Bernoulli measure: the coordinates are
  independent under `ν`, with weights `exp (p i) / r`.
* **Golden-mean shift.** For the zero potential on the golden-mean shift, `r` is the golden ratio
  `φ`, and `h` is proportional to `x ↦ u (x 0)` for the left Perron vector `u = (φ, 1)` of the
  transition matrix.
-/

public section

open MeasureTheory Real
open scoped goldenRatio

namespace TauCeti.RuelleOperatorExamples

section FullShift

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {p : α → ℝ} {r : ℝ}
  {h : C(sftOneSided fun _ _ : α ↦ true, ℝ)} {ν : Measure (sftOneSided fun _ _ : α ↦ true)}

/-- For a potential `x ↦ p (x 0)` on the full shift, the eigenvalue of the eigentriple is
`∑ i, exp (p i)`. -/
theorem eigenvalue_fullShift (H : IsRuelleEigentriple (sftEvalZero _ p) r h ν) :
    r = ∑ i, exp (p i) :=
  (H.eigenvalue_eq_of_forall_pos (fun _ ↦ one_pos) (ruelleOperator_fullShift_one p)).symm

/-- For a potential `x ↦ p (x 0)` on the full shift, the eigenfunction of the eigentriple is the
constant `1`. -/
theorem eigenfunction_fullShift (H : IsRuelleEigentriple (sftEvalZero _ p) r h ν) : h = 1 := by
  classical
  have := H.isProbabilityMeasure
  have hA : (sftTransitionMatrix ℝ fun _ _ : α ↦ true).IsPrimitive :=
    ⟨sftTransitionMatrix_nonneg _, 1, one_pos, fun i j ↦ by simp⟩
  have hp : sftEvalZero _ p ∈ sftLipschitz (fun _ _ ↦ true) (1 / 2) :=
    mem_sftLipschitz_of_forall_eq (by norm_num) 1 fun x y hxy ↦ by simp [hxy 0 one_pos]
  have h1 := H.eq_integral_smul_of_ruelleOperator_eq_smul hA (by norm_num) hp
    ((ruelleOperator_fullShift_one p).trans (by rw [eigenvalue_fullShift H]))
  simpa using h1.symm

/-- For a potential `x ↦ p (x 0)` on the full shift, the eigenmeasure is the Bernoulli measure with
the weights `exp (p i) / ∑ j, exp (p j)`: the integral of a product of functions of the first `n`
coordinates is the product of their means for these weights. -/
theorem integral_prod_fullShift (H : IsRuelleEigentriple (sftEvalZero _ p) r h ν) (n : ℕ)
    (g : ℕ → α → ℝ) :
    ∫ x, ∏ k ∈ Finset.range n, g k (x.val k) ∂ν =
      ∏ k ∈ Finset.range n, ∑ i, g k i * (exp (p i) / ∑ j, exp (p j)) := by
  have := H.isProbabilityMeasure
  rw [← eigenvalue_fullShift H]
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    -- The product is `(G ∘ σ) (g 0 ∘ x₀)`, which `L` maps to a multiple of `G`.
    let G : C(sftOneSided fun _ _ : α ↦ true, ℝ) :=
      ⟨fun x ↦ ∏ k ∈ Finset.range n, g (k + 1) (x.val k), continuous_finsetProd _ fun k _ ↦
        continuous_of_discreteTopology.comp ((continuous_apply k).comp continuous_subtypeVal)⟩
    let F : C(sftOneSided fun _ _ : α ↦ true, ℝ) :=
      G.comp ⟨sftShift _, continuous_sftShift⟩ * sftEvalZero _ (g 0)
    have hLg : ruelleOperator (fun _ _ ↦ true) (sftEvalZero _ p) (sftEvalZero _ (g 0)) =
        (∑ i, g 0 i * exp (p i)) • 1 := by
      ext x
      simp [ruelleOperator_apply, mul_comm]
    have hL := H.integral_ruelleOperator F
    rw [ruelleOperator_comp_sftShift_mul, hLg, mul_smul_comm, mul_one] at hL
    have hG : ∫ x, G x ∂ν = ∏ k ∈ Finset.range n, ∑ i, g (k + 1) i * (exp (p i) / r) :=
      ih fun k ↦ g (k + 1)
    simp only [smul_apply, smul_eq_mul, integral_const_mul, hG] at hL
    have hprod : ∫ x, ∏ k ∈ Finset.range (n + 1), g k (x.val k) ∂ν = ∫ x, F x ∂ν :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [F, G, Finset.prod_range_succ'])
    have hsum : ∑ i, g 0 i * (exp (p i) / r) = (∑ i, g 0 i * exp (p i)) / r := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc _ _ _).symm
    rw [hprod, Finset.prod_range_succ', hsum]
    refine mul_left_cancel₀ H.eigenvalue_pos.ne' (hL.symm.trans ?_)
    field_simp [H.eigenvalue_pos.ne']

end FullShift

section GoldenMean

open FiniteTypeEntropyExamples

variable {r : ℝ} {h : C(sftOneSided goldenMean, ℝ)} {ν : Measure (sftOneSided goldenMean)}

/-- For the zero potential on the golden-mean shift, the eigenvalue of the eigentriple is the golden
ratio. -/
theorem eigenvalue_goldenMean (H : IsRuelleEigentriple 0 r h ν) : r = φ := by
  refine (H.eigenvalue_eq_of_forall_pos (fun x ↦ ?_) ruelleOperator_goldenMean).symm
  rw [sftEvalZero_apply]
  generalize x.val 0 = i
  fin_cases i
  exacts [goldenRatio_pos, one_pos]

/-- For the zero potential on the golden-mean shift, the function `x ↦ u (x 0)` for the left Perron
vector `u = (φ, 1)` is a multiple of the eigenfunction of the eigentriple. -/
theorem sftEvalZero_eq_smul_goldenMean (H : IsRuelleEigentriple 0 r h ν) :
    sftEvalZero _ ![φ, 1] = (∫ x, sftEvalZero goldenMean ![φ, 1] x ∂ν) • h := by
  have hA : (sftTransitionMatrix ℝ goldenMean).IsPrimitive := by
    simpa using isPrimitive_sftWeightMatrix_goldenMean 0
  exact H.eq_integral_smul_of_ruelleOperator_eq_smul hA (θ := 0) one_pos (zero_mem _)
    (ruelleOperator_goldenMean.trans (by rw [eigenvalue_goldenMean H]))

end GoldenMean

end TauCeti.RuelleOperatorExamples
