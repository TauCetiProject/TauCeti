/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Pointwise Bochner integrals of function-valued simple functions

For a simple function `f : SimpleFunc X (Z → E)` taking values in a function space `Z → E` over a
normed `ℝ`-vector space `E` under a finite measure `μ`:

* `MeasureTheory.SimpleFunc.integral_apply_eq_sum_measureReal_smul`: when `E` is complete, the
  pointwise Bochner integral `fun z ↦ ∫ x, f x z ∂μ` equals the finite sum
  `∑ v ∈ f.range, μ.real (f ⁻¹' {v}) • v`.
* `MeasureTheory.SimpleFunc.integral_apply_mem`: without completeness, if `f x ∈ P` almost
  everywhere for an `R`-submodule `P : Submodule R (Z → E)` with `[SMul ℝ R]` and
  `[IsScalarTower ℝ R E]`, then `fun z ↦ ∫ x, f x z ∂μ ∈ P`.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.SimpleFunc

variable {X Z E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X}

/-- The pointwise Bochner integral of a simple function `f : SimpleFunc X (Z → E)` into a complete
normed `ℝ`-vector space equals the finite sum of its values weighted by the real measures of their
fibres, for any finite measure `μ`. -/
theorem integral_apply_eq_sum_measureReal_smul [CompleteSpace E] [IsFiniteMeasure μ]
    (f : SimpleFunc X (Z → E)) :
    (fun z ↦ ∫ x, f x z ∂μ) = ∑ v ∈ f.range, μ.real (f ⁻¹' {v}) • v := by
  ext z
  calc ∫ x, f x z ∂μ
      = ∫ x, ∑ v ∈ f.range, (f ⁻¹' {v}).indicator (fun _ ↦ v z) x ∂μ := by
          congr 1; ext x; classical simp [Set.indicator_apply, f.mem_range_self]
    _ = ∑ v ∈ f.range, ∫ x, (f ⁻¹' {v}).indicator (fun _ ↦ v z) x ∂μ :=
          integral_finsetSum _ fun v _ ↦
            (integrable_const (v z)).indicator (f.measurableSet_fiber v)
    _ = (∑ v ∈ f.range, μ.real (f ⁻¹' {v}) • v) z := by
          rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun v _ ↦
            integral_indicator_const (v z) (f.measurableSet_fiber v)

/-- The pointwise Bochner integral of a simple function `f : SimpleFunc X (Z → E)` taking values
almost everywhere in an `R`-submodule `P : Submodule R (Z → E)` lies in `P`, for any finite measure
`μ` and any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]`. -/
theorem integral_apply_mem {R : Type*} [IsFiniteMeasure μ] [Semiring R] [Module R E] [SMul ℝ R]
    [IsScalarTower ℝ R E] (f : SimpleFunc X (Z → E)) {P : Submodule R (Z → E)}
    (hP : ∀ᵐ x ∂μ, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P := by
  by_cases hE : CompleteSpace E
  · rw [f.integral_apply_eq_sum_measureReal_smul]
    refine P.sum_mem fun v _ ↦ ?_
    by_cases hv0 : μ.real (f ⁻¹' {v}) = 0
    · simp [hv0]
    · have hne : μ (f ⁻¹' {v}) ≠ 0 := fun h ↦ hv0 (by simp [Measure.real, h])
      have hnonempty : ((f ⁻¹' {v}) ∩ {x | f x ∈ P}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub : f ⁻¹' {v} ⊆ {x | f x ∉ P} := fun x hx hmem ↦
          Set.notMem_empty x (hempty ▸ ⟨hx, hmem⟩)
        exact hne (measure_mono_null hsub hP)
      obtain ⟨x, hx_eq, hx_mem⟩ := hnonempty
      exact P.smul_of_tower_mem _ (hx_eq ▸ hx_mem)
  · simp only [integral_of_not_completeSpace hE]; exact P.zero_mem

end MeasureTheory.SimpleFunc
