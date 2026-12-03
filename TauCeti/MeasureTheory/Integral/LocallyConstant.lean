/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Bochner integrals of locally constant functions

A locally constant function `f : X → E` taking finitely many values (in particular, any locally
constant function on a compact space) on a measurable space with `[OpensMeasurableSpace X]` is a
finite sum of constant functions on its open fibres. Consequently:

* For a finite measure `μ`, `f` is Bochner integrable (`integrable_of_finite_range`, `integrable`),
  and when `E` is complete its integral equals `∑ v, μ.real (f ⁻¹' {v}) • v`
  (`integral_eq_sum_measureReal_smul_of_finite_range`, `integral_eq_sum_measureReal_smul`). For a
  locally constant family `f : X → Z → E` with finite range, the pointwise integral satisfies the
  same sum formula (`integral_apply_eq_sum_measureReal_smul_of_finite_range`) and lies in every
  `R`-submodule containing all `f x` (`integral_mem_submodule_of_finite_range`,
  `integral_mem_submodule`), for any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]` (no completeness
  needed).
* For an arbitrary measure `μ`, the sum formula holds whenever `Integrable f μ` and `E` is complete
  (`integral_eq_sum_measureReal_smul_of_integrable`), and `∫ x, f x ∂μ` lies in every `R`-submodule
  containing all `f x` (`integral_mem_of_finite_range`, `integral_mem`, no completeness needed).

This supplies the averaging step for locally constant families of Schwartz–Bruhat functions over
compact groups.

## Provenance

Adapted from `New.integral_mem_of_isLocallyConstant` in
`grh/src/Lib/Adelic/Adeles/LocalFactors.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ`-valued functions on a compact Borel space with a finite measure to normed
`ℝ`-vector spaces, `[OpensMeasurableSpace X]`, finite-range locally constant functions, arbitrary
measures for `integral_mem*`, and `R`-submodules for any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]`.
-/

public section

open MeasureTheory Set

namespace IsLocallyConstant

private theorem eq_sum_indicator_fiber {X α β : Type*} [AddCommMonoid β] {f : X → α}
    (hfin : (range f).Finite) (g : α → β) (x : X) :
    g (f x) = ∑ v ∈ hfin.toFinset, (f ⁻¹' {v}).indicator (fun _ ↦ g v) x := by
  classical
  rw [Finset.sum_eq_single (f x)]
  · simp [Set.indicator_of_mem]
  · intro v _ hv
    exact Set.indicator_of_notMem hv.symm _
  · intro hnot
    exact absurd (hfin.mem_toFinset.mpr ⟨x, rfl⟩) hnot

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] {μ : Measure X}

/-- A locally constant function with finite range is Bochner integrable for any finite measure
when open sets are measurable. -/
theorem integrable_of_finite_range [IsFiniteMeasure μ] {f : X → E} (hf : IsLocallyConstant f)
    (hfin : (range f).Finite) : Integrable f μ := by
  have hsum : f = fun x ↦ ∑ v ∈ hfin.toFinset, (f ⁻¹' {v}).indicator (fun _ ↦ v) x :=
    funext (eq_sum_indicator_fiber hfin id)
  rw [hsum]
  exact integrable_finsetSum _ fun v _ ↦
    (integrable_const v).indicator (hf.isOpen_fiber v).measurableSet

/-- A locally constant function on a compact space is Bochner integrable for any finite measure
when open sets are measurable. -/
theorem integrable [CompactSpace X] [IsFiniteMeasure μ] {f : X → E} (hf : IsLocallyConstant f) :
    Integrable f μ :=
  hf.integrable_of_finite_range hf.range_finite

variable [NormedSpace ℝ E]

/-- The Bochner integral of an integrable locally constant function with finite range into a
complete normed `ℝ`-vector space is the sum of its values weighted by the real measures of their
fibres, for any measure `μ`. -/
theorem integral_eq_sum_measureReal_smul_of_integrable [CompleteSpace E] {f : X → E}
    (hf : IsLocallyConstant f) (hfin : (range f).Finite) (hint : Integrable f μ) :
    ∫ x, f x ∂μ = ∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v := by
  have hint_ind (v : E) : Integrable ((f ⁻¹' {v}).indicator fun _ ↦ v) μ := by
    have heq : (f ⁻¹' {v}).indicator (fun _ ↦ v) = (f ⁻¹' {v}).indicator f :=
      Set.indicator_congr fun _ hx ↦ (Set.mem_singleton_iff.mp hx).symm
    exact heq ▸ hint.indicator (hf.isOpen_fiber v).measurableSet
  calc ∫ x, f x ∂μ
      = ∫ x, ∑ v ∈ hfin.toFinset, (f ⁻¹' {v}).indicator (fun _ ↦ v) x ∂μ := by
          congr 1; exact funext (eq_sum_indicator_fiber hfin id)
    _ = ∑ v ∈ hfin.toFinset, ∫ x, (f ⁻¹' {v}).indicator (fun _ ↦ v) x ∂μ :=
          integral_finsetSum _ fun v _ ↦ hint_ind v
    _ = ∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v :=
          Finset.sum_congr rfl fun v _ ↦
            integral_indicator_const v (hf.isOpen_fiber v).measurableSet

/-- The Bochner integral of a locally constant function with finite range into a complete normed
`ℝ`-vector space is the sum of its values weighted by the real measures of their fibres, for any
finite measure `μ`. -/
theorem integral_eq_sum_measureReal_smul_of_finite_range [CompleteSpace E] [IsFiniteMeasure μ]
    {f : X → E} (hf : IsLocallyConstant f) (hfin : (range f).Finite) :
    ∫ x, f x ∂μ = ∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v :=
  hf.integral_eq_sum_measureReal_smul_of_integrable hfin (hf.integrable_of_finite_range hfin)

/-- The Bochner integral of a locally constant function on a compact space into a complete normed
`ℝ`-vector space is the sum of its values weighted by the real measures of their fibres, for any
finite measure `μ`. -/
theorem integral_eq_sum_measureReal_smul [CompleteSpace E] [CompactSpace X] [IsFiniteMeasure μ]
    {f : X → E} (hf : IsLocallyConstant f) :
    ∫ x, f x ∂μ = ∑ v ∈ hf.range_finite.toFinset, μ.real (f ⁻¹' {v}) • v :=
  hf.integral_eq_sum_measureReal_smul_of_finite_range hf.range_finite

/-- The Bochner integral of a locally constant function with finite range lies in every
`R`-submodule containing its values, for any measure `μ` and any `[SMul ℝ R]` with
`[IsScalarTower ℝ R E]`. -/
theorem integral_mem_of_finite_range {R : Type*} [Semiring R] [Module R E] [SMul ℝ R]
    [IsScalarTower ℝ R E] {f : X → E} (hf : IsLocallyConstant f) (hfin : (range f).Finite)
    {P : Submodule R E} (hP : ∀ x, f x ∈ P) : ∫ x, f x ∂μ ∈ P := by
  by_cases hE : CompleteSpace E
  · by_cases hint : Integrable f μ
    · rw [hf.integral_eq_sum_measureReal_smul_of_integrable hfin hint]
      exact P.sum_mem fun v hv ↦
        let ⟨x, hx⟩ := hfin.mem_toFinset.mp hv; P.smul_of_tower_mem _ (hx ▸ hP x)
    · rw [integral_undef hint]; exact P.zero_mem
  · rw [integral_of_not_completeSpace hE]; exact P.zero_mem

/-- The Bochner integral of a locally constant function on a compact space lies in every
`R`-submodule containing its values, for any measure `μ`. -/
theorem integral_mem [CompactSpace X] {R : Type*} [Semiring R] [Module R E] [SMul ℝ R]
    [IsScalarTower ℝ R E] {f : X → E} (hf : IsLocallyConstant f) {P : Submodule R E}
    (hP : ∀ x, f x ∈ P) : ∫ x, f x ∂μ ∈ P :=
  hf.integral_mem_of_finite_range hf.range_finite hP

/-- The pointwise Bochner integral of a locally constant family `f : X → Z → E` with finite range
into a complete normed `ℝ`-vector space equals the finite sum of the family members weighted by
the real measures of their fibres, for any finite measure `μ`. -/
theorem integral_apply_eq_sum_measureReal_smul_of_finite_range {Z : Type*} [CompleteSpace E]
    [IsFiniteMeasure μ] {f : X → Z → E} (hf : IsLocallyConstant f) (hfin : (range f).Finite) :
    (fun z ↦ ∫ x, f x z ∂μ) = ∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v := by
  ext z
  calc ∫ x, f x z ∂μ
      = ∫ x, ∑ v ∈ hfin.toFinset, (f ⁻¹' {v}).indicator (fun _ ↦ v z) x ∂μ := by
          congr 1; exact funext (eq_sum_indicator_fiber hfin (· z))
    _ = ∑ v ∈ hfin.toFinset, ∫ x, (f ⁻¹' {v}).indicator (fun _ ↦ v z) x ∂μ :=
          integral_finsetSum _ fun v _ ↦
            (integrable_const (v z)).indicator (hf.isOpen_fiber v).measurableSet
    _ = (∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v) z := by
          rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun v _ ↦
            integral_indicator_const (v z) (hf.isOpen_fiber v).measurableSet

/-- The pointwise Bochner integral of a locally constant family `f : X → Z → E` with finite range
lies in every `R`-submodule `P : Submodule R (Z → E)` containing all members `f x`, for any finite
measure `μ` and any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]`. -/
theorem integral_mem_submodule_of_finite_range {Z R : Type*} [IsFiniteMeasure μ] [Semiring R]
    [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E] {f : X → Z → E} (hf : IsLocallyConstant f)
    (hfin : (range f).Finite) {P : Submodule R (Z → E)} (hP : ∀ x, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P := by
  by_cases hE : CompleteSpace E
  · rw [hf.integral_apply_eq_sum_measureReal_smul_of_finite_range hfin]
    exact P.sum_mem fun v hv ↦
      let ⟨x, hx⟩ := hfin.mem_toFinset.mp hv; P.smul_of_tower_mem _ (hx ▸ hP x)
  · simp only [integral_of_not_completeSpace hE]; exact P.zero_mem

/-- The pointwise Bochner integral of a locally constant family `f : X → Z → E` on a compact space
lies in every `R`-submodule `P : Submodule R (Z → E)` containing all members `f x`, for any finite
measure `μ`. -/
theorem integral_mem_submodule {Z R : Type*} [CompactSpace X] [IsFiniteMeasure μ] [Semiring R]
    [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E] {f : X → Z → E} (hf : IsLocallyConstant f)
    {P : Submodule R (Z → E)} (hP : ∀ x, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P :=
  hf.integral_mem_submodule_of_finite_range hf.range_finite hP

end IsLocallyConstant
