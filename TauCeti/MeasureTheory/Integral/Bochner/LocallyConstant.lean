/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bochner integrals of locally constant functions

A locally constant function `f : X → E` taking finitely many values (in particular, any locally
constant function on a compact space) on a measurable space with `[OpensMeasurableSpace X]` is a
`MeasureTheory.SimpleFunc` on its open fibres. Consequently:

* For a finite measure `μ`, `f` is Bochner integrable
  (`IsLocallyConstant.integrable_of_finite_range`, `IsLocallyConstant.integrable`), and when `E` is
  complete its integral equals `∑ v, μ.real (f ⁻¹' {v}) • v`
  (`IsLocallyConstant.integral_eq_sum_measureReal_smul_of_finite_range`,
  `IsLocallyConstant.integral_eq_sum_measureReal_smul`), and more generally for any measure `μ` when
  `Integrable f μ` (`IsLocallyConstant.integral_eq_sum_measureReal_smul_of_integrable`).
* For a simple function `f : X →ₛ (Z → E)` on any measurable space with a finite measure `μ`, the
  pointwise integral satisfies the same sum formula
  (`MeasureTheory.SimpleFunc.integral_apply_eq_sum_measureReal_smul`) and lies in every
  `R`-submodule containing all `f x` (`MeasureTheory.SimpleFunc.integral_apply_mem`), for any
  `[SMul ℝ R]` with `[IsScalarTower ℝ R E]` (no completeness needed). Specializing via
  `SimpleFunc.mk` yields the corresponding lemmas for locally constant families
  (`IsLocallyConstant.integral_apply_eq_sum_measureReal_smul_of_finite_range`,
  `IsLocallyConstant.integral_apply_mem_of_finite_range`, `IsLocallyConstant.integral_apply_mem`).
* For an arbitrary measure `μ`, the integral of a locally constant function on a compact space lies
  in every `R`-submodule containing its values (`IsLocallyConstant.integral_mem`), via
  `MeasureTheory.integral_mem_of_finite_range`.

This supplies the averaging step for locally constant families of Schwartz–Bruhat functions over
compact groups.

## Provenance

Adapted from `New.integral_mem_of_isLocallyConstant` in
`grh/src/Lib/Adelic/Adeles/LocalFactors.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ`-valued functions on a compact Borel space with a finite measure to normed
`ℝ`-vector spaces, `[OpensMeasurableSpace X]`, simple functions and finite-range locally constant
functions, arbitrary measures for `integral_mem`, and `R`-submodules for any `[SMul ℝ R]` with
`[IsScalarTower ℝ R E]`.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.SimpleFunc

variable {X Z E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X}

/-- The pointwise Bochner integral of a simple function `f : X →ₛ (Z → E)` into a complete normed
`ℝ`-vector space equals the finite sum of its values weighted by the real measures of their fibres,
for any finite measure `μ`. -/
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

/-- The pointwise Bochner integral of a simple function `f : X →ₛ (Z → E)` lies in every
`R`-submodule `P : Submodule R (Z → E)` containing all members `f x`, for any finite measure `μ`
and any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]`. -/
theorem integral_apply_mem {R : Type*} [IsFiniteMeasure μ] [Semiring R] [Module R E] [SMul ℝ R]
    [IsScalarTower ℝ R E] (f : SimpleFunc X (Z → E)) {P : Submodule R (Z → E)}
    (hP : ∀ x, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P := by
  by_cases hE : CompleteSpace E
  · rw [f.integral_apply_eq_sum_measureReal_smul]
    exact P.sum_mem fun v hv ↦
      let ⟨x, hx⟩ := f.mem_range.mp hv; P.smul_of_tower_mem _ (hx ▸ hP x)
  · simp only [integral_of_not_completeSpace hE]; exact P.zero_mem

end MeasureTheory.SimpleFunc

namespace IsLocallyConstant

/-- The Bochner integral of a locally constant function on a compact space lies in every
`R`-submodule containing its values, for any measure `μ`. -/
theorem integral_mem {X E R : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [Semiring R] [Module R E] [SMul ℝ R]
    [IsScalarTower ℝ R E] {f : X → E} (hf : IsLocallyConstant f) {P : Submodule R E}
    (hP : ∀ x, f x ∈ P) : ∫ x, f x ∂μ ∈ P :=
  MeasureTheory.integral_mem_of_finite_range hf.range_finite hP

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] {μ : Measure X}

/-- A locally constant function with finite range is Bochner integrable for any finite measure
when open sets are measurable. -/
theorem integrable_of_finite_range [IsFiniteMeasure μ] {f : X → E} (hf : IsLocallyConstant f)
    (hfin : (range f).Finite) : Integrable f μ :=
  (SimpleFunc.mk f (fun v ↦ (hf.isOpen_fiber v).measurableSet) hfin).integrable_of_isFiniteMeasure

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
    ∫ x, f x ∂μ = ∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v :=
  (SimpleFunc.mk f (fun v ↦ (hf.isOpen_fiber v).measurableSet) hfin).integral_eq_sum hint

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

/-- The pointwise Bochner integral of a locally constant family `f : X → Z → E` with finite range
into a complete normed `ℝ`-vector space equals the finite sum of the family members weighted by
the real measures of their fibres, for any finite measure `μ`. -/
theorem integral_apply_eq_sum_measureReal_smul_of_finite_range {Z : Type*} [CompleteSpace E]
    [IsFiniteMeasure μ] {f : X → Z → E} (hf : IsLocallyConstant f) (hfin : (range f).Finite) :
    (fun z ↦ ∫ x, f x z ∂μ) = ∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v :=
  (SimpleFunc.mk f (fun v ↦ (hf.isOpen_fiber v).measurableSet)
    hfin).integral_apply_eq_sum_measureReal_smul

/-- The pointwise Bochner integral of a locally constant family `f : X → Z → E` with finite range
lies in every `R`-submodule `P : Submodule R (Z → E)` containing all members `f x`, for any finite
measure `μ` and any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]`. -/
theorem integral_apply_mem_of_finite_range {Z R : Type*} [IsFiniteMeasure μ] [Semiring R]
    [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E] {f : X → Z → E} (hf : IsLocallyConstant f)
    (hfin : (range f).Finite) {P : Submodule R (Z → E)} (hP : ∀ x, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P :=
  (SimpleFunc.mk f (fun v ↦ (hf.isOpen_fiber v).measurableSet) hfin).integral_apply_mem hP

/-- The pointwise Bochner integral of a locally constant family `f : X → Z → E` on a compact space
lies in every `R`-submodule `P : Submodule R (Z → E)` containing all members `f x`, for any finite
measure `μ`. -/
theorem integral_apply_mem {Z R : Type*} [CompactSpace X] [IsFiniteMeasure μ] [Semiring R]
    [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E] {f : X → Z → E} (hf : IsLocallyConstant f)
    {P : Submodule R (Z → E)} (hP : ∀ x, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P :=
  hf.integral_apply_mem_of_finite_range hf.range_finite hP

end IsLocallyConstant
