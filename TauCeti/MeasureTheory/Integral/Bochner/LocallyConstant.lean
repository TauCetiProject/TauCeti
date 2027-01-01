/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.MeasureTheory.Integral.Bochner.SimpleFunc
public import TauCeti.Topology.LocallyConstant.CompactSupport.Filtration
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.LocallyConstant.Compact
import TauCeti.Topology.Spectral.Prespectral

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
* Specializing `MeasureTheory.SimpleFunc.integral_apply_eq_sum_measureReal_smul` and
  `MeasureTheory.SimpleFunc.integral_apply_mem` via `SimpleFunc.mk` yields the pointwise sum
  formula and almost-everywhere submodule-membership lemmas for locally constant families
  (`IsLocallyConstant.integral_apply_eq_sum_measureReal_smul_of_finite_range`,
  `IsLocallyConstant.integral_apply_mem_of_finite_range`, `IsLocallyConstant.integral_apply_mem`).
* A linear map that is constant on a locally constant family over a compact space with a
  probability measure takes the same value on its pointwise mean
  (`IsLocallyConstant.map_integral_apply_eq`).
* A locally constant map to a vector space without a topology has an integral over a compact set, a
  vector that is characterized by its images under linear maps to Banach spaces
  (`IsLocallyConstant.exists_forall_setIntegral_apply_eq`).
* For an arbitrary measure `μ`, the integral of a locally constant function on a compact space
  taking values almost everywhere in an `R`-submodule lies in that submodule
  (`IsLocallyConstant.integral_mem`), via `MeasureTheory.integral_mem_of_finite_range`.
* A locally constant function with compact support is integrable for every measure that is finite on
  compact sets (`LocallyConstant.compactlySupported.integrable`). On a topological group, so is the
  convolution integrand `y ↦ f₁ y * f₂ (y⁻¹ * x)` of two such functions with values in a normed ring
  (`LocallyConstant.compactlySupported.integrable_mul_inv_mul`).
* On a locally compact, zero-dimensional Hausdorff space, every nonempty open set `U` contains a
  nonempty compact open set `K`. For a measure that is positive on nonempty open sets and finite on
  compact sets, the indicator of `K` times a nonzero vector is a locally constant function with
  compact support, vanishing off `U`, whose integral is nonzero
  (`LocallyConstant.exists_mem_compactlySupportedIn_integral_ne_zero`).

This supplies the averaging step for locally constant families of Schwartz–Bruhat functions over
compact groups.

## Provenance

Adapted from `New.integral_mem_of_isLocallyConstant` in
`grh/src/Lib/Adelic/Adeles/LocalFactors.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ`-valued functions on a compact Borel space with a finite measure to normed
`ℝ`-vector spaces, `[OpensMeasurableSpace X]`, simple functions and finite-range locally constant
functions, arbitrary measures for `integral_mem`, almost-everywhere membership hypotheses, and
`R`-submodules for any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]`. The compact-open indicator
result `LocallyConstant.exists_mem_compactlySupportedIn_integral_ne_zero` is original to Tau Ceti.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace IsLocallyConstant

/-- The Bochner integral of a locally constant function on a compact space taking values almost
everywhere in an `R`-submodule `P` lies in `P`, for any measure `μ`. -/
theorem integral_mem {X E R : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [Semiring R] [Module R E] [SMul ℝ R]
    [IsScalarTower ℝ R E] {f : X → E} (hf : IsLocallyConstant f) {P : Submodule R E}
    (hP : ∀ᵐ x ∂μ, f x ∈ P) : ∫ x, f x ∂μ ∈ P :=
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
taking values almost everywhere in an `R`-submodule `P : Submodule R (Z → E)` lies in `P`, for any
finite measure `μ` and any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]`. -/
theorem integral_apply_mem_of_finite_range {Z R : Type*} [IsFiniteMeasure μ] [Semiring R]
    [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E] {f : X → Z → E} (hf : IsLocallyConstant f)
    (hfin : (range f).Finite) {P : Submodule R (Z → E)} (hP : ∀ᵐ x ∂μ, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P :=
  (SimpleFunc.mk f (fun v ↦ (hf.isOpen_fiber v).measurableSet) hfin).integral_apply_mem hP

/-- The pointwise Bochner integral of a locally constant family `f : X → Z → E` on a compact space
taking values almost everywhere in an `R`-submodule `P : Submodule R (Z → E)` lies in `P`, for any
finite measure `μ`. -/
theorem integral_apply_mem {Z R : Type*} [CompactSpace X] [IsFiniteMeasure μ] [Semiring R]
    [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E] {f : X → Z → E} (hf : IsLocallyConstant f)
    {P : Submodule R (Z → E)} (hP : ∀ᵐ x ∂μ, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P :=
  hf.integral_apply_mem_of_finite_range hf.range_finite hP

/-- A linear map that takes the value `v` on every member of a locally constant family
`f : X → Z → E`, over a compact space with a probability measure, takes the value `v` on the
pointwise mean `z ↦ ∫ x, f x z ∂μ` of the family. -/
theorem map_integral_apply_eq {Z F : Type*} [CompactSpace X] [IsProbabilityMeasure μ]
    [CompleteSpace E] [AddCommGroup F] [Module ℝ F] {f : X → Z → E} (hf : IsLocallyConstant f)
    (Λ : (Z → E) →ₗ[ℝ] F) {v : F} (hv : ∀ x, Λ (f x) = v) :
    Λ (fun z ↦ ∫ x, f x z ∂μ) = v := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  -- The mean minus `f x₀` is the mean of the family `f x - f x₀` in the kernel of `Λ`.
  have h_diff : (fun z ↦ ∫ x, f x z ∂μ) - f x₀ = fun z ↦ ∫ x, (f x - f x₀) z ∂μ := by
    ext z
    have hint : Integrable (fun x ↦ f x z) μ := (hf.comp (· z)).integrable
    simp [integral_sub hint (integrable_const _)]
  have h_ker : (fun z ↦ ∫ x, f x z ∂μ) - f x₀ ∈ LinearMap.ker Λ :=
    h_diff ▸ (hf.comp (· - f x₀)).integral_apply_mem (.of_forall fun x ↦ by simp [hv])
  rw [← sub_add_cancel (fun z ↦ ∫ x, f x z ∂μ) (f x₀), map_add, LinearMap.mem_ker.1 h_ker,
    zero_add, hv]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Integrals of linear functions of a locally constant map.** A locally constant map `φ` to a
real vector space takes finitely many values on a compact set `D`, so there is a vector `v`, the
integral of `φ` over `D`, with `∫ x in D, L (φ x) = L v` for every linear map `L` to a Banach space.
No topology on the vector space is needed. -/
theorem exists_forall_setIntegral_apply_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {φ : X → V}
    (hφ : IsLocallyConstant φ) {D : Set X} (hD : IsCompact D) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] :
    ∃ v : V, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (L : V →ₗ[ℝ] E), ∫ x in D, L (φ x) ∂μ = L v := by
  classical
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hD.measure_lt_top⟩
  have hfin := hφ.finite_image_of_isCompact hD
  -- The simple function that agrees with `φ` where the value of `φ` is attained on `D`.
  let c (w : V) : V := if w ∈ φ '' D then w else 0
  let S : SimpleFunc X V := .mk (c ∘ φ) (fun w ↦ ((hφ.comp c).isOpen_fiber w).measurableSet) <|
    (hfin.insert 0).subset <| range_subset_iff.2 fun x ↦ by
      simp only [Function.comp_apply, c]
      split_ifs with h
      · exact mem_insert_of_mem _ h
      · exact mem_insert _ _
  have hSφ (x : X) : S x = c (φ x) := congrFun (SimpleFunc.coe_mk (c ∘ φ) _ _) x
  have hS : ∀ᵐ x ∂μ.restrict D, S x = φ x := by
    have hm : MeasurableSet {x | S x = φ x} := by
      simpa only [hSφ, preimage_ofPred_eq] using (hφ {w | c w = w}).measurableSet
    refine (ae_restrict_iff hm).2 (.of_forall fun x hx ↦ ?_)
    rw [hSφ]
    exact ite_eq_left (mem_image_of_mem φ hx)
  refine ⟨∑ b ∈ S.range, (μ.restrict D).real (S ⁻¹' {b}) • b, fun {E} _ _ _ L ↦ ?_⟩
  rw [integral_congr_ae (hS.mono fun x hx ↦ congrArg L hx.symm), S.integral_comp_eq_sum L, map_sum]
  simp only [map_smul]

end IsLocallyConstant

namespace LocallyConstant

/-- A locally constant function with compact support and values in a normed group is integrable for
every measure that is finite on compact sets. -/
theorem compactlySupported.integrable {R X E : Type*} [Semiring R]
    [NormedAddCommGroup E] [Module R E] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (m : Measure X) [IsFiniteMeasureOnCompacts m]
    (f : compactlySupported R X E) : Integrable (f : LocallyConstant X E) m :=
  (f : LocallyConstant X E).continuous.integrable_of_hasCompactSupport
    (mem_compactlySupported.1 f.property)

/-- The convolution integrand `y ↦ f₁ y * f₂ (y⁻¹ * x)` of two locally constant functions with
compact support and values in a normed ring is integrable for every measure that is finite on
compact sets. -/
theorem compactlySupported.integrable_mul_inv_mul {R G : Type*} [NormedRing R] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (m : Measure G) [IsFiniteMeasureOnCompacts m] (f₁ f₂ : compactlySupported R G R) (x : G) :
    Integrable (fun y ↦ (f₁ : LocallyConstant G R) y * (f₂ : LocallyConstant G R) (y⁻¹ * x)) m :=
  ((f₁ : LocallyConstant G R).continuous.mul ((f₂ : LocallyConstant G R).continuous.comp
    (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      (mem_compactlySupported.1 f₁.property).mul_right

variable {R X E : Type*} [Semiring R] [TopologicalSpace X] [LocallyCompactSpace X]
  [ZeroDimensionalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] [Module R E]

variable (R E) in
/-- On a locally compact, zero-dimensional Hausdorff space, a nonempty open set `U` supports a
locally constant function with compact support whose integral is nonzero, for a measure that is
positive on nonempty open sets and finite on compact sets. -/
theorem exists_mem_compactlySupportedIn_integral_ne_zero (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ Ψ ∈ compactlySupportedIn R E U, ∫ x, Ψ x ∂μ ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- `U` contains a compact open neighbourhood `K` of `x₀`.
  have := PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace (X := X)
  obtain ⟨_, ⟨K, rfl⟩, hx₀K, hKU⟩ :=
    CompactOpens.isTopologicalBasis_range_coe.mem_nhds_iff.1 (hU.mem_nhds hx₀)
  refine ⟨compactOpenIndicator K v, compactOpenIndicator_mem_compactlySupportedIn hKU v, ?_⟩
  -- The integral is `μ(K) • v`, and `μ(K)` is positive and finite.
  rw [coe_compactOpenIndicator, integral_indicator K.isOpen.measurableSet, setIntegral_const,
    smul_ne_zero_iff]
  exact ⟨(ENNReal.toReal_pos (K.isOpen.measure_pos μ ⟨x₀, hx₀K⟩).ne'
    K.isCompact.measure_ne_top).ne', hv⟩

end LocallyConstant
