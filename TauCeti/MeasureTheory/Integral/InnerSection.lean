/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic
public import TauCeti.Topology.VectorBundle.CompactlySupportedSection
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.Support

/-!
# Integrals of fibre inner products of sections

For a family of real inner product spaces `E x` over a measure space `B` and sections
`η X : ∀ x, E x`, this file bounds the integral of the fibre inner product `x ↦ ⟪η x, X x⟫`.
Against a section `η` of norm at most one almost everywhere, the inner product with a section `X`
of norm at most one is at most one in absolute value almost everywhere
(`TauCeti.ae_abs_inner_le_one`), and the integral is at most `∫ ‖X‖ dμ` for every section `X`
(`TauCeti.eNorm_integral_inner_le_lintegral_eNorm`); if `‖η‖ ≤ Λ` almost everywhere, it is at most
`Λ ∫ ‖X‖ dμ` (`TauCeti.eNorm_integral_inner_le_mul_lintegral_eNorm`). When `X` has norm at most one
and is supported in a set `W`, the integral is an integral over `W`
(`TauCeti.setIntegral_inner_eq_integral_of_tsupport_norm_subset`) and is bounded by the measure of
`W` (`TauCeti.eNorm_integral_inner_le_measure`). So a linear functional on compactly supported
continuous sections of a vector bundle that is represented by such an `η` and a measure finite on
compact sets is bounded on the sections of norm at most one supported in a compact set
(`TauCeti.exists_le_of_apply_eq_integral_inner_section`).

For a vector bundle with continuous fibre norm, against a measure finite on compact sets and an
a.e.-strongly measurable section of bounded norm, the fibre inner product with a compactly supported
continuous section is integrable (`TauCeti.integrable_inner_compactlySupportedSections`; for a
section given as a function, `TauCeti.AEStronglyMeasurableSection.integrable_inner`). Its integral
is the linear functional `TauCeti.integralInnerSectionₗ` on these sections.
-/

public section

open Bundle MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {B : Type*} [MeasurableSpace B] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {μ : Measure B} {η X : ∀ x, E x}

/-- Against a section of norm at most one almost everywhere, the fibre inner product with a
section of norm at most one is at most one in absolute value almost everywhere. -/
theorem ae_abs_inner_le_one (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ 1) (hX : ∀ x, ‖X x‖ ≤ 1) :
    ∀ᵐ x ∂μ, |⟪η x, X x⟫| ≤ 1 :=
  hη.mono fun x hx ↦ (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hx (hX x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- Against a section of norm at most `Λ` almost everywhere, the integral of the fibre inner
product with a section `X` is at most `Λ` times the integral of `‖X‖`. -/
theorem eNorm_integral_inner_le_mul_lintegral_eNorm {Λ : ℝ≥0} (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ Λ)
    (X : ∀ x, E x) : ‖∫ x, ⟪η x, X x⟫ ∂μ‖ₑ ≤ Λ * ∫⁻ x, ‖X x‖ₑ ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae (hη.mono fun x hx ↦ ?_))
  grw [eNorm_inner_le_eNorm, eNorm_le_coe.2 (by exact_mod_cast hx)]

/-- Against a section of norm at most one almost everywhere, the integral of the fibre inner
product with a section `X` is at most the integral of `‖X‖`. -/
theorem eNorm_integral_inner_le_lintegral_eNorm (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ 1) (X : ∀ x, E x) :
    ‖∫ x, ⟪η x, X x⟫ ∂μ‖ₑ ≤ ∫⁻ x, ‖X x‖ₑ ∂μ := by
  simpa using eNorm_integral_inner_le_mul_lintegral_eNorm (Λ := 1) (by simpa using hη) X

variable [TopologicalSpace B]

/-- The integral of the fibre inner product with a section supported in `S` is the integral over
`S`. -/
theorem setIntegral_inner_eq_integral_of_tsupport_norm_subset {S : Set B}
    (hX : tsupport (fun x ↦ ‖X x‖) ⊆ S) :
    ∫ x in S, ⟪η x, X x⟫ ∂μ = ∫ x, ⟪η x, X x⟫ ∂μ :=
  setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun x hx ↦ by
    rw [eq_zero_of_notMem_tsupport_norm fun h ↦ hx (hX h), inner_zero_right])

/-- Against a section of norm at most one almost everywhere, the integral of the fibre inner
product with a section of norm at most one supported in `W` is at most the measure of `W`. -/
theorem eNorm_integral_inner_le_measure (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ 1) (hX : ∀ x, ‖X x‖ ≤ 1)
    {W : Set B} (hXW : tsupport (fun x ↦ ‖X x‖) ⊆ W) :
    ‖∫ x, ⟪η x, X x⟫ ∂μ‖ₑ ≤ μ W := by
  rw [← setIntegral_inner_eq_integral_of_tsupport_norm_subset hXW, ← setLIntegral_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_of_ae (ae_abs_inner_le_one hη hX)] with x hx
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A functional represented by a measure finite on compact sets and a section of norm at most one
almost everywhere is bounded on the sections of norm at most one supported in each compact set. -/
theorem exists_le_of_apply_eq_integral_inner_section [IsFiniteMeasureOnCompacts μ]
    {L : compactlySupportedSections F E →ₗ[ℝ] ℝ} (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ 1)
    (h : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    (K : Set B) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C := by
  refine ⟨μ.real K, fun X hXK hX ↦ ?_⟩
  rw [h X]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_mono hK.measure_lt_top.ne (eNorm_integral_inner_le_measure hη hX hXK)

variable [ContinuousFiberNorm F E] [OpensMeasurableSpace B] [SecondCountableTopology B]
  [IsFiniteMeasureOnCompacts μ]

/-- Against a measure finite on compact sets and an a.e.-strongly measurable section of norm at most
`C` almost everywhere, the fibre inner product with a compactly supported continuous section is
integrable, when the fibre norm is continuous on the total space. -/
theorem integrable_inner_compactlySupportedSections
    (hηm : AEStronglyMeasurableSection ℝ F μ η) {C : ℝ} (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ C)
    (X : compactlySupportedSections F E) :
    Integrable (fun x ↦ ⟪η x, (X : ∀ x, E x) x⟫) μ := by
  have hXc := continuous_of_mem_compactlySupportedSections X.property
  refine Integrable.mono' ((hXc.norm_bundle_of_continuousFiberNorm.integrable_of_hasCompactSupport
    (hasCompactSupport_of_mem_compactlySupportedSections X.property)).const_mul C)
    (hηm.aestronglyMeasurable_inner (.of_continuous hXc)) ?_
  filter_upwards [hη] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Against a measure finite on compact sets and an a.e.-strongly measurable section of norm at most
`C` almost everywhere, the fibre inner product with a continuous section `X` is integrable, if the
closure of the nonzero locus of `X` is compact. This is
`TauCeti.integrable_inner_compactlySupportedSections` for a section that is not bundled. -/
theorem AEStronglyMeasurableSection.integrable_inner (hηm : AEStronglyMeasurableSection ℝ F μ η)
    {C : ℝ} (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ C) (hX : Continuous fun x ↦ TotalSpace.mk' F x (X x))
    (hXc : IsCompact (closure {x | X x ≠ 0})) : Integrable (fun x ↦ ⟪η x, X x⟫) μ :=
  integrable_inner_compactlySupportedSections hηm hη ⟨X, mem_compactlySupportedSections_iff.2
    ⟨hX, hasCompactSupport_def.2 (by simpa only [Function.support, norm_ne_zero_iff] using hXc)⟩⟩

/-- The linear functional `X ↦ ∫ ⟪η, X⟫ dμ` on the compactly supported continuous sections, for a
measure `μ` finite on compact sets and an a.e.-strongly measurable section `η` of norm at most `C`
almost everywhere. -/
noncomputable def integralInnerSectionₗ (hηm : AEStronglyMeasurableSection ℝ F μ η) {C : ℝ}
    (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ C) : compactlySupportedSections F E →ₗ[ℝ] ℝ where
  toFun X := ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ
  map_add' X Y := by
    simp only [Submodule.coe_add, Pi.add_apply, inner_add_right,
      integral_add (integrable_inner_compactlySupportedSections hηm hη X)
        (integrable_inner_compactlySupportedSections hηm hη Y)]
  map_smul' c X := by
    simp only [Submodule.coe_smul, Pi.smul_apply, real_inner_smul_right, integral_const_mul,
      RingHom.id_apply, smul_eq_mul]

@[simp]
theorem integralInnerSectionₗ_apply (hηm : AEStronglyMeasurableSection ℝ F μ η) {C : ℝ}
    (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ C) (X : compactlySupportedSections F E) :
    integralInnerSectionₗ hηm hη X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ :=
  (rfl)

end TauCeti
