/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Localization.Trace
public import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Time-frequency concentration

Compressing the indicator of a phase-space region to the range of the STFT
measures the portion of a signal's energy in that region for a unit window.
Finite volume gives a trace-class operator and an orthonormal eigenbasis,
including the kernel.

See Abreu–Gröchenig–Romero, *Harmonic analysis in phase space and finite
Weyl-Heisenberg ensembles*, §2.5 and (3.1)–(3.2), pp. 16–18. Here the spectral
decomposition only needs a measurable region of finite volume.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped InnerProductSpace ComplexConjugate ENNReal ComplexOrder

namespace TauCeti.TimeFrequencyAnalysis

open OperatorIdealFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

variable {Ω : Set (E × E)}

/-- Localization on a measurable region with the same window for analysis and synthesis. -/
def concentration (g : H) (hΩ : MeasurableSet Ω) : H →L[ℂ] H :=
  localization g g (linftyIndicator volume ℂ Ω hΩ)

theorem concentration_def (g : H) (hΩ : MeasurableSet Ω) :
    concentration g hΩ = localization g g (linftyIndicator volume ℂ Ω hΩ) := (rfl)

/-- Compression of indicator multiplication by the STFT, an isometry for a unit window. -/
theorem concentration_eq_compression (g : H) (hΩ : MeasurableSet Ω) :
    concentration g hΩ =
      (analysis g).adjoint ∘L Lp.indicatorMultiplication ℂ 2 hΩ ∘L analysis g := by
  rw [concentration_def, localization_def, Lp.multiplicationOperator_linftyIndicator]

theorem concentration_apply (g : H) (hΩ : MeasurableSet Ω) (f : H) :
    concentration g hΩ f =
      (analysis g).adjoint (Lp.indicatorMultiplication ℂ 2 hΩ (analysis g f)) := by
  rw [concentration_eq_compression, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- The quadratic form equals the STFT energy in the region. -/
theorem inner_concentration (g : H) (hΩ : MeasurableSet Ω) (f : H) :
    ⟪f, concentration g hΩ f⟫_ℂ = ↑(∫ z in Ω, ‖stft g f z‖ ^ 2) := by
  rw [concentration_def, isLocalization_iff.mp (isLocalization_localization _ _ _)]
  simp_rw [mul_assoc, integral_linftyIndicator_mul, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, integral_complex_ofReal]

/-- Concentration is positive for every window and measurable region. -/
theorem concentration_nonneg (g : H) (hΩ : MeasurableSet Ω) : 0 ≤ concentration g hΩ := by
  rw [concentration_def]
  exact ((isLocalization_localization _ _ _).isPositive
    ((Lp.coeFn_nonneg _).mpr (linftyIndicator_nonneg hΩ))).nonneg

/-- Concentration with a common analysis and synthesis window is self-adjoint. -/
@[simp] theorem adjoint_concentration (g : H) (hΩ : MeasurableSet Ω) :
    (concentration g hΩ).adjoint = concentration g hΩ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (concentration_nonneg g hΩ)).isSelfAdjoint.adjoint_eq

@[simp] theorem concentration_of_measure_zero (g : H) (hΩ : MeasurableSet Ω)
    (h : volume Ω = 0) : concentration g hΩ = 0 := by
  rw [concentration_def, linftyIndicator_of_measure_eq_zero hΩ h, localization_zero_mask]

@[simp] theorem concentration_zero (hΩ : MeasurableSet Ω) :
    concentration 0 hΩ = 0 := by simp [concentration_def]

@[simp] theorem concentration_univ (g : H) :
    concentration g (MeasurableSet.univ : MeasurableSet (Set.univ : Set (E × E))) =
      ⟪g, g⟫_ℂ • (1 : H →L[ℂ] H) := by
  rw [concentration_def, linftyIndicator_univ, localization_one]

/-- The two complementary masks recover the full energy operator. -/
theorem concentration_add_compl (g : H) (hΩ : MeasurableSet Ω) :
    concentration g hΩ + concentration g hΩ.compl = ⟪g, g⟫_ℂ • (1 : H →L[ℂ] H) := by
  rw [concentration_def, concentration_def, ← localization_add_mask,
    ← linftyIndicator_union hΩ hΩ.compl disjoint_compl_right]
  simp

variable {g : Lp ℂ 2 (volume : Measure E)}

theorem concentration_compl (hg : ‖g‖ = 1) (hΩ : MeasurableSet Ω) :
    concentration g hΩ.compl = 1 - concentration g hΩ := by
  rw [eq_sub_iff_add_eq', concentration_add_compl]
  simp [inner_self_eq_norm_sq_to_K, hg]

/-- For any window, concentration is bounded above by `‖g‖² • 1` in the Loewner order. -/
theorem concentration_le_norm_sq_smul_one (g : H) (hΩ : MeasurableSet Ω) :
    concentration g hΩ ≤ ((‖g‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have h := le_add_of_nonneg_right (a := concentration g hΩ) (concentration_nonneg g hΩ.compl)
  simpa [concentration_add_compl, inner_self_eq_norm_sq_to_K] using h

/-- For a window of norm at most one, concentration on any measurable region is a contraction. -/
theorem concentration_le_one (hg : ‖g‖ ≤ 1) (hΩ : MeasurableSet Ω) :
    concentration g hΩ ≤ 1 :=
  ContinuousLinearMap.le_def.mpr (ContinuousLinearMap.IsPositive.one_sub_of_le_smul_one
    ((sq_le_one_iff₀ (norm_nonneg _)).mpr hg) (concentration_le_norm_sq_smul_one g hΩ))

/-- On a finite-volume region the mask also gives a trace-norm integral. -/
theorem concentration_eq_localizationL1 (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    concentration g hΩ =
      (localizationL1 g g (indicatorConstLp 1 hΩ hfin (1 : ℂ))).toContinuousLinearMap := by
  rw [concentration_def]
  exact (localizationL1_eq_localization g g _ _
    (indicatorConstLp_coeFn.trans (coeFn_linftyIndicator hΩ).symm)).symm

/-- On a measurable region of finite volume, concentration is trace class for any window. -/
theorem concentration_mem_traceClass (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    concentration g hΩ ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rw [concentration_eq_localizationL1 g hΩ hfin]
  exact OperatorGauge.Carrier.mem_finiteSubmodule _

/-- Concentration on a measurable region of finite volume is compact for any window. -/
theorem isCompactOperator_concentration (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    IsCompactOperator (concentration g hΩ) :=
  ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
    ((mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top _).mp
      (concentration_mem_traceClass g hΩ hfin))

/-- The trace is the volume weighted by the squared window norm. -/
theorem trace_concentration (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    (concentration g hΩ).trace = ⟪g, g⟫_ℂ * volume.real Ω := by
  rw [concentration_eq_localizationL1 g hΩ hfin, trace_localizationL1,
    integral_indicatorConstLp]
  simp

theorem trace_concentration_of_norm_eq_one (hg : ‖g‖ = 1) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) : (concentration g hΩ).trace = ↑(volume.real Ω) := by
  simp [trace_concentration g hΩ hfin, inner_self_eq_norm_sq_to_K, hg]

/-- An eigenvalue at a unit vector is exactly the STFT energy in the region. -/
theorem eq_setIntegral_of_concentration_eq_smul (hΩ : MeasurableSet Ω)
    {f : H} (hf : ‖f‖ = 1) {c : ℂ} (he : concentration g hΩ f = c • f) :
    c = ↑(∫ z in Ω, ‖stft g f z‖ ^ 2) := by
  rw [← inner_concentration g hΩ, he, inner_smul_right]
  simp [inner_self_eq_norm_sq_to_K, hf]

/-- A full Hilbert basis of eigenvectors, with real eigenvalues indexed with multiplicity.
Vectors in the kernel are included. -/
theorem exists_hilbertBasis_concentration (g : H) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (μ : s → ℝ),
      ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i := by
  obtain ⟨s, b, ν, hb, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (isCompactOperator_concentration g hΩ hfin)
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (concentration_nonneg g hΩ)).isSymmetric
  refine ⟨s, b, fun i ↦ ∫ z in Ω, ‖stft g (b i) z‖ ^ 2, fun i ↦ ?_⟩
  have hi : concentration g hΩ (b i) = ν i • b i := by
    rw [hb]
    exact Module.End.mem_eigenspace_iff.mp (hev i).1
  rw [← eq_setIntegral_of_concentration_eq_smul hΩ (b.orthonormal.norm_eq_one i) hi]
  exact hi

variable {ι : Type*} {b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure E))} {μ : ι → ℝ}

/-- For a unit window, the eigenvalues along any Hilbert eigenbasis, counted with
multiplicity, sum to the volume of the region. -/
theorem hasSum_concentration_eigenvalues (hg : ‖g‖ = 1) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞)
    (he : ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i) :
    HasSum μ (volume.real Ω) := by
  simpa [trace_concentration_of_norm_eq_one hg hΩ hfin] using
    ContinuousLinearMap.hasSum_eigenvalues_re_trace b
      (concentration_mem_traceClass g hΩ hfin) he

/-- For a window of norm at most one, every real eigenvalue lies in `[0, 1]`. -/
theorem concentration_eigenvalue_mem_Icc (hg : ‖g‖ ≤ 1) (hΩ : MeasurableSet Ω)
    {f : H} (hf : f ≠ 0) {a : ℝ} (he : concentration g hΩ f = (a : ℂ) • f) :
    a ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp (concentration_nonneg g hΩ)
  have hc := ContinuousLinearMap.le_def.mp (concentration_le_one hg hΩ)
  constructor
  · exact eigenvalue_nonneg_of_nonneg
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hf⟩)
      hp.re_inner_nonneg_right
  · apply sub_nonneg.mp
    have hc' : (1 - concentration g hΩ) f = ((1 - a : ℝ) : ℂ) • f := by
      simp [he, sub_smul]
    exact eigenvalue_nonneg_of_nonneg
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hc', hf⟩)
      hc.re_inner_nonneg_right

/-- The operator norm also admits a bound by the volume times the squared window norm. -/
theorem norm_concentration_le_volume_mul (g : H) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) : ‖concentration g hΩ‖ ≤ volume.real Ω * ‖g‖ ^ 2 := by
  rw [concentration_eq_localizationL1 g hΩ hfin]
  refine (OperatorGauge.Carrier.norm_toContinuousLinearMap_le _).trans ?_
  refine (norm_localizationL1_le _ _ _).trans ?_
  simp [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, sq, mul_assoc]

/-- For a window of norm at most one and a measurable region of finite volume,
each real eigenvalue is at most `min 1 (volume.real Ω)`. -/
theorem concentration_eigenvalue_le_min (hg : ‖g‖ ≤ 1) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) {f : H} (hf : f ≠ 0) {a : ℝ}
    (he : concentration g hΩ f = (a : ℂ) • f) :
    a ≤ min 1 (volume.real Ω) := by
  obtain ⟨ha, ha'⟩ := concentration_eigenvalue_mem_Icc hg hΩ hf he
  refine le_min ha' (le_trans ?_ ((norm_concentration_le_volume_mul g hΩ hfin).trans ?_))
  · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hf)).mp
    simpa [he, -Complex.coe_smul, norm_smul, abs_of_nonneg ha] using
      (concentration g hΩ).le_opNorm f
  · exact mul_le_of_le_one_right measureReal_nonneg ((sq_le_one_iff₀ (norm_nonneg _)).mpr hg)

end TauCeti.TimeFrequencyAnalysis
