/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Berezin
public import TauCeti.Analysis.Fourier.STFT.Concentration
import TauCeti.Topology.Algebra.InfiniteSum.Threshold
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Trace defect and transition eigenvalues

For a unit window, `re_trace_concentration_sub_sq` identifies the real part of
the trace of `T - T²` with the STFT energy crossing from a region to its complement.
By `hasSum_re_trace_concentration_sub_sq`, each eigenvalue `a` contributes `a * (1 - a)`.
Thus `finite_and_ncard_le_re_trace_concentration_sub_sq_div` bounds the number of
eigenvalues in `[δ, 1 - δ]`, counted with multiplicity. The theorem
`concentration_defect` gives all three conclusions for the same eigenbasis.

The same defect bounds the difference between the volume and the number of eigenvalues
above a threshold in `(0, 1)`. The count can include any subset of the ties.

Compare Abreu–Gröchenig–Romero, *On accumulated spectrograms*, Lemma 2.1,
(21)–(22), p. 9, for the two traces on compact regions. We only require
measurability and finite volume.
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

/-- The trace pairing with the concentration operator integrates the Berezin transform
over the region. -/
theorem trace_comp_concentration (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    (T : H →L[ℂ] H) :
    (T ∘L concentration g hΩ).trace = ∫ z in Ω, berezin g T z := by
  rw [concentration_eq_localizationL1 g hΩ hfin, trace_comp_localizationL1]
  simpa only [smul_eq_mul, berezin_apply] using
    integral_indicatorConstLp_one_smul (𝕜 := ℂ) (p := 1) (f := ⇑(berezin g T)) hΩ hfin

/-- The second trace is the integral of the Berezin transform of the operator itself. -/
theorem trace_concentration_sq (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    (concentration g hΩ ^ 2).trace = ∫ z in Ω, berezin g (concentration g hΩ) z := by
  rw [sq, ContinuousLinearMap.mul_def, trace_comp_concentration g hΩ hfin]

/-- The Berezin transform of a region mask measures the STFT energy of a shifted window. -/
theorem berezin_concentration (u g : H) (hΩ : MeasurableSet Ω) (z : E × E) :
    berezin u (concentration g hΩ) z = ↑(∫ w in Ω, ‖stft g u (w - z)‖ ^ 2) := by
  rw [berezin_apply, inner_concentration]
  simp [stft_shift]

variable {g : Lp ℂ 2 (volume : Measure E)}

/-- The trace defect is precisely the energy leaking across the boundary of the region. -/
theorem re_trace_concentration_sub_sq (hg : ‖g‖ = 1) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) :
    (concentration g hΩ - concentration g hΩ ^ 2).trace.re =
      ∫ z in Ω, ∫ w in Ωᶜ, ‖stft g g (w - z)‖ ^ 2 := by
  rw [sq]
  have he : concentration g hΩ - concentration g hΩ * concentration g hΩ =
      concentration g hΩ.compl ∘L concentration g hΩ := by
    rw [concentration_compl hg hΩ, ← ContinuousLinearMap.mul_def, sub_mul, one_mul]
  rw [he, trace_comp_concentration g hΩ hfin]
  simp_rw [berezin_concentration, integral_complex_ofReal, Complex.ofReal_re]

variable {ι : Type*} {b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure E))} {μ : ι → ℝ}

/-- The trace defect as a sum over any full Hilbert eigenbasis. -/
theorem hasSum_re_trace_concentration_sub_sq (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    (he : ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i) :
    HasSum (fun i ↦ μ i * (1 - μ i)) (concentration g hΩ - concentration g hΩ ^ 2).trace.re := by
  have ht := concentration_mem_traceClass g hΩ hfin
  rw [sq]
  have hi (i : ι) :
      (concentration g hΩ - concentration g hΩ * concentration g hΩ) (b i) =
        ((μ i * (1 - μ i) : ℝ) : ℂ) • b i := by
    simp [ContinuousLinearMap.mul_def, he, -Complex.coe_smul, mul_smul, mul_sub, sub_smul]
  exact ContinuousLinearMap.hasSum_eigenvalues_re_trace b
    (Submodule.sub_mem _ ht (mul_left_mem_finiteSubmodule (concentration g hΩ) ht)) hi

/-- Count transition eigenvalues by basis index, so repeated eigenvalues count
with multiplicity. For `δ = 1/2` this bounds the multiplicity of `1/2` by four
times the trace defect. -/
theorem finite_and_ncard_le_re_trace_concentration_sub_sq_div (hg : ‖g‖ ≤ 1)
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    (he : ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    {i | μ i ∈ Set.Icc δ (1 - δ)}.Finite ∧
      ({i | μ i ∈ Set.Icc δ (1 - δ)}.ncard : ℝ) ≤
        (concentration g hΩ - concentration g hΩ ^ 2).trace.re / (δ * (1 - δ)) := by
  have hc := mul_pos hδ (sub_pos.mpr hδ')
  rw [le_div_iff₀ hc, ← nsmul_eq_mul]
  apply (hasSum_re_trace_concentration_sub_sq hΩ hfin he).finite_and_ncard_nsmul_le hc
  · rintro i ⟨hl, hu⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  · intro i _
    obtain ⟨hl, hu⟩ := concentration_eigenvalue_mem_Icc hg hΩ (b.orthonormal.ne_zero i) (he i)
    exact mul_nonneg hl (sub_nonneg.mpr hu)

/-- For a unit window on a finite-volume region, the trace defect is both the sum of
`μ i * (1 - μ i)` over a Hilbert eigenbasis and the STFT energy crossing into the complement.
For `0 < δ < 1`, the number of basis indices with eigenvalue in `[δ, 1 - δ]` is at most
the defect divided by `δ * (1 - δ)`. -/
theorem concentration_defect (hg : ‖g‖ = 1) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    (he : ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i) :
    let D := (concentration g hΩ - concentration g hΩ ^ 2).trace.re
    HasSum (fun i ↦ μ i * (1 - μ i)) D ∧
      D = (∫ z in Ω, ∫ w in Ωᶜ, ‖stft g g (w - z)‖ ^ 2) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        {i | μ i ∈ Set.Icc δ (1 - δ)}.Finite ∧
          ({i | μ i ∈ Set.Icc δ (1 - δ)}.ncard : ℝ) ≤ D / (δ * (1 - δ)) :=
  ⟨hasSum_re_trace_concentration_sub_sq hΩ hfin he, re_trace_concentration_sub_sq hg hΩ hfin,
    fun _ ↦ finite_and_ncard_le_re_trace_concentration_sub_sq_div hg.le hΩ hfin he⟩

/-- For any choice among eigenvectors tied at the threshold, the count differs from
the volume by at most the trace defect divided by the distance to the nearer endpoint.
Compare Abreu–Gröchenig–Romero, *On accumulated spectrograms*, Lemma 3.3, p. 12,
for the strict count on compact regions with `t = 1 - δ`. -/
theorem finite_and_abs_ncard_sub_volume_le_of_concentration (hg : ‖g‖ = 1)
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    (he : ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {s : Set ι}
    (hin : ∀ i ∈ s, t ≤ μ i) (hout : ∀ i ∉ s, μ i ≤ t) :
    s.Finite ∧ |(s.ncard : ℝ) - volume.real Ω| ≤
      (concentration g hΩ - concentration g hΩ ^ 2).trace.re / min t (1 - t) :=
  (hasSum_concentration_eigenvalues hg hΩ hfin he).finite_and_abs_ncard_sub_le_of_threshold
    (hasSum_re_trace_concentration_sub_sq hΩ hfin he)
    (fun i ↦ concentration_eigenvalue_mem_Icc hg.le hΩ (b.orthonormal.ne_zero i) (he i))
    ht hin hout

/-- Strict superlevel count for a concentration operator, with multiplicities. -/
theorem finite_and_abs_ncard_lt_sub_volume_le_of_concentration (hg : ‖g‖ = 1)
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    (he : ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    {i | t < μ i}.Finite ∧ |({i | t < μ i}.ncard : ℝ) - volume.real Ω| ≤
      (concentration g hΩ - concentration g hΩ ^ 2).trace.re / min t (1 - t) :=
  finite_and_abs_ncard_sub_volume_le_of_concentration hg hΩ hfin he ht
    (fun _ hi ↦ le_of_lt hi) (fun _ hi ↦ le_of_not_gt hi)

/-- Inclusive superlevel count for a concentration operator, with multiplicities. -/
theorem finite_and_abs_ncard_le_sub_volume_le_of_concentration (hg : ‖g‖ = 1)
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    (he : ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    {i | t ≤ μ i}.Finite ∧ |({i | t ≤ μ i}.ncard : ℝ) - volume.real Ω| ≤
      (concentration g hΩ - concentration g hΩ ^ 2).trace.re / min t (1 - t) :=
  finite_and_abs_ncard_sub_volume_le_of_concentration hg hΩ hfin he ht
    (fun _ hi ↦ hi) (fun _ hi ↦ le_of_not_ge hi)

end TauCeti.TimeFrequencyAnalysis
