/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Berezin
public import TauCeti.Analysis.Fourier.STFT.Concentration
import TauCeti.Analysis.Fourier.STFT.Ambiguity
import TauCeti.Topology.Algebra.InfiniteSum.Order
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trace defect and transition eigenvalues

For a unit window, `re_trace_concentration_sub_sq` identifies the real part of
the trace of `T - T²` with the `leakage`, the STFT energy crossing from a region to its
complement.
By `hasSum_re_trace_concentration_sub_sq`, each eigenvalue `a` contributes `a * (1 - a)`.
Thus `finite_and_ncard_le_re_trace_concentration_sub_sq_div` bounds the number of
eigenvalues in `[δ, 1 - δ]`, counted with multiplicity, and
`finite_and_abs_ncard_sub_volume_real_le_leakage_div` compares the number of eigenvalues above a
threshold `t ∈ (0, 1)` with the volume, with error at most the defect over `min t (1 - t)`.
The theorem `concentration_defect` gives the first three conclusions for the same eigenbasis.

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

/-- The leakage `∫_Ω ∫_{Ωᶜ} |V_g g(w - z)|² dw dz` of a window `g` across the boundary of a
region `Ω` of phase space: the energy of the self-coefficient of `g`, centered at points of `Ω`,
that lies in the complement of `Ω`. It is defined for every window and every set; for a unit
window and a measurable region of finite volume it is the trace defect of the concentration
operator (`re_trace_concentration_sub_sq`). -/
def leakage (g : H) (Ω : Set (E × E)) : ℝ :=
  ∫ z in Ω, ∫ w in Ωᶜ, ‖stft g g (w - z)‖ ^ 2

theorem leakage_def (g : H) (Ω : Set (E × E)) :
    leakage g Ω = ∫ z in Ω, ∫ w in Ωᶜ, ‖stft g g (w - z)‖ ^ 2 := (rfl)

theorem leakage_nonneg (g : H) (Ω : Set (E × E)) : 0 ≤ leakage g Ω := by
  rw [leakage_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity

/-- The zero window has no leakage. -/
@[simp] theorem leakage_zero (Ω : Set (E × E)) : leakage (0 : H) Ω = 0 := by
  simp [leakage_def]

/-- No energy leaks out of a null region. -/
@[simp] theorem leakage_of_measure_zero (g : H) (hΩ : volume Ω = 0) : leakage g Ω = 0 := by
  rw [leakage_def, setIntegral_measure_zero _ hΩ]

/-- No energy leaks out of the whole phase space, whose complement is empty. -/
@[simp] theorem leakage_univ (g : H) : leakage g Set.univ = 0 := by
  simp [leakage_def]

/-- Scaling the window by `c` scales the leakage by `‖c‖ ^ 4`. -/
@[simp] theorem leakage_smul (c : ℂ) (g : H) (Ω : Set (E × E)) :
    leakage (c • g) Ω = ‖c‖ ^ 4 * leakage g Ω := by
  rw [leakage_def, leakage_def, ← integral_const_mul]
  congr 1 with z
  rw [← integral_const_mul]
  congr 1 with w
  simp only [stft_smul_left, stft_smul_right, norm_mul, Complex.norm_conj]
  ring

/-- The leakage as an iterated lower Lebesgue integral. Its value is `0` when that integral is
infinite. -/
private theorem leakage_eq_toReal_lintegral (g : H) (Ω : Set (E × E)) :
    leakage g Ω =
      (∫⁻ z in Ω, ∫⁻ w in Ωᶜ, ENNReal.ofReal (‖stft g g (w - z)‖ ^ 2)).toReal := by
  have hm : Measurable fun p : (E × E) × (E × E) ↦ ‖stft g g (p.2 - p.1)‖ ^ 2 :=
    (((continuous_stft g g).comp (continuous_snd.sub continuous_fst)).norm.pow 2).measurable
  rw [leakage_def, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun z ↦ ofReal_integral_eq_lintegral_ofReal
    ((integrable_norm_stft_sq g g).comp_sub_right z).restrict (.of_forall fun _ ↦ by positivity)

/-- A region and its complement have the same leakage. -/
@[simp] theorem leakage_compl (g : H) (Ω : Set (E × E)) : leakage g Ωᶜ = leakage g Ω := by
  have hm : Measurable fun p : (E × E) × (E × E) ↦ ENNReal.ofReal (‖stft g g (p.2 - p.1)‖ ^ 2) :=
    (((continuous_stft g g).comp
      (continuous_snd.sub continuous_fst)).norm.pow 2).measurable.ennreal_ofReal
  rw [leakage_eq_toReal_lintegral, leakage_eq_toReal_lintegral, compl_compl,
    lintegral_lintegral_swap hm.aemeasurable]
  congr 1
  refine lintegral_congr fun z ↦ lintegral_congr fun w ↦ ?_
  rw [← norm_stft_neg g g (w - z), neg_sub]

variable {g : Lp ℂ 2 (volume : Measure E)}

/-- The trace defect is precisely the energy leaking across the boundary of the region. -/
theorem re_trace_concentration_sub_sq (hg : ‖g‖ = 1) (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ∞) :
    (concentration g hΩ - concentration g hΩ ^ 2).trace.re = leakage g Ω := by
  rw [leakage_def, sq]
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

/-- Counting by the trace defect. Let `g` be a unit window, `Ω` a measurable region of finite
volume and `0 < t < 1`. Every set `s` of basis indices lying between the superlevel sets
`{i | t < μ i}` and `{i | t ≤ μ i}` of the eigenvalues is finite, and its cardinality differs from
the volume of `Ω` by at most the leakage divided by `min t (1 - t)`. Both superlevel counts,
with multiplicity, are instances. Compare Abreu–Gröchenig–Romero, *On accumulated
spectrograms*, Lemma 3.3. -/
theorem finite_and_abs_ncard_sub_volume_real_le_leakage_div (hg : ‖g‖ = 1)
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    (he : ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    {s : Set ι} (hs : ∀ i ∈ s, t ≤ μ i) (hs' : ∀ i ∉ s, μ i ≤ t) :
    s.Finite ∧ |(s.ncard : ℝ) - volume.real Ω| ≤ leakage g Ω / min t (1 - t) := by
  rw [← re_trace_concentration_sub_sq hg hΩ hfin]
  exact (hasSum_concentration_eigenvalues hg hΩ hfin he).finite_and_abs_ncard_sub_le_div_min
    (hasSum_re_trace_concentration_sub_sq hΩ hfin he)
    (fun i ↦ concentration_eigenvalue_mem_Icc hg.le hΩ (b.orthonormal.ne_zero i) (he i))
    ht₀ ht₁ hs hs'

/-- For a unit window on a finite-volume region, the trace defect is both the sum of
`μ i * (1 - μ i)` over a Hilbert eigenbasis and the leakage, the STFT energy crossing into the
complement.
For `0 < δ < 1`, the number of basis indices with eigenvalue in `[δ, 1 - δ]` is at most
the defect divided by `δ * (1 - δ)`. -/
theorem concentration_defect (hg : ‖g‖ = 1) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    (he : ∀ i, concentration g hΩ (b i) = (μ i : ℂ) • b i) :
    let D := (concentration g hΩ - concentration g hΩ ^ 2).trace.re
    HasSum (fun i ↦ μ i * (1 - μ i)) D ∧
      D = leakage g Ω ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        {i | μ i ∈ Set.Icc δ (1 - δ)}.Finite ∧
          ({i | μ i ∈ Set.Icc δ (1 - δ)}.ncard : ℝ) ≤ D / (δ * (1 - δ)) :=
  ⟨hasSum_re_trace_concentration_sub_sq hΩ hfin he, re_trace_concentration_sub_sq hg hΩ hfin,
    fun _ ↦ finite_and_ncard_le_re_trace_concentration_sub_sq_div hg.le hΩ hfin he⟩

end TauCeti.TimeFrequencyAnalysis
