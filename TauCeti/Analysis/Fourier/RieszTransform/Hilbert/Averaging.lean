/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.RandomizedInterval
public import TauCeti.Analysis.Fourier.Multiplier.Average
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Localized
import TauCeti.Probability.Distributions.Steinhaus.Product

/-!
# Randomized averages of interval projections

A Hilbert multiplier bound controls finite randomized sums of weighted averages of interval
projections. Both endpoints and the complex weight may vary separately for each summand.
An integrable common majorant on the weights costs its integral, with no factor depending
on the number of intervals. Empty and overlapping intervals are allowed.

The estimate supplies the integration step in localized multiplier estimates: the weights
can be derivatives of scalar cutoffs, and the intervals can depend on the integration
parameter and the frequency band. Independent uniform phases give contraction with constant
one, while Minkowski's inequality passes the estimate to the averaged symbols. Independently
translated and dilated copies of a scalar cutoff with integrable derivative satisfy a uniform
randomized estimate, including for negative dilations and overlapping frequency bands.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {ι α X : Type*} [Fintype ι] [MeasurableSpace α]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {μ : Measure α} [SFinite μ]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- Weighted averages of independently varying interval projections obey the same randomized
Hilbert bound, multiplied by the integral of a common weight majorant. This holds on the
full inverse Fourier core for `1 ≤ p ≤ ∞`, without a UMD assumption on the Banach fibre.
The weight bound is only required almost everywhere in the parameter. -/
theorem FourierMultiplierBound.randomized_integral_intervalProjection_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p)
    (a b : ι → α → ℝ) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (k : ι → α → ℂ) (hk : ∀ i, Measurable (k i))
    (B : α → ℝ≥0) (hB : Integrable (fun t ↦ (B t : ℝ)) μ)
    (hkB : ∀ᵐ t ∂μ, ∀ i, ‖k i t‖ ≤ B t)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦
        (∫ t, k i t • intervalProjectionSymbol X (a i t) (b i t) ξ ∂μ) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C * (∫⁻ t, (B t : ℝ≥0∞) ∂μ) *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  classical
  let m (i : ι) (t : α) (ξ : ℝ) := k i t • intervalProjectionSymbol X (a i t) (b i t) ξ
  have hm (i : ι) : StronglyMeasurable (Function.uncurry (m i)) := by
    have hs : MeasurableSet {z : α × ℝ | a i z.1 < z.2 ∧ z.2 < b i z.1} :=
      (measurableSet_lt ((ha i).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((hb i).comp measurable_fst))
    simpa only [m, Function.uncurry_def, intervalProjectionSymbol_apply, Pi.smul_def',
      Function.comp_def] using
      (((hk i).comp measurable_fst).stronglyMeasurable.smul
        ((stronglyMeasurable_const (b := ContinuousLinearMap.id ℂ X)).ite hs
          (stronglyMeasurable_const (b := (0 : X →L[ℂ] X)))))
  have hmB (i : ι) : ∀ᵐ z ∂μ.prod volume, ‖m i z.1 z.2‖ ≤ B z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hkB] with z hz
    exact (norm_smul_intervalProjectionSymbol_le (k i z.1) (a i z.1) (b i z.1) z.2).trans
      (hz i)
  have hslice : ∀ᵐ t ∂μ,
      eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m i t ξ (g i ξ)) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      (B t : ℝ≥0∞) * (C * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν))) := by
    filter_upwards [hkB] with t ht
    have hi (i : ι) :=
      (isFourierSymbol_intervalProjectionSymbol (X := X) (a i t) (b i t)).integrable_apply (hg i)
    simpa only [m, FunLike.coe_smul, Pi.smul_apply, ← Pi.smul_def,
      Real.fourierInv_const_smul, smul_smul, mul_comm] using
      ((independentPhases_pi (ι := ι) ν).eLpNorm_sum_mul_smul_prod_le hp
        (fun i ↦ 𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X (a i t) (b i t) ξ (g i ξ)))
        (fun i ↦ (hi i).continuous_fourierInv.aestronglyMeasurable) ht).trans
        (mul_le_mul_right (h.randomized_intervalProjection_le hp (fun i ↦ a i t)
          (fun i ↦ b i t) g hg hgp) _)
  have hmeas : AEMeasurable (fun t ↦ (B t : ℝ≥0∞)) μ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hB.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine (eLpNorm_sum_fourierInv_integral_symbol_apply_le hp m hm
    (fun _ t ↦ B t) (fun _ ↦ hB) hmB g hg hslice).trans_eq ?_
  rw [lintegral_mul_const'' _ hmeas]
  ac_rfl

variable {a b : ℝ} {φ : ℝ → ℂ}

omit [CompleteSpace X] in
private theorem stronglyMeasurable_affine_localization_integrand (φ : ℝ → ℂ)
    (a u r : ℝ) :
    StronglyMeasurable (fun z : ℝ × ℝ ↦ deriv φ z.1 •
      intervalProjectionSymbol X a z.1 ((z.2 - u) / r)) := by
  exact ((stronglyMeasurable_deriv φ).comp_measurable measurable_fst).smul
    ((stronglyMeasurable_intervalProjectionSymbol_uncurry a).comp_measurable
      (measurable_fst.prodMk ((measurable_snd.sub_const u).div_const r)))

private theorem fourierInv_localized_affine_eq (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    (hab : a ≤ b) (hi : IntegrableOn (deriv φ) (Icc a b))
    (u r : ℝ) (hr : r ≠ 0) {g : ℝ → X} (hg : Integrable g) :
    𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator
      (fun t ↦ φ t • ContinuousLinearMap.id ℂ X) ((ξ - u) / r)) (g ξ)) =
      φ b • 𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X a b ((ξ - u) / r) (g ξ)) -
        𝓕⁻ (fun ξ ↦ (∫ t in Icc a b,
          deriv φ t • intervalProjectionSymbol X a t ((ξ - u) / r)) (g ξ)) := by
  have hm := stronglyMeasurable_affine_localization_integrand (X := X) φ a u r
  have hb (t ξ : ℝ) :=
    norm_smul_intervalProjectionSymbol_le (X := X) (deriv φ t) a t ((ξ - u) / r)
  have hI := isFourierSymbol_integral (ν := (volume : Measure ℝ)) hm hi.norm hb
  have hP : Integrable (fun ξ ↦ intervalProjectionSymbol X a b ((ξ - u) / r) (g ξ)) := by
    simp_rw [intervalProjectionSymbol_comp_sub_div a b u r _ hr]
    exact (isFourierSymbol_intervalProjectionSymbol _ _).integrable_apply hg
  have heq : (fun ξ ↦ ((Ioo a b).indicator
      (fun t ↦ φ t • ContinuousLinearMap.id ℂ X) ((ξ - u) / r)) (g ξ)) =
      φ b • (fun ξ ↦ intervalProjectionSymbol X a b ((ξ - u) / r) (g ξ)) -
        (fun ξ ↦ (∫ t in Icc a b,
          deriv φ t • intervalProjectionSymbol X a t ((ξ - u) / r)) (g ξ)) := by
    ext ξ
    rw [indicator_smul_eq_sub_setIntegral_intervalProjectionSymbol hφ hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi)]
    simp only [FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply]
  rw [heq, (hP.smul (φ b)).fourierInv_sub (hI.integrable_apply hg),
    Real.fourierInv_const_smul]

/-- Independently translated and nontrivially dilated copies of one scalar cutoff have a
common randomized bound. On a reference interval the cost is the right endpoint norm plus the
integral of the derivative norm, multiplied by the Hilbert multiplier constant.
The intervals may overlap and the dilations may have either sign. The estimate holds on the
full inverse Fourier core for every `1 ≤ p ≤ ∞`. -/
theorem FourierMultiplierBound.randomized_localized_affine
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    (hi : IntegrableOn (deriv φ) (Icc a b))
    (u r : ι → ℝ) (hr : ∀ i, r i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (fun t ↦ φ t • ContinuousLinearMap.id ℂ X)
        ((ξ - u i) / r i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      ((‖φ b‖₊ + ⟨∫ t in Icc a b, ‖deriv φ t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C : ℝ≥0) *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  classical
  by_cases hab : a ≤ b
  swap
  · simp [Ioo_eq_empty_of_le (le_of_not_ge hab), Real.fourierInv_eq]
  set D : ℝ≥0 := ⟨∫ t in Icc a b, ‖deriv φ t‖, integral_nonneg fun _ ↦ norm_nonneg _⟩
    with hD_def
  have hD_coe : (D : ℝ) = ∫ t in Icc a b, ‖deriv φ t‖ :=
    congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) hD_def
  let A (i : ι) (t : ℝ) := if 0 < r i then u i + r i * a else u i + r i * t
  let B (i : ι) (t : ℝ) := if 0 < r i then u i + r i * t else u i + r i * a
  let F (z : ℝ × (ι → Circle)) :=
    ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X (A i b) (B i b) ξ (g i ξ)) z.1
  let G (z : ℝ × (ι → Circle)) := ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦
    (∫ t in Icc a b, deriv φ t • intervalProjectionSymbol X (A i t) (B i t) ξ) (g i ξ)) z.1
  have heq : (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (fun t ↦ φ t • ContinuousLinearMap.id ℂ X)
        ((ξ - u i) / r i)) (g i ξ)) z.1) = φ b • F - G := by
    ext z
    simp only [fourierInv_localized_affine_eq hφ hd hab hi _ _ (hr _) (hg _),
      intervalProjectionSymbol_comp_sub_div _ _ _ _ _ (hr _), Pi.sub_apply, Pi.smul_apply,
      smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_comm _ (φ b), F, G, A, B]
  have hF := h.randomized_intervalProjection_le (ν := ν) hp (fun i ↦ A i b)
    (fun i ↦ B i b) g hg hgp
  have hG := h.randomized_integral_intervalProjection_le (μ := volume.restrict (Icc a b))
    (ν := ν) hp A B (fun i ↦ by dsimp [A]; split_ifs <;> fun_prop)
    (fun i ↦ by dsimp [B]; split_ifs <;> fun_prop) (fun _ ↦ deriv φ)
    (fun _ ↦ measurable_deriv φ) (fun t ↦ ‖deriv φ t‖₊) hi.norm
    (Filter.Eventually.of_forall fun _ _ ↦ le_rfl) g hg hgp
  rw [heq]
  refine (eLpNorm_sub_le hp).trans ?_
  rw [eLpNorm_const_smul]
  have hmass : (∫⁻ t in Icc a b, (‖deriv φ t‖₊ : ℝ≥0∞)) = (D : ℝ≥0∞) := by
    simp only [← eNorm_eq_nnNorm]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, ← hD_coe, ENNReal.ofReal_coe_nnreal]
  rw [hmass] at hG
  calc
    _ ≤ ‖φ b‖ₑ * (C * eLpNorm
          (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν))) +
        (C : ℝ≥0∞) * D * eLpNorm
          (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
      exact add_le_add (mul_le_mul' le_rfl hF) hG
    _ = _ := by simp only [eNorm_eq_nnNorm, ENNReal.coe_mul, ENNReal.coe_add]; ring

/-- A uniform derivative bound gives the interval length times that bound in the randomized
estimate for independently translated and dilated scalar cutoffs. The intervals may overlap
and the nonzero dilations may have either sign. -/
theorem FourierMultiplierBound.randomized_localized_affine_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    {M K : ℝ≥0} (hM : ‖φ b‖ ≤ M) (hK : ∀ t ∈ Icc a b, ‖deriv φ t‖ ≤ K)
    (u r : ι → ℝ) (hr : ∀ i, r i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (fun t ↦ φ t • ContinuousLinearMap.id ℂ X)
        ((ξ - u i) / r i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      ((M + Real.toNNReal (b - a) * K) * C : ℝ≥0) *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  have hi : IntegrableOn (deriv φ) (Icc a b) :=
    Integrable.of_bound (aestronglyMeasurable_deriv φ _) K
      (ae_restrict_of_forall_mem measurableSet_Icc hK)
  refine (h.randomized_localized_affine hp hφ hd hi u r hr g hg hgp).trans ?_
  gcongr
  apply add_le_add
  · exact_mod_cast hM
  · have hb := norm_setIntegral_le_of_norm_le_const (f := fun t ↦ ‖deriv φ t‖)
        (measure_Icc_lt_top (μ := volume)) (fun t ht ↦ by simpa using hK t ht)
    have hn : 0 ≤ ∫ t in Icc a b, ‖deriv φ t‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have hbound : (∫ t in Icc a b, ‖deriv φ t‖) ≤ Real.toNNReal (b - a) * K := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hn, Real.volume_real_Icc,
        Real.coe_toNNReal', max_eq_left (sub_nonneg.mpr hab), mul_comm] using hb
    exact_mod_cast hbound

end TauCeti
