/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.RandomizedInterval
public import TauCeti.Analysis.Fourier.Multiplier.Average
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Localized
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.OperatorLocalization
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
one, while Minkowski's inequality passes the estimate to the averaged symbols. A shared
operator-coefficient integration lemma also accepts arbitrary phase laws and slice bounds.

Independently translated, dilated and reflected copies of a differentiable scalar cutoff
therefore have one randomized bound, with cost equal to the endpoint modulus plus the
integral of the derivative modulus on the reference interval.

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

omit [CompleteSpace X] in
/-- A common slice estimate for operator-weighted interval projections passes to their
parameter integral. The cost is the integral of a common operator-norm majorant. This
form also applies at the infinite exponent and does not require independent phases. -/
theorem eLpNorm_sum_fourierInv_integral_intervalProjection_le_of_bound
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {ρ : Measure (ι → Circle)} [SFinite ρ] (hp : 1 ≤ p)
    (a b : ι → α → ℝ) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (A : ι → α → X →L[ℂ] Y) (hA : ∀ i, StronglyMeasurable (A i))
    (B : α → ℝ≥0) (hB : Integrable (fun t ↦ (B t : ℝ)) μ)
    (hAB : ∀ᵐ t ∂μ, ∀ i, ‖A i t‖ ≤ B t)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i)) {R : ℝ≥0∞}
    (hslice : ∀ᵐ t ∂μ,
      eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ A i t (intervalProjectionSymbol X (a i t) (b i t) ξ (g i ξ))) z.1)
        p (volume.prod ρ) ≤ B t * R) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ (∫ t, (A i t).comp (intervalProjectionSymbol X (a i t) (b i t) ξ)
        ∂μ) (g i ξ)) z.1) p (volume.prod ρ) ≤ (∫⁻ t, (B t : ℝ≥0∞) ∂μ) * R := by
  classical
  let m (i : ι) (t : α) (ξ : ℝ) := (A i t).comp (intervalProjectionSymbol X (a i t) (b i t) ξ)
  have hm (i : ι) : StronglyMeasurable (Function.uncurry (m i)) := by
    have hs : MeasurableSet {z : α × ℝ | a i z.1 < z.2 ∧ z.2 < b i z.1} :=
      (measurableSet_lt ((ha i).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((hb i).comp measurable_fst))
    simp only [m, Function.uncurry_def, intervalProjectionSymbol_apply,
      apply_ite, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero]
    exact ((hA i).comp_measurable measurable_fst).ite hs stronglyMeasurable_const
  have hmB (i : ι) : ∀ᵐ z ∂μ.prod volume, ‖m i z.1 z.2‖ ≤ B z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hAB] with z hz
    simp only [m, intervalProjectionSymbol_apply, apply_ite,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero]
    split_ifs
    · exact hz i
    · simp
  refine (eLpNorm_sum_fourierInv_integral_symbol_apply_le hp m hm
    (fun _ t ↦ B t) (fun _ ↦ hB) hmB g hg hslice).trans_eq ?_
  have hmeas : AEMeasurable (fun t ↦ (B t : ℝ≥0∞)) μ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hB.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  exact lintegral_mul_const'' _ hmeas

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
  have hAB : ∀ᵐ t ∂μ, ∀ i, ‖k i t • ContinuousLinearMap.id ℂ X‖ ≤ B t :=
    hkB.mono fun t ht i ↦ (le_of_eq (norm_smul (k i t) (ContinuousLinearMap.id ℂ X))).trans
      ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans
        (by simpa using ht i))
  simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
    mul_left_comm, mul_assoc] using
    eLpNorm_sum_fourierInv_integral_intervalProjection_le_of_bound hp a b ha hb
      (fun i t ↦ k i t • ContinuousLinearMap.id ℂ X)
      (fun i ↦ (hk i).stronglyMeasurable.smul_const _) B hB hAB g hg hslice

variable {a b : ℝ} {φ : ℝ → ℂ}

/-- Independently translated, dilated and reflected copies of a scalar cutoff obey one
randomized multiplier estimate. Its constant is the Hilbert bound multiplied by the sum of
the endpoint modulus and the integral of the derivative modulus. No separation or
disjointness of the frequency bands is required. -/
theorem FourierMultiplierBound.randomized_affine_cutoff_le
    {ι : Type*} [Fintype ι]
    {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    (hi : IntegrableOn (deriv φ) (Icc a b))
    (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator
        (fun t ↦ φ t • ContinuousLinearMap.id ℂ X) (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      ((‖φ b‖₊ + ⟨∫ t in Icc a b, ‖deriv φ t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C : ℝ≥0) *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  let l (i : ι) (t : ℝ) := if 0 < c i then (a - d i) / c i else (t - d i) / c i
  let u (i : ι) (t : ℝ) := if 0 < c i then (t - d i) / c i else (a - d i) / c i
  have htransport (i : ι) (t ξ : ℝ) :
      intervalProjectionSymbol X a t (c i * ξ + d i) =
        intervalProjectionSymbol X (l i t) (u i t) ξ :=
    intervalProjectionSymbol_comp_affine a t (c i) (d i) ξ (hc i)
  have havg := h.randomized_integral_intervalProjection_le (ν := ν)
    (μ := volume.restrict (Icc a b)) hp l u (fun i ↦ by dsimp [l]; fun_prop)
    (fun i ↦ by dsimp [u]; fun_prop) (fun _ ↦ deriv φ)
    (fun _ ↦ measurable_deriv φ) (fun t ↦ ‖deriv φ t‖₊) hi.norm
    (.of_forall fun _ _ ↦ le_rfl) g hg hgp
  have hproj := h.randomized_intervalProjection_le (ν := ν) hp
    (fun i ↦ l i b) (fun i ↦ u i b) g hg hgp
  let D : ℝ≥0 := ⟨∫ t in Icc a b, ‖deriv φ t‖,
    integral_nonneg fun _ ↦ norm_nonneg _⟩
  have hD_coe : (D : ℝ) = ∫ t in Icc a b, ‖deriv φ t‖ := rfl
  have hnorm : (∫⁻ t in Icc a b, (‖deriv φ t‖₊ : ℝ≥0∞)) =
      (D : ℝ≥0∞) := by
    simp only [← eNorm_eq_nnNorm]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, ← hD_coe, ENNReal.ofReal_coe_nnreal]
  rw [hnorm] at havg
  have hconst (R : ℝ≥0∞) : (‖φ b‖₊ : ℝ≥0∞) * (C * R) + C * D * R =
      ((‖φ b‖₊ + D) * C : ℝ≥0) * R := by
    push_cast
    ring
  have hlocal := FourierMultiplierBound.localized
    (fun t ↦ h.intervalProjection_of_hilbert hp a t) hp hφ hd hi
  have heq : (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ (φ b • ContinuousLinearMap.id ℂ X)
        (intervalProjectionSymbol X a b (c i * ξ + d i) (g i ξ))) z.1) =
      φ b • (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X (l i b) (u i b) ξ (g i ξ)) z.1) := by
    ext z
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      Real.fourierInv_const_smul, htransport, smul_comm _ (φ b), ← Finset.smul_sum,
      ← Pi.smul_def]
  have hbound := eLpNorm_sum_fourierInv_affine_operator_cutoff_le_of_bounds hp
    (fun _ t ↦ φ t • ContinuousLinearMap.id ℂ X)
    (fun _ t ↦ deriv φ t • ContinuousLinearMap.id ℂ X)
    (fun _ ↦ hφ.smul continuousOn_const)
    (fun _ t ht ↦ (hd t ht).hasDerivAt.smul_const (ContinuousLinearMap.id ℂ X))
    (fun _ ↦ hi.smul_const (ContinuousLinearMap.id ℂ X)) (fun _ ↦ ⟨_, hlocal⟩) c d hc g hg
    (by
      calc
        _ = (‖φ b‖₊ : ℝ≥0∞) * _ := by rw [heq, eLpNorm_const_smul, eNorm_eq_nnNorm]
        _ ≤ _ := mul_le_mul_right hproj _)
    (by simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
      htransport] using havg)
  exact hbound.trans_eq (hconst _)

/-- A uniform derivative bound controls randomized affine copies of a scalar cutoff by
its endpoint bound plus the reference interval length times its derivative bound. -/
theorem FourierMultiplierBound.randomized_affine_cutoff_le_of_deriv_le
    {ι : Type*} [Fintype ι]
    {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    {M K : ℝ≥0} (hM : ‖φ b‖ ≤ M) (hK : ∀ t ∈ Icc a b, ‖deriv φ t‖ ≤ K)
    (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator
        (fun t ↦ φ t • ContinuousLinearMap.id ℂ X) (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * C : ℝ≥0) *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  have hi : IntegrableOn (deriv φ) (Icc a b) :=
    Integrable.of_bound (aestronglyMeasurable_deriv φ _) K
      (ae_restrict_of_forall_mem measurableSet_Icc hK)
  have hD : (∫ t in Icc a b, ‖deriv φ t‖) ≤ (b - a) * K := by
    have hb := (le_abs_self (∫ t in Icc a b, ‖deriv φ t‖)).trans
      (norm_setIntegral_le_of_norm_le_const (f := fun t ↦ ‖deriv φ t‖)
        (measure_Icc_lt_top (μ := volume))
        (fun t ht ↦ by simpa using hK t ht))
    simpa [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), mul_comm] using hb
  refine (h.randomized_affine_cutoff_le hp hφ hd hi c d hc g hg hgp).trans
    (mul_le_mul' ?_ le_rfl)
  exact_mod_cast mul_le_mul'
    (add_le_add (by exact_mod_cast hM) (by exact_mod_cast hD)) (le_refl C)

end TauCeti
