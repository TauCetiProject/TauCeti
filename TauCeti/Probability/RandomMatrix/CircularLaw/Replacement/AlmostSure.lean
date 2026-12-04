/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Gaussian.ComplexScalar
public import TauCeti.Probability.RandomMatrix.Concentration.Resolvent

import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Probability.RandomMatrix.CircularLaw.Replacement.Basic

/-!
# Almost-sure replacement for Hermitian dilation resolvents

Concentration of the normalized resolvent trace upgrades
`TauCeti.tendsto_integral_normalized_trace_inv_fromBlocks_sub_smul_one_sub_integral_of_hasLaw`
from replacement in expectation to almost-sure comparison.
`MeasureTheory.ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform`
then transfers deterministic weak spectral limits of shifted Hermitian dilations. The transfer
`ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_tendsto_integral_sub` needs only that the
expected normalized resolvent traces become close, however this is proved.

Every centred entry law `μ` with finite second moment has a Gaussian partner with the same
moments through degree two: `TauCeti.Probability.complexGaussianScalar` with variance
`E |w|²` and pseudo-variance `E w²`. These parameters are admissible because
`‖E w²‖ ≤ E |w|²`. Thus
`ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_ae_tendsto_complexGaussianScalar` reduces
the almost-sure limit for `μ` to the limit for this Gaussian, without assuming `E w² = 0`.

## References

* C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, §5.1.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti.Probability

/-- At a fixed nonreal spectral parameter, if the expected normalized resolvent traces of two
array families become close, then the traces themselves become close on a product of measurable
conull sets. For each array of size `k + 1`, the entries are multiplied by `1 / √(k + 1)` before
adding the shared deterministic shift. The entries of each array are i.i.d. with a fixed law,
with arbitrary coupling across dimensions. -/
theorem exists_measurableSet_mem_ae_tendsto_normalizedResolventTrace_fromBlocks_sub_of_hasLaw
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    {Y : (k : ℕ) → Ω' → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hX : ∀ k, HasLaw (X k) (Measure.pi (fun _ ↦ μ)) P)
    (hY : ∀ k, HasLaw (Y k) (Measure.pi (fun _ ↦ ν)) Q)
    (D : ∀ k, Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    let Z (k : ℕ) := (D k).addInvSqrtCardSmulEntries
    let f (k : ℕ) x := (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).normalizedResolventTrace z
    Tendsto (fun k ↦ (∫ ω, f k (X k ω) ∂P) - ∫ ω, f k (Y k ω) ∂Q) atTop (𝓝 0) →
      ∃ s ∈ ae P, ∃ t ∈ ae Q, MeasurableSet s ∧ MeasurableSet t ∧
        ∀ ω ∈ s, ∀ ω' ∈ t, Tendsto (fun k ↦ f k (X k ω) - f k (Y k ω')) atTop (𝓝 0) := by
  intro Z f hmeanDiff
  have hXcenter := ae_tendsto_normalized_trace_inv_fromBlocks_sub_smul_one_sub_integral_of_hasLaw
    hX D hz
  have hYcenter := ae_tendsto_normalized_trace_inv_fromBlocks_sub_smul_one_sub_integral_of_hasLaw
    hY D hz
  obtain ⟨s, hs, hsm, hXs⟩ := hXcenter.exists_measurable_mem
  obtain ⟨t, ht, htm, hYt⟩ := hYcenter.exists_measurable_mem
  refine ⟨s, hs, t, ht, hsm, htm, fun ω hω ω' hω' ↦ ?_⟩
  convert ((hXs ω hω).add hmeanDiff).sub (hYt ω' hω') using 1
  · ext k
    ring
  · simp

/-- Almost-sure weak convergence of the spectral measures of shifted Hermitian dilations
transfers between fixed i.i.d. entry laws whose expected normalized resolvent traces become
close at every spectral parameter in the upper half-plane. For each array of size `k + 1`, the
entries are multiplied by `1 / √(k + 1)` before adding the shared deterministic shift. The arrays
may be realized on different spaces. The limiting probability measure is deterministic. -/
theorem ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_tendsto_integral_sub
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    {Y : (k : ℕ) → Ω' → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hX : ∀ k, HasLaw (X k) (Measure.pi (fun _ ↦ μ)) P)
    (hY : ∀ k, HasLaw (Y k) (Measure.pi (fun _ ↦ ν)) Q)
    (D : ∀ k, Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) {ρ : ProbabilityMeasure ℝ} :
    let Z (k : ℕ) := (D k).addInvSqrtCardSmulEntries
    let L (k : ℕ) x := (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).spectralMeasure
      (IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero)
    (∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦
      (∫ ω, (fromBlocks 0 (Z k (X k ω)) (Z k (X k ω))ᴴ 0).normalizedResolventTrace z ∂P) -
        ∫ ω, (fromBlocks 0 (Z k (Y k ω)) (Z k (Y k ω))ᴴ 0).normalizedResolventTrace z ∂Q)
      atTop (𝓝 0)) →
    (∀ᵐ ω' ∂Q, Tendsto (fun k ↦ L k (Y k ω')) atTop (𝓝 ρ)) →
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ L k (X k ω)) atTop (𝓝 ρ) := by
  intro Z L hmeanDiff hlim
  have := (hY 0).isProbabilityMeasure
  apply ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform
  intro z hz
  have htrace (k : ℕ) (x : Fin (k + 1) × Fin (k + 1) → ℂ) :
      resolventTransform (L k x : Measure ℝ) z =
        (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).normalizedResolventTrace z := by
    have hH : (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).IsHermitian :=
      IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero
    exact resolventTransform_spectralMeasure _ hH (hH.notMem_spectrum_of_im_ne_zero hz.ne')
  obtain ⟨s, hs, t, ht, -, -, hreplace⟩ :=
    exists_measurableSet_mem_ae_tendsto_normalizedResolventTrace_fromBlocks_sub_of_hasLaw
      hX hY D hz.ne' (hmeanDiff z hz)
  obtain ⟨ω', hω', hω't⟩ := (hlim.and ht).exists
  filter_upwards [hs] with ω hω
  have hRef := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hω' hz.ne'
  have hdiff' : Tendsto (fun k ↦ resolventTransform (L k (X k ω) : Measure ℝ) z -
      resolventTransform (L k (Y k ω') : Measure ℝ) z) atTop (𝓝 0) := by
    simp only [htrace]
    exact hreplace ω hω ω' hω't
  simpa only [sub_add_cancel, zero_add] using hdiff'.add hRef

/-- Almost-sure weak convergence of the spectral measures of shifted Hermitian dilations
transfers between fixed i.i.d. entry laws with matching finite mixed moments through degree
two. For each array of size `k + 1`, the entries are multiplied by `1 / √(k + 1)` before adding
the shared deterministic shift. The arrays may be realized on different spaces. The limiting
probability measure is deterministic. -/
theorem ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_ae_tendsto
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    {Y : (k : ℕ) → Ω' → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hX : ∀ k, HasLaw (X k) (Measure.pi (fun _ ↦ μ)) P)
    (hY : ∀ k, HasLaw (Y k) (Measure.pi (fun _ ↦ ν)) Q)
    (hμ : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) μ)
    (hν : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) ν)
    (hmean : (∫ w : ℂ, w ∂μ) = ∫ w : ℂ, w ∂ν)
    (hsq : (∫ w : ℂ, w ^ 2 ∂μ) = ∫ w : ℂ, w ^ 2 ∂ν)
    (habs : (∫ w : ℂ, ‖w‖ ^ 2 ∂μ) = ∫ w : ℂ, ‖w‖ ^ 2 ∂ν)
    (D : ∀ k, Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) {ρ : ProbabilityMeasure ℝ} :
    let Z (k : ℕ) := (D k).addInvSqrtCardSmulEntries
    let L (k : ℕ) x := (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).spectralMeasure
      (IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero)
    (∀ᵐ ω' ∂Q, Tendsto (fun k ↦ L k (Y k ω')) atTop (𝓝 ρ)) →
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ L k (X k ω)) atTop (𝓝 ρ) :=
  ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_tendsto_integral_sub hX hY D fun _ hz ↦
    tendsto_integral_normalized_trace_inv_fromBlocks_sub_smul_one_sub_integral_of_hasLaw
      hX hY hμ hν hmean hsq habs D hz.ne'

/-- Let the entries have a common law `μ` with mean `0` and finite second moment. Almost-sure
weak convergence of the spectral measures of shifted Hermitian dilations transfers to these
arrays from arrays of complex Gaussian entries with the same variance `E |w|²` and the same
pseudo-variance `E w²`. For each array of size `k + 1`, the entries are multiplied by
`1 / √(k + 1)` before adding the shared deterministic shift. The arrays may be realized on
different spaces. The limiting probability measure is deterministic. -/
theorem ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_ae_tendsto_complexGaussianScalar
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {X : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    {Y : (k : ℕ) → Ω' → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hX : ∀ k, HasLaw (X k) (Measure.pi (fun _ ↦ μ)) P)
    (hY : ∀ k, HasLaw (Y k) (Measure.pi (fun _ ↦
      complexGaussianScalar (∫ w : ℂ, ‖w‖ ^ 2 ∂μ).toNNReal (∫ w : ℂ, w ^ 2 ∂μ))) Q)
    (hμ : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) μ) (hmean : ∫ w : ℂ, w ∂μ = 0)
    (D : ∀ k, Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) {ρ : ProbabilityMeasure ℝ} :
    let Z (k : ℕ) := (D k).addInvSqrtCardSmulEntries
    let L (k : ℕ) x := (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).spectralMeasure
      (IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero)
    (∀ᵐ ω' ∂Q, Tendsto (fun k ↦ L k (Y k ω')) atTop (𝓝 ρ)) →
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ L k (X k ω)) atTop (𝓝 ρ) := by
  have h0 : 0 ≤ ∫ w : ℂ, ‖w‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hσ : ‖∫ w : ℂ, w ^ 2 ∂μ‖ ≤ ((∫ w : ℂ, ‖w‖ ^ 2 ∂μ).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ h0]
    calc ‖∫ w : ℂ, w ^ 2 ∂μ‖ ≤ ∫ w : ℂ, ‖w ^ 2‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ w : ℂ, ‖w‖ ^ 2 ∂μ := by simp_rw [norm_pow]
  exact ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_ae_tendsto hX hY hμ
    (integrable_norm_sq_complexGaussianScalar _ _)
    (by rw [hmean, integral_id_complexGaussianScalar])
    (integral_sq_complexGaussianScalar hσ).symm
    (by rw [integral_norm_sq_complexGaussianScalar hσ, Real.coe_toNNReal _ h0]) D

end TauCeti.Probability
