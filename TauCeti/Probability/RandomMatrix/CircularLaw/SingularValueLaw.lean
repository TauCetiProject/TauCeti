/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.SingularValues
public import TauCeti.Probability.Distributions.CircularLaw
public import TauCeti.Probability.RandomMatrices.Ginibre.ShiftedResolventLimit
import TauCeti.Analysis.Matrix.SpectralMeasure.HermitianDilation
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.RandomMatrix.CircularLaw.LogarithmicPotential
import TauCeti.Probability.RandomMatrix.CircularLaw.PseudoVariance
import TauCeti.Probability.RandomMatrix.CircularLaw.Replacement.AlmostSure
import Mathlib.Probability.ProductMeasure

/-!
# Almost-sure limits of shifted singular-value laws

Let `X` be a `(k + 1) × (k + 1)` matrix of independent complex entries with a common law, and
let `z ∈ ℂ`. The spectral measure of the Hermitian dilation `[[0, Y], [Yᴴ, 0]]` of
`Y = X / √(k + 1) - z • 1` is the symmetrized empirical law of the singular values of `Y`, the
input of Girko's hermitization for the circular law. This file proves that these measures
converge weakly almost surely to a deterministic probability measure. Its resolvent transform at
`iη`, `η > 0`, is `i` times `TauCeti.shiftedSingularValueResolventIm ‖z‖ η`, which determines it
by `MeasureTheory.Measure.ext_of_resolventTransform_mul_I`.

For standard proper complex Gaussian entries, the almost-sure limits of the resolvent traces at
fixed heights hold simultaneously on a countable dense set of heights. The uniform Lipschitz
bound of resolvent transforms extends them to every positive height, and tightness together with
analytic uniqueness gives a weak limit, the same for almost every sample. Gaussian interpolation
(`ae_tendsto_spectralMeasure_fromBlocks_complexGaussianScalar_of_properComplexGaussianScalar`)
transfers this limit to complex Gaussian entries of variance `1` and any pseudo-variance `E w²`.
The replacement theorem
`ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_ae_tendsto_complexGaussianScalar` then
transfers it to every entry law with mean `0` and `E |w|² = 1`, through the Gaussian law with the
same pseudo-variance.

The logarithmic integral of the limit is the logarithmic potential of the circular law at `z`,
by `TauCeti.integrable_log_and_integral_log_eq_logarithmicPotential_circularLaw`. Taking absolute
values in the dilation spectrum gives the singular-value measures of `Y` themselves, so their
almost-sure weak limit has an integrable logarithm whose integral is that potential. This is the
singular-value input of Girko's hermitization lemma
`Matrix.ae_tendsto_eigenvalueMeasure_of_ae_ae_tendsto_singularValueMeasure`.

## Main results

* `exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_properComplexGaussianScalar`:
  the almost-sure weak limit for standard proper complex Gaussian entries.
* `exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw`: the same limit for i.i.d. entries
  of mean `0` and variance `E |w|² = 1`, with any pseudo-variance `E w²`.
* `exists_ae_tendsto_singularValueMeasure_of_hasLaw`: for these entries, the almost-sure weak
  limit of the singular-value measures of `Y`, with logarithmic integral equal to the logarithmic
  potential of the circular law at `z`.

## References

* C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, §4.5,
  proof of Corollary 4.10, and §5.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped Topology

namespace TauCeti.Probability

/-- Along arrays of independent standard proper complex Gaussian entries, scaled by
`1 / √(k + 1)` and shifted by `-z • 1` as in `Matrix.addInvSqrtCardSmulEntries`, the spectral
measures of the Hermitian dilations converge weakly almost surely to a deterministic probability
measure. Its resolvent transform at `iη`, `η > 0`, is `i` times
`TauCeti.shiftedSingularValueResolventIm ‖z‖ η`. The arrays of different sizes may be
dependent. -/
theorem exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_properComplexGaussianScalar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hY : ∀ k, HasLaw (Y k) (Measure.pi fun _ ↦ properComplexGaussianScalar) P) (z : ℂ) :
    let Z (k : ℕ) := (-(z • 1) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).addInvSqrtCardSmulEntries
    let L (k : ℕ) x := (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).spectralMeasure
      (IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero)
    ∃ ρ : ProbabilityMeasure ℝ, (∀ η : ℝ, 0 < η →
        resolventTransform (ρ : Measure ℝ) (η * I) = shiftedSingularValueResolventIm ‖z‖ η * I) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ L k (Y k ω)) atTop (𝓝 ρ) := by
  intro Z L
  have := (hY 0).isProbabilityMeasure
  let g (w : ℂ) : ℂ := shiftedSingularValueResolventIm ‖z‖ w.im * I
  have hg : Continuous g :=
    (continuous_ofReal.comp ((continuous_shiftedSingularValueResolventIm _).comp
      continuous_im)).mul continuous_const
  let p (η : ℝ) : ℂ := η * I
  have hp : Continuous p := by fun_prop
  -- The positive rational heights form a countable set, dense in the positive half-line.
  let S : Set ℝ := Ioi 0 ∩ range ((↑) : ℚ → ℝ)
  have hSc : S.Countable := (countable_range _).mono inter_subset_right
  have hS : Ioi (0 : ℝ) ⊆ closure S := Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioi
  have htrace {η : ℝ} (hη : 0 < η) (k : ℕ) (x : Fin (k + 1) × Fin (k + 1) → ℂ) :
      resolventTransform (L k x : Measure ℝ) (p η) =
        (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).normalizedResolventTrace (p η) := by
    have hH : (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).IsHermitian :=
      IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero
    exact resolventTransform_spectralMeasure _ hH
      (hH.notMem_spectrum_of_im_ne_zero (by simp [p, hη.ne']))
  -- Almost surely, the transforms converge at every positive height.
  have haxis : ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η →
      Tendsto (fun k ↦ resolventTransform (L k (Y k ω) : Measure ℝ) (p η)) atTop (𝓝 (g (p η))) := by
    filter_upwards [(ae_ball_iff hSc).2 fun η hη ↦
      ae_tendsto_normalizedResolventTrace_fromBlocks_of_hasLaw_properComplexGaussianScalar hY z
        hη.1] with ω hω η hη
    refine tendsto_resolventTransform_of_mem_closure (D := p '' S) ?_ (by simp [p, hη.ne'])
      hg.continuousWithinAt (mem_closure_image hp.continuousAt (hS hη))
    rintro _ ⟨t, ht, rfl⟩
    simpa [htrace ht.1, g, p] using hω t ht
  have hlim {ω : Ω} (hω : ∀ η : ℝ, 0 < η →
      Tendsto (fun k ↦ resolventTransform (L k (Y k ω) : Measure ℝ) (p η)) atTop (𝓝 (g (p η)))) :=
    exists_tendsto_of_tendsto_resolventTransform_mul_I ‖z‖ (fun k ↦ L k (Y k ω))
      (by simpa [g, p] using hω)
  obtain ⟨ρ, -, hρ⟩ := hlim haxis.exists.choose_spec
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [haxis] with ω hω
  obtain ⟨μ, hμ, hμρ⟩ := hlim hω
  rwa [ProbabilityMeasure.toMeasure_injective (Measure.ext_of_resolventTransform_mul_I
    fun η hη ↦ (hρ η hη).trans (hμρ η hη).symm)]

/-- Let the entries of each array be independent with a common law `μ` of mean `0` and
`E |w|² = 1`; the pseudo-variance `E w²` is arbitrary. Scaled by `1 / √(k + 1)` and shifted by
`-z • 1` as in `Matrix.addInvSqrtCardSmulEntries`, the spectral measures of the Hermitian
dilations converge weakly almost surely to the deterministic Gaussian limit: the probability
measure whose resolvent transform at `iη`, `η > 0`, is `i` times
`TauCeti.shiftedSingularValueResolventIm ‖z‖ η`. The arrays of different sizes may be
dependent. -/
theorem exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {X : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hX : ∀ k, HasLaw (X k) (Measure.pi fun _ ↦ μ) P) (hmean : ∫ w, w ∂μ = 0)
    (habs : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (z : ℂ) :
    let Z (k : ℕ) := (-(z • 1) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).addInvSqrtCardSmulEntries
    let L (k : ℕ) x := (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).spectralMeasure
      (IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero)
    ∃ ρ : ProbabilityMeasure ℝ, (∀ η : ℝ, 0 < η →
        resolventTransform (ρ : Measure ℝ) (η * I) = shiftedSingularValueResolventIm ‖z‖ η * I) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ L k (X k ω)) atTop (𝓝 ρ) := by
  intro Z L
  have hμ : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) μ := by
    by_contra h
    simp [integral_undef h] at habs
  have hσ : ‖∫ w : ℂ, w ^ 2 ∂μ‖ ≤ 1 :=
    calc ‖∫ w : ℂ, w ^ 2 ∂μ‖ ≤ ∫ w : ℂ, ‖w ^ 2‖ ∂μ := norm_integral_le_integral_norm _
      _ = 1 := by simp_rw [norm_pow]; exact habs
  have hv : (∫ w : ℂ, ‖w‖ ^ 2 ∂μ).toNNReal = 1 := by rw [habs, Real.toNNReal_one]
  -- Realize Gaussian arrays of all sizes as the coordinates of one infinite product: proper
  -- complex Gaussian entries, and entries with the pseudo-variance `E w²` of `μ`.
  have hY (k : ℕ) := (measurePreserving_eval_infinitePi
    (fun k : ℕ ↦ Measure.pi fun _ : Fin (k + 1) × Fin (k + 1) ↦ properComplexGaussianScalar)
    k).hasLaw
  have hW (k : ℕ) := (measurePreserving_eval_infinitePi
    (fun k : ℕ ↦ Measure.pi fun _ : Fin (k + 1) × Fin (k + 1) ↦
      complexGaussianScalar 1 (∫ w : ℂ, w ^ 2 ∂μ)) k).hasLaw
  obtain ⟨ρ, hρ, hlim⟩ :=
    exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_properComplexGaussianScalar hY z
  refine ⟨ρ, hρ,
    ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_ae_tendsto_complexGaussianScalar hX
      (by rw [hv]; exact hW) hμ hmean (fun k ↦ -(z • 1)) ?_⟩
  exact ae_tendsto_spectralMeasure_fromBlocks_complexGaussianScalar_of_properComplexGaussianScalar
    hσ hW hY (fun k ↦ -(z • 1)) hlim

/-- Let the entries of each array be independent with a common law `μ` of mean `0` and
`E |w|² = 1`; the pseudo-variance `E w²` is arbitrary. Scaled by `1 / √(k + 1)` and shifted by
`-z • 1` as in `Matrix.addInvSqrtCardSmulEntries`, the singular-value measures converge weakly
almost surely to a deterministic probability measure with integrable logarithm, whose
logarithmic integral is the logarithmic potential of the circular law at `z`. The arrays of
different sizes may be dependent. -/
theorem exists_ae_tendsto_singularValueMeasure_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {X : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hX : ∀ k, HasLaw (X k) (Measure.pi fun _ ↦ μ) P) (hmean : ∫ w, w ∂μ = 0)
    (habs : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (z : ℂ) :
    ∃ ν : ProbabilityMeasure ℝ, Integrable Real.log (ν : Measure ℝ) ∧
      ∫ x, Real.log x ∂(ν : Measure ℝ) = circularLaw.logarithmicPotential z ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ (addInvSqrtCardSmulEntries
        (-(z • 1) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (X k ω)).singularValueMeasure)
        atTop (𝓝 ν) := by
  obtain ⟨ρ, hρ, hlim⟩ := exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw hX hmean habs z
  obtain ⟨hint, hlog⟩ := integrable_log_and_integral_log_eq_logarithmicPotential_circularLaw
    (μ := (ρ : Measure ℝ)) z fun t ht ↦ by simp [hρ t ht]
  refine ⟨ρ.map abs, by simpa using hint, by simpa using hlog, ?_⟩
  filter_upwards [hlim] with ω hω
  refine (((ProbabilityMeasure.continuous_map continuous_abs).tendsto ρ).comp hω).congr
    fun k ↦ ?_
  -- The dilation `[[0, B], [Bᴴ, 0]]` is the dilation of `Bᴴ` in the convention of
  -- `map_abs_spectralMeasure_fromBlocks_zero_conjTranspose`.
  have h := map_abs_spectralMeasure_fromBlocks_zero_conjTranspose
    ((-(z • 1) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).addInvSqrtCardSmulEntries (X k ω))ᴴ
  simp only [conjTranspose_conjTranspose, singularValueMeasure_conjTranspose] at h
  exact h

end TauCeti.Probability
