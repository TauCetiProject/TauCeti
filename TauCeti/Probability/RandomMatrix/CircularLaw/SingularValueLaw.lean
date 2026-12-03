/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.ShiftedResolventLimit
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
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
analytic uniqueness gives a weak limit, the same for almost every sample. The replacement theorem
`TauCeti.Probability.ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_ae_tendsto` transfers the
limit to every entry law with the Gaussian moments through degree two: mean `0`, `E w² = 0` and
`E |w|² = 1`.

The logarithmic integral of the limit is the logarithmic potential of the circular law at `z`,
by `TauCeti.integrable_log_and_integral_log_eq_logarithmicPotential_circularLaw`.

## Main results

* `exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_properComplexGaussianScalar`:
  the almost-sure weak limit for standard proper complex Gaussian entries.
* `exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw`: the same limit for i.i.d. entries
  whose moments through degree two are those of a standard proper complex Gaussian.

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

/-- Let the entries of each array be independent with a common law `μ` of mean `0`,
`E w² = 0` and `E |w|² = 1`, the moments through degree two of a standard proper complex
Gaussian. Scaled by `1 / √(k + 1)` and shifted by `-z • 1` as in
`Matrix.addInvSqrtCardSmulEntries`, the spectral measures of the Hermitian dilations converge
weakly almost surely to the deterministic Gaussian limit: the probability measure whose resolvent
transform at `iη`, `η > 0`, is `i` times `TauCeti.shiftedSingularValueResolventIm ‖z‖ η`. The
arrays of different sizes may be dependent. -/
theorem exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {X : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hX : ∀ k, HasLaw (X k) (Measure.pi fun _ ↦ μ) P) (hmean : ∫ w, w ∂μ = 0)
    (hsq : ∫ w, w ^ 2 ∂μ = 0) (habs : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (z : ℂ) :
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
  -- Realize Gaussian arrays of all sizes as the coordinates of one infinite product.
  have hY (k : ℕ) := (measurePreserving_eval_infinitePi
    (fun k : ℕ ↦ Measure.pi fun _ : Fin (k + 1) × Fin (k + 1) ↦ properComplexGaussianScalar)
    k).hasLaw
  obtain ⟨ρ, hρ, hlim⟩ :=
    exists_ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_properComplexGaussianScalar hY z
  refine ⟨ρ, hρ, ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_ae_tendsto hX hY hμ
    integrable_norm_sq_properComplexGaussianScalar ?_ ?_ ?_ (fun k ↦ -(z • 1)) hlim⟩
  · simpa [hmean] using (integral_pow_mul_conj_pow_properComplexGaussianScalar 1 0).symm
  · simpa [hsq] using (integral_pow_mul_conj_pow_properComplexGaussianScalar 2 0).symm
  · rw [habs, integral_norm_sq_properComplexGaussianScalar]

end TauCeti.Probability
