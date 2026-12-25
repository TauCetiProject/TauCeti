/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Exponential.Maximum
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Second moments of complex Gaussian maxima

For `N ≥ 1` standard circular complex Gaussian variables, the mean of the largest squared
modulus is at most `log N + 1`. Equivalently, the `L²` norm of the largest modulus is at most
`√(log N + 1)`. These estimates require only the marginal laws, allowing dependent variables.
They control the single Gaussian maximum in comparisons with maxima of Gaussian products.

The squared moduli have rate-one exponential laws, so the estimate is the exponential maximum
bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {g : ι → Ω → ℂ} {s : Finset ι}

/-- The expected largest squared modulus of `N ≥ 1` standard circular Gaussian variables
is at most `log N + 1`. Independence is not required. -/
theorem integral_sup'_norm_sq_le_log_card_add_one_properComplexGaussianScalar
    (hs : s.Nonempty) (hg : ∀ i ∈ s, HasLaw (g i) properComplexGaussianScalar P) :
    ∫ ω, s.sup' hs (fun i ↦ ‖g i ω‖ ^ 2) ∂P ≤
      log s.card + 1 := by
  have hsq (i : ι) (hi : i ∈ s) : HasLaw (fun ω ↦ ‖g i ω‖ ^ 2) (expMeasure 1) P := by
    simpa only [map_norm_sq_properComplexGaussianScalar, Function.comp_def] using
      (hasLaw_map (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable).comp (hg i hi)
  simpa only [div_one] using
    integral_sup'_le_log_card_add_one_div_of_hasLaw_expMeasure zero_lt_one hs hsq

/-- The `L²` norm of the largest modulus of `N ≥ 1` standard circular Gaussian variables
is at most `√(log N + 1)`, even for dependent variables. -/
theorem eLpNorm_sup'_norm_two_le_sqrt_log_card_add_one_properComplexGaussianScalar
    (hs : s.Nonempty) (hg : ∀ i ∈ s, HasLaw (g i) properComplexGaussianScalar P) :
    eLpNorm (fun ω ↦ s.sup' hs (fun i ↦ ‖g i ω‖)) 2 P ≤
      ENNReal.ofReal (√(log s.card + 1)) := by
  let M (ω : Ω) := s.sup' hs (fun i ↦ ‖g i ω‖)
  have hM : MemLp M 2 P := by
    have h := memLp_finset_sup' hs fun i hi ↦
      ((hg i hi).memLp (memLp_id_properComplexGaussianScalar 2 (by simp))).norm
    apply (memLp_congr_ae _).mp h
    filter_upwards [] with ω
    exact Finset.sup'_apply hs (fun i ω ↦ ‖g i ω‖) ω
  have hsq (ω : Ω) : M ω ^ 2 = s.sup' hs (fun i ↦ ‖g i ω‖ ^ 2) := by
    have : Nonempty (s : Set ι) := hs.to_set.to_subtype
    -- Express each finite supremum as a supremum over its finite index subtype.
    simpa only [M, Finset.sup'_eq_csSup_image, Set.image_eq_range, sSup_range] using
      (Real.iSup_pow (fun i : (s : Set ι) ↦ norm_nonneg (g i ω)) 2)
  rw [hM.eLpNorm_two_eq_ofReal_sqrt_integral]
  simp only [Real.norm_eq_abs, sq_abs, hsq]
  exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt
    (integral_sup'_norm_sq_le_log_card_add_one_properComplexGaussianScalar hs hg))

end TauCeti.Probability
