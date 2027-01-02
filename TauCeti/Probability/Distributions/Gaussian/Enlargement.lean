/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.TFAE
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import TauCeti.MeasureTheory.Measure.Enlargement

/-!
# Equivalent forms of the Gaussian isoperimetric inequality

Write `Φ = cdf (gaussianReal 0 1)`, let `I = Φ' ∘ Φ⁻¹` be the Gaussian isoperimetric function, and
let `A_r` be the open `r`-neighbourhood of a set `A`. This file compares three ways of saying that
a measure `μ` satisfies an isoperimetric inequality with profile `I`:

* `I (μ A) ≤ liminf_{r → 0⁺} (μ A_r - μ A) / r`, a lower bound for the Minkowski content;
* `Φ a ≤ μ A` implies `Φ (a + r) ≤ μ A_r` for all `r > 0`, a lower bound for enlargements;
* `I (∫ f dμ) ≤ ∫ √(I (f x)² + ‖f' x‖²) dμ(x)` for Lipschitz functions `f` with values in `[0, 1]`,
  the functional form introduced by Bobkov.

The first two are equivalent for every measure on a space with an extended pseudometric, and the
first need only be assumed for closed sets, because `Φ` solves `Φ' = I ∘ Φ`. On a real normed space
with a finite measure, the third implies the other two.

These are statements about an arbitrary measure `μ`. For the standard Gaussian measure of a
Euclidean space, the first two are the infinitesimal and the integrated form of the Gaussian
isoperimetric inequality, and the third is Bobkov's inequality.

## Main results

* `TauCeti.Probability.tfae_gaussianIsoperimetricProfile_le_liminf_measure_thickening`: the
  content bound for closed sets, the content bound for all sets and the enlargement bound are
  equivalent.
* `TauCeti.Probability.ofReal_gaussianIsoperimetricProfile_le_liminf_of_forall_lipschitzWith` and
  `TauCeti.Probability.ofReal_cdf_add_le_measure_thickening_of_forall_lipschitzWith`: Bobkov's
  functional inequality implies the content bound and the enlargement bound.

## References

* S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*, Ann. Probab. **25** (1997), 206–214.
* M. Ledoux, *Concentration of measure and logarithmic Sobolev inequalities*, Séminaire de
  Probabilités XXXIII (1999), (1.3)–(1.5) and (1.11).
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- For a measure `μ` on a space with an extended pseudometric, the following are equivalent, where
`Φ` is the standard normal distribution function and `I` the Gaussian isoperimetric function:

1. the lower outer Minkowski content of every closed set `C` is at least `I (μ C)`;
2. the lower outer Minkowski content of every set `A` is at least `I (μ A)`;
3. every set `A` with `Φ a ≤ μ A` satisfies `Φ (a + r) ≤ μ (thickening r A)` for all `r > 0`. -/
theorem tfae_gaussianIsoperimetricProfile_le_liminf_measure_thickening {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] (μ : Measure X) :
    List.TFAE [
      ∀ C : Set X, IsClosed C → ENNReal.ofReal (gaussianIsoperimetricProfile (μ.real C)) ≤
        liminf (fun r : ℝ ↦ (μ (thickening r C) - μ C) / ENNReal.ofReal r) (𝓝[>] 0),
      ∀ A : Set X, ENNReal.ofReal (gaussianIsoperimetricProfile (μ.real A)) ≤
        liminf (fun r : ℝ ↦ (μ (thickening r A) - μ A) / ENNReal.ofReal r) (𝓝[>] 0),
      ∀ (A : Set X) (a r : ℝ), 0 < r → ENNReal.ofReal (cdf (gaussianReal 0 1) a) ≤ μ A →
        ENNReal.ofReal (cdf (gaussianReal 0 1) (a + r)) ≤ μ (thickening r A)] := by
  -- `Φ` solves the equation `Φ' = I ∘ Φ`.
  have hd (x : ℝ) : HasDerivAt (cdf (gaussianReal 0 1))
      (gaussianIsoperimetricProfile (cdf (gaussianReal 0 1) x)) x := by
    rw [gaussianIsoperimetricProfile_cdf]
    exact hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  tfae_have 1 → 3 := fun h A a r hr ha ↦
    ofReal_le_measure_thickening_of_forall_isClosed hd
      (fun x ↦ gaussianIsoperimetricProfile_pos_iff.2
        ⟨cdf_gaussianReal_pos 0 one_ne_zero x, cdf_gaussianReal_lt_one 0 one_ne_zero x⟩)
      (fun C hC _ ↦ h C hC) hr ha
  tfae_have 3 → 2 := fun h A ↦ by
    by_cases hA : μ.real A ∈ Ioo 0 1
    · have hq := cdf_quantile_gaussianReal (m := 0) one_ne_zero hA
      have hAtop : μ A ≠ ∞ := fun h ↦ by simp [measureReal_def, h] at hA
      have hA' : ENNReal.ofReal (cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (μ.real A))) =
          μ A := by rw [hq, ofReal_measureReal hAtop]
      have h' := (hd ((gaussianReal 0 1).quantile (μ.real A))).hasDerivWithinAt
        |>.ofReal_le_liminf_measure_thickening (hA.1.le.trans_eq hq.symm) hA'.ge
          (eventually_mem_nhdsWithin.mono fun r hr ↦ h A _ r hr hA'.le)
      rwa [hq] at h'
    · simp [gaussianIsoperimetricProfile_of_notMem_Ioo hA]
  tfae_have 2 → 1 := fun h C _ ↦ h C
  tfae_finish

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

/-- **Bobkov's inequality bounds the Minkowski content.** If a finite measure `μ` on a real normed
space satisfies `I (∫ f dμ) ≤ ∫ √(I (f x)² + ‖f' x‖²) dμ(x)` for all Lipschitz functions `f` with
values in `[0, 1]`, where `I` is the Gaussian isoperimetric function, then the lower outer
Minkowski content of every set `A` is at least `I (μ A)`. -/
theorem ofReal_gaussianIsoperimetricProfile_le_liminf_of_forall_lipschitzWith
    (hμ : ∀ (K : ℝ≥0) (f : E → ℝ), LipschitzWith K f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ENNReal.ofReal (gaussianIsoperimetricProfile (∫ x, f x ∂μ)) ≤
        ∫⁻ x, ENNReal.ofReal
          √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ)
    (A : Set E) :
    ENNReal.ofReal (gaussianIsoperimetricProfile (μ.real A)) ≤
      liminf (fun r : ℝ ↦ (μ (thickening r A) - μ A) / ENNReal.ofReal r) (𝓝[>] 0) := by
  have h := (tfae_gaussianIsoperimetricProfile_le_liminf_measure_thickening μ).out 1 2
  refine h.1 (fun C hC ↦ hC.ofReal_le_liminf_measure_thickening_of_forall_lipschitzWith
      continuous_gaussianIsoperimetricProfile gaussianIsoperimetricProfile_zero
      gaussianIsoperimetricProfile_one fun K f hf hf01 ↦ (hμ K f hf hf01).trans ?_) A
  -- The Euclidean norm of `(I (f x), ‖f' x‖)` is at most the sum of the two entries.
  refine lintegral_mono fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (gaussianIsoperimetricProfile (f x)))
    (norm_nonneg (fderiv ℝ f x)), sq_abs (gaussianIsoperimetricProfile (f x))]

/-- **Bobkov's inequality bounds enlargements.** If a finite measure `μ` on a real normed space
satisfies `I (∫ f dμ) ≤ ∫ √(I (f x)² + ‖f' x‖²) dμ(x)` for all Lipschitz functions `f` with values
in `[0, 1]`, where `I` is the Gaussian isoperimetric function, then every set `A` with
`Φ a ≤ μ A` satisfies `Φ (a + r) ≤ μ (thickening r A)` for all `r > 0`. -/
theorem ofReal_cdf_add_le_measure_thickening_of_forall_lipschitzWith
    (hμ : ∀ (K : ℝ≥0) (f : E → ℝ), LipschitzWith K f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ENNReal.ofReal (gaussianIsoperimetricProfile (∫ x, f x ∂μ)) ≤
        ∫⁻ x, ENNReal.ofReal
          √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ)
    {A : Set E} {a r : ℝ} (hr : 0 < r) (ha : ENNReal.ofReal (cdf (gaussianReal 0 1) a) ≤ μ A) :
    ENNReal.ofReal (cdf (gaussianReal 0 1) (a + r)) ≤ μ (thickening r A) := by
  have h := (tfae_gaussianIsoperimetricProfile_le_liminf_measure_thickening μ).out 2 3
  exact h.1 (ofReal_gaussianIsoperimetricProfile_le_liminf_of_forall_lipschitzWith hμ) A a r hr ha

end Functional

end TauCeti.Probability
