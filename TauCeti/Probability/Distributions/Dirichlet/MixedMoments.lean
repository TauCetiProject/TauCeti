/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Dirichlet.Density

/-!
# Mixed power moments of the Dirichlet distribution

Products of real powers of Dirichlet coordinates have a Gamma-ratio integral whenever adding
each exponent to its concentration parameter leaves it positive. This includes negative
exponents, and in particular gives every natural mixed moment. These integrals also evaluate
the masses obtained by mixing multinomial laws against a Dirichlet law.

More precisely, weighting the Dirichlet law with concentrations `a` by such a mixed power, without
normalizing, is the Dirichlet law with the shifted concentrations times the mixed moment
(`TauCeti.Probability.withDensity_prod_rpow_dirichletMeasure`). With natural exponents
(`TauCeti.Probability.withDensity_prod_pow_dirichletMeasure`) this is the Dirichlet prior times a
multinomial likelihood, up to the multinomial coefficient: the Dirichlet law is conjugate to the
multinomial law.

The computation uses `dirichletMeasure_eq_map_withDensity_dirichletChartPDF`: multiplication
by a monomial shifts the exponents in the chart density, and the shifted density has mass one, so
the weighted law is a multiple of the shifted law and the integral is its total mass.
No assertion of divergence outside the positive shifted-shape range is made here. On a
one-element coordinate type every mixed power is identically one almost surely, without any
restriction on its exponent.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Multivariate Distributions*, vol. 1,
  2nd ed., Wiley, 2000, Chapter 49.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

section

variable [Nonempty ι]

private theorem dirichletChartPDFReal_mul_prod_rpow [DecidableEq ι]
    {a q : ι → ℝ} (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < a i + q i)
    (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) :
    dirichletChartPDFReal a i₀ x * (∏ i, dirichletChart i₀ x i ^ q i) =
      (Real.Gamma (∑ i, a i) / Real.Gamma (∑ i, (a i + q i)) *
        ∏ i, Real.Gamma (a i + q i) / Real.Gamma (a i)) *
      dirichletChartPDFReal (fun i ↦ a i + q i) i₀ x := by
  by_cases hx : x ∈ dirichletChartRegion i₀
  · have hΓa : (∏ i, Real.Gamma (a i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne'
    have hΓq : (∏ i, Real.Gamma (a i + q i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (hq i)).ne'
    have hΓsum : Real.Gamma (∑ i, (a i + q i)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hq i)
        Finset.univ_nonempty)).ne'
    have hdensity (b : ι → ℝ) : dirichletChartPDFReal b i₀ x =
        (Real.Gamma (∑ i, b i) / ∏ i, Real.Gamma (b i)) *
          ∏ i, dirichletChart i₀ x i ^ (b i - 1) := by
      have hp := Fintype.prod_eq_mul_prod_subtype_ne
        (fun i ↦ dirichletChart i₀ x i ^ (b i - 1)) i₀
      rw [dirichletChartPDFReal_of_mem b hx, hp]
      simp only [dirichletChart_apply_self, dirichletChart_apply_coe]
      ring
    have hpowers : (∏ i, dirichletChart i₀ x i ^ (a i - 1)) *
        (∏ i, dirichletChart i₀ x i ^ q i) =
        ∏ i, dirichletChart i₀ x i ^ (a i + q i - 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Real.rpow_add (dirichletChart_pos hx i)]
      congr 1
      ring
    rw [hdensity a, hdensity (fun i ↦ a i + q i), mul_assoc, hpowers,
      Finset.prod_div_distrib]
    field_simp
  · simp [dirichletChartPDFReal_of_notMem _ hx]

omit [Nonempty ι] in
private theorem dirichletMomentConst_nonneg {a q : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < a i + q i) :
    0 ≤ Real.Gamma (∑ i, a i) / Real.Gamma (∑ i, (a i + q i)) *
      ∏ i, Real.Gamma (a i + q i) / Real.Gamma (a i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  exact mul_nonneg
    (div_nonneg (Real.Gamma_pos_of_pos
      (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)).le
      (Real.Gamma_pos_of_pos
        (Finset.sum_pos (fun i _ ↦ hq i) Finset.univ_nonempty)).le)
    (Finset.prod_nonneg fun i _ ↦ div_nonneg
      (Real.Gamma_pos_of_pos (hq i)).le (Real.Gamma_pos_of_pos (ha i)).le)

omit [Nonempty ι] in
/-- **Tilting a Dirichlet law by a mixed power.** Weighting the Dirichlet law with concentrations
`a` by the mixed real power `∏ i, x i ^ q i`, without normalizing, gives the Dirichlet law with
concentrations `a i + q i`, scaled by the mixed moment of the same power, whenever every shifted
concentration is positive. For an empty coordinate type both sides are zero. -/
theorem withDensity_prod_rpow_dirichletMeasure {a q : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < a i + q i) :
    (dirichletMeasure a).withDensity (fun x ↦ ENNReal.ofReal (∏ i, x i ^ q i)) =
      ENNReal.ofReal (Real.Gamma (∑ i, a i) / Real.Gamma (∑ i, (a i + q i)) *
        ∏ i, Real.Gamma (a i + q i) / Real.Gamma (a i)) •
        dirichletMeasure (fun i ↦ a i + q i) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let i₀ : ι := Classical.arbitrary ι
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (∏ i, x i ^ q i) := by
    fun_prop
  -- In the chart, the weighted density is a constant multiple of the shifted density.
  have heq (x : {i // i ≠ i₀} → ℝ) :
      dirichletChartPDF a i₀ x * ENNReal.ofReal (∏ i, dirichletChart i₀ x i ^ q i) =
        ENNReal.ofReal (Real.Gamma (∑ i, a i) / Real.Gamma (∑ i, (a i + q i)) *
          ∏ i, Real.Gamma (a i + q i) / Real.Gamma (a i)) *
        dirichletChartPDF (fun i ↦ a i + q i) i₀ x := by
    simp only [dirichletChartPDF_eq_ofReal]
    rw [← ENNReal.ofReal_mul (dirichletChartPDFReal_nonneg ha i₀ x),
      dirichletChartPDFReal_mul_prod_rpow ha hq]
    exact ENNReal.ofReal_mul (dirichletMomentConst_nonneg ha hq)
  ext s hs
  have hs' : MeasurableSet (dirichletChart i₀ ⁻¹' s) := measurable_dirichletChart hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul,
    dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
    dirichletMeasure_eq_map_withDensity_dirichletChartPDF hq i₀,
    setLIntegral_map hs hm measurable_dirichletChart,
    Measure.map_apply measurable_dirichletChart hs, withDensity_apply _ hs',
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_dirichletChartPDF a i₀)
      (by fun_prop) hs',
    ← lintegral_const_mul _ (measurable_dirichletChartPDF _ i₀)]
  simp_rw [Pi.mul_apply, heq]

omit [Nonempty ι] in
/-- The nonnegative extended integral of a mixed real power under a Dirichlet law, when every
shifted concentration parameter is positive. For an empty coordinate type both sides are zero. -/
theorem lintegral_prod_rpow_dirichletMeasure {a q : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < a i + q i) :
    ∫⁻ x, ENNReal.ofReal (∏ i, x i ^ q i) ∂dirichletMeasure a =
      ENNReal.ofReal (Real.Gamma (∑ i, a i) / Real.Gamma (∑ i, (a i + q i)) *
        ∏ i, Real.Gamma (a i + q i) / Real.Gamma (a i)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [dirichletMeasure_eq_zero_of_invalid (fun h ↦ (not_nonempty_iff.2 hι) h.1)]
    simp
  have := isProbabilityMeasure_dirichletMeasure hq
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    withDensity_prod_rpow_dirichletMeasure ha hq, smul_apply, measure_univ, smul_eq_mul,
    mul_one]

omit [Nonempty ι] in
private theorem ae_nonneg_prod_rpow_dirichletMeasure {a q : ι → ℝ} :
    0 ≤ᵐ[dirichletMeasure a] fun x ↦ ∏ i, x i ^ q i := by
  filter_upwards [ae_pos_dirichletMeasure (a := a)] with x hx
  exact Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i).le _

omit [Nonempty ι] in
/-- A mixed real power is integrable under a Dirichlet law if each exponent added to its
concentration parameter is positive. Negative exponents are allowed. For invalid parameters or
an empty coordinate type, the measure is zero. -/
theorem integrable_prod_rpow_dirichletMeasure {a q : ι → ℝ}
    (hq : ∀ i, 0 < a i + q i) :
    Integrable (fun x ↦ ∏ i, x i ^ q i) (dirichletMeasure a) := by
  by_cases h : Nonempty ι ∧ ∀ i, 0 < a i
  · let : Nonempty ι := h.1
    have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ ∏ i, x i ^ q i := by fun_prop
    refine ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ae_nonneg_prod_rpow_dirichletMeasure).2 ?_⟩
    rw [lintegral_prod_rpow_dirichletMeasure h.2 hq]
    exact ENNReal.ofReal_lt_top
  · rw [dirichletMeasure_eq_zero_of_invalid h]
    simp

omit [Nonempty ι] in
/-- The mixed real-power moment of a Dirichlet law is the ratio of the original and shifted
normalizing constants. -/
theorem integral_prod_rpow_dirichletMeasure {a q : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < a i + q i) :
    ∫ x, (∏ i, x i ^ q i) ∂dirichletMeasure a =
      Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + ∑ i, q i) *
        ∏ i, Real.Gamma (a i + q i) / Real.Gamma (a i) := by
  rw [integral_eq_lintegral_of_nonneg_ae ae_nonneg_prod_rpow_dirichletMeasure
    (integrable_prod_rpow_dirichletMeasure hq).aestronglyMeasurable,
    lintegral_prod_rpow_dirichletMeasure ha hq,
    ENNReal.toReal_ofReal (dirichletMomentConst_nonneg ha hq), Finset.sum_add_distrib]

omit [Nonempty ι] in
/-- Every natural mixed moment of a Dirichlet law is integrable, including for invalid parameters
or an empty coordinate type, when the measure is zero. -/
theorem integrable_prod_pow_dirichletMeasure (a : ι → ℝ)
    (k : ι → ℕ) : Integrable (fun x ↦ ∏ i, x i ^ k i) (dirichletMeasure a) := by
  by_cases h : Nonempty ι ∧ ∀ i, 0 < a i
  · simpa only [Real.rpow_natCast] using integrable_prod_rpow_dirichletMeasure
      (q := fun i ↦ (k i : ℝ)) (fun i ↦ add_pos_of_pos_of_nonneg (h.2 i) (Nat.cast_nonneg _))
  · rw [dirichletMeasure_eq_zero_of_invalid h]
    simp

omit [Nonempty ι] in
/-- Natural mixed moments of a Dirichlet law, including the zeroth moment. -/
theorem integral_prod_pow_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    ∫ x, (∏ i, x i ^ k i) ∂dirichletMeasure a =
      Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + ∑ i, (k i : ℝ)) *
        ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i) := by
  simpa only [Real.rpow_natCast] using integral_prod_rpow_dirichletMeasure ha
    (q := fun i ↦ (k i : ℝ)) (fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _))

omit [Nonempty ι] in
/-- Weighting a Dirichlet law by a natural mixed power `∏ i, x i ^ k i`, without normalizing,
gives the Dirichlet law with concentrations `a i + k i`, scaled by the natural mixed moment. -/
theorem withDensity_prod_pow_dirichletMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    (dirichletMeasure a).withDensity (fun x ↦ ENNReal.ofReal (∏ i, x i ^ k i)) =
      ENNReal.ofReal (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + ∑ i, (k i : ℝ)) *
        ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i)) •
        dirichletMeasure (fun i ↦ a i + k i) := by
  simpa only [Real.rpow_natCast, Finset.sum_add_distrib] using
    withDensity_prod_rpow_dirichletMeasure ha (q := fun i ↦ (k i : ℝ))
      (fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _))

end

/-- On a one-coordinate Dirichlet law every real mixed power is integrable, even when the
shifted concentration parameter is nonpositive. For invalid parameters, the measure is zero. -/
theorem integrable_prod_rpow_dirichletMeasure_of_card_eq_one {a : ι → ℝ}
    (hcard : Fintype.card ι = 1) (q : ι → ℝ) :
    Integrable (fun x ↦ ∏ i, x i ^ q i) (dirichletMeasure a) := by
  by_cases h : Nonempty ι ∧ ∀ i, 0 < a i
  · rw [dirichletMeasure_eq_dirac_of_card_eq_one h.2 hcard]
    exact integrable_dirac (by simp)
  · rw [dirichletMeasure_eq_zero_of_invalid h]
    simp

/-- On a one-coordinate Dirichlet law every mixed real-power moment is one, with no
restriction on the exponent. -/
theorem integral_prod_rpow_dirichletMeasure_of_card_eq_one {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hcard : Fintype.card ι = 1) (q : ι → ℝ) :
    ∫ x, (∏ i, x i ^ q i) ∂dirichletMeasure a = 1 := by
  rw [dirichletMeasure_eq_dirac_of_card_eq_one ha hcard]
  simp

end TauCeti.Probability
