/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Cdf.Hypograph
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Cdf

/-!
# Gaussian masses of planar hypographs

The Gaussian mass below a measurable profile is the integral of its Gaussian cdf
against the horizontal Gaussian density. For an even profile on a symmetric interval,
reflection reduces this to twice the integral over the positive half of the interval.
Filling the vertical lines over a smaller centered interval adds the mass of that strip
and leaves just the outer profile integral. These formulas identify the scalar mass
integrals used in planar Gaussian width–perimeter comparisons with the corresponding sets.

## References

* R. Latała and K. Oleszkiewicz, Gaussian measures of dilatations of convex symmetric
  sets, Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

/-- The Gaussian mass of a hypograph over any measurable horizontal domain. Only the
horizontal variance must be nonzero; the vertical Gaussian may be singular. -/
theorem measureReal_prod_gaussianReal_hypograph {m n : ℝ} {v u : ℝ≥0} (hv : v ≠ 0)
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ} (hf : Measurable f) :
    ((gaussianReal m v).prod (gaussianReal n u)).real
        {z : ℝ × ℝ | z.1 ∈ s ∧ z.2 ≤ f z.1} =
      ∫ t in s, cdf (gaussianReal n u) (f t) * gaussianPDFReal m v t := by
  rw [Measure.real_prod_hypograph _ _ hs hf,
    setIntegral_gaussianReal_eq_setIntegral_smul hv hs]
  simp only [smul_eq_mul, mul_comm]

/-- An even profile on `(-w,w)` has Gaussian hypograph mass twice its positive-half
profile integral. The symmetry assumption is needed only inside that interval. -/
theorem measureReal_prod_gaussianReal_even_hypograph {w : ℝ} (hw : 0 ≤ w)
    {f : ℝ → ℝ} (hf : Measurable f) (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1} =
      2 * ∫ t in 0..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t := by
  rw [measureReal_prod_gaussianReal_hypograph one_ne_zero measurableSet_Ioo hf,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -w ≤ w)]
  have heq : ∀ t ∈ Ioo (-w) w, f |t| = f t := by
    intro t ht
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
    · rw [abs_of_nonpos ht0, heven t ht]
  calc
    (∫ t in (-w)..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t) =
        ∫ t in (-w)..w, cdf (gaussianReal 0 1) (f |t|) * gaussianPDFReal 0 1 t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne w] with t ht1 ht
      rw [uIoc_of_le (by linarith : -w ≤ w)] at ht
      rw [heq t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩]
    _ = 2 * ∫ t in 0..w, cdf (gaussianReal 0 1) (f |t|) * gaussianPDFReal 0 1 t := by
      simpa only [two_smul, two_mul] using intervalIntegral.integral_eq_two_smul_of_even
        (ae_of_all _ fun t ↦ by rw [abs_neg, gaussianPDFReal_zero_neg]) w
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hw] at ht
      simp only [abs_of_nonneg ht.1]

/-- Filling all vertical lines over `(-x,x)` in an even hypograph over `(-w,w)`
leaves the central strip mass and twice the outer profile integral. This includes
`x = 0` (the original hypograph) and `x = w` (the whole strip). -/
theorem measureReal_prod_gaussianReal_filled_hypograph {w x : ℝ} (hx : 0 ≤ x)
    (hxw : x ≤ w) {f : ℝ → ℝ} (hf : Measurable f)
    (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        ({z : ℝ × ℝ | z.1 ∈ Ioo (-x) x} ∪
          {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1}) =
      2 * (cdf (gaussianReal 0 1) x +
        ∫ t in x..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t) - 1 := by
  let γ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  let A := {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1}
  let C := {z : ℝ × ℝ | z.1 ∈ Ioo (-x) x}
  have hsub : Ioo (-x) x ⊆ Ioo (-w) w := Ioo_subset_Ioo (by linarith) hxw
  have hinter : C ∩ A = {z : ℝ × ℝ | z.1 ∈ Ioo (-x) x ∧ z.2 ≤ f z.1} := by
    ext z
    simp only [C, A, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨hz.1, hz.2.2⟩, fun hz ↦ ⟨hz.1, hsub hz.1, hz.2⟩⟩
  have hstrip : (γ.prod γ).real C = 2 * cdf γ x - 1 := by
    have hC : C = Ioo (-x) x ×ˢ (univ : Set ℝ) := by ext z; simp [C]
    have huniv : γ.real univ = 1 := by simp [γ, measureReal_def]
    rw [hC, measureReal_prod_prod, huniv, mul_one, measureReal_congr Ioo_ae_eq_Ioc,
      Measure.measureReal_Ioc_eq_cdf_sub γ (by linarith)]
    rw [cdf_gaussianReal_zero_one_neg]
    ring
  have hmass := measureReal_union_add_inter' (μ := γ.prod γ)
    (s := C) (t := A) (measurableSet_Ioo.preimage measurable_fst)
  rw [hinter, measureReal_prod_gaussianReal_even_hypograph hx hf (fun t ht ↦ heven t (hsub ht)),
    measureReal_prod_gaussianReal_even_hypograph (hx.trans hxw) hf heven, hstrip] at hmass
  have hi := ((integrable_gaussianPDFReal 0 1).bdd_mul
    (((monotone_cdf γ).measurable.comp hf).aestronglyMeasurable)
    (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := 0) (b := x)) (hi.intervalIntegrable (a := x) (b := w))
  dsimp only [γ, A, C, Function.comp_apply] at hmass hadd
  linarith

end TauCeti.Probability
