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

For a Gaussian horizontal law and any vertical probability law, the mass below a profile
is the integral of its vertical cdf against the horizontal Gaussian density. For an even
profile on a symmetric interval and a centered horizontal law, reflection reduces this to
twice the integral over the positive half of the interval.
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

/-- The mass of a hypograph over any measurable horizontal domain, for a Gaussian horizontal
law with nonzero variance and any vertical probability law. The profile only needs to be
a.e.-measurable on the domain. -/
theorem measureReal_prod_gaussianReal_hypograph {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict s)) :
    ((gaussianReal m v).prod ν).real {z : ℝ × ℝ | z.1 ∈ s ∧ z.2 ≤ f z.1} =
      ∫ t in s, cdf ν (f t) * gaussianPDFReal m v t := by
  rw [Measure.real_prod_hypograph _ _ hs
      (hf.mono_ac ((gaussianReal_absolutelyContinuous m hv).restrict s)),
    setIntegral_gaussianReal_eq_setIntegral_smul hv hs]
  simp only [smul_eq_mul, mul_comm]

/-- An even profile on `(-w,w)` has hypograph mass twice its positive-half profile integral,
for a centered Gaussian horizontal law and any vertical probability law. The symmetry and
measurability assumptions are needed only inside that interval. -/
theorem measureReal_prod_gaussianReal_even_hypograph {v : ℝ≥0} (hv : v ≠ 0)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 ≤ w) {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioo (-w) w)))
    (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t) :
    ((gaussianReal 0 v).prod ν).real {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1} =
      2 * ∫ t in 0..w, cdf ν (f t) * gaussianPDFReal 0 v t := by
  rw [measureReal_prod_gaussianReal_hypograph hv measurableSet_Ioo hf,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -w ≤ w)]
  have heq : ∀ t ∈ Ioo (-w) w, f |t| = f t := by
    intro t ht
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
    · rw [abs_of_nonpos ht0, heven t ht]
  calc
    (∫ t in (-w)..w, cdf ν (f t) * gaussianPDFReal 0 v t) =
        ∫ t in (-w)..w, cdf ν (f |t|) * gaussianPDFReal 0 v t :=
      intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun t ht ↦ by
        simp only [heq t ht]
    _ = 2 * ∫ t in 0..w, cdf ν (f |t|) * gaussianPDFReal 0 v t := by
      simpa only [two_smul, two_mul] using intervalIntegral.integral_eq_two_smul_of_even
        (ae_of_all _ fun t ↦ by rw [abs_neg, gaussianPDFReal_zero_neg]) w
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hw] at ht
      simp only [abs_of_nonneg ht.1]

/-- Filling all vertical lines over `(-x,x)` in an even hypograph over `(-w,w)`
leaves the central strip mass and twice the outer profile integral, for a centered Gaussian
horizontal law and any vertical probability law. This includes `x = 0` (the original
hypograph) and `x = w` (the whole strip). -/
theorem measureReal_prod_gaussianReal_filled_hypograph {v : ℝ≥0} (hv : v ≠ 0)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {w x : ℝ} (hx : 0 ≤ x) (hxw : x ≤ w)
    {f : ℝ → ℝ} (hf : AEMeasurable f (volume.restrict (Ioo (-w) w)))
    (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t) :
    ((gaussianReal 0 v).prod ν).real
        ({z : ℝ × ℝ | z.1 ∈ Ioo (-x) x} ∪
          {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1}) =
      2 * (cdf (gaussianReal 0 v) x +
        ∫ t in x..w, cdf ν (f t) * gaussianPDFReal 0 v t) - 1 := by
  let γ := gaussianReal 0 v
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal (μ := 0) hv
  let A := {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1}
  let C := {z : ℝ × ℝ | z.1 ∈ Ioo (-x) x}
  have hsub : Ioo (-x) x ⊆ Ioo (-w) w := Ioo_subset_Ioo (by linarith) hxw
  have hinter : C ∩ A = {z : ℝ × ℝ | z.1 ∈ Ioo (-x) x ∧ z.2 ≤ f z.1} := by
    ext z
    simp only [C, A, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨hz.1, hz.2.2⟩, fun hz ↦ ⟨hz.1, hsub hz.1, hz.2⟩⟩
  have hstrip : (γ.prod ν).real C = 2 * cdf γ x - 1 := by
    have hC : C = Ioo (-x) x ×ˢ (univ : Set ℝ) := by ext z; simp [C]
    have hneg : cdf γ (-x) = 1 - cdf γ x := by
      rw [cdf_gaussianReal_eq_cdf_zero_one 0 hv, cdf_gaussianReal_eq_cdf_zero_one 0 hv,
        sub_zero, sub_zero, neg_div, cdf_gaussianReal_zero_one_neg]
    rw [hC, measureReal_prod_prod, probReal_univ, mul_one, measureReal_congr Ioo_ae_eq_Ioc,
      Measure.measureReal_Ioc_eq_cdf_sub γ (by linarith), hneg]
    ring
  have hmass := measureReal_union_add_inter' (μ := γ.prod ν)
    (s := C) (t := A) (measurableSet_Ioo.preimage measurable_fst)
  rw [hinter, measureReal_prod_gaussianReal_even_hypograph hv hx
      (hf.mono_set hsub) (fun t ht ↦ heven t (hsub ht)),
    measureReal_prod_gaussianReal_even_hypograph hv (hx.trans hxw) hf heven, hstrip] at hmass
  have hf' : AEMeasurable f (volume.restrict (Ioc (-w) w)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hf
  have hi : IntegrableOn (fun t ↦ cdf ν (f t) * gaussianPDFReal 0 v t) (Ioc (-w) w) :=
    (integrable_gaussianPDFReal 0 v).integrableOn.bdd_mul
      ((monotone_cdf ν).measurable.comp_aemeasurable hf').aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2
      (hi.mono_set (Ioc_subset_Ioc (by linarith) hxw)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxw).2
      (hi.mono_set (Ioc_subset_Ioc (by linarith) le_rfl)))
  dsimp only [γ, A, C] at hmass hadd
  linarith

end TauCeti.Probability
