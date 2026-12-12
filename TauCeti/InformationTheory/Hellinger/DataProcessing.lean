/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.Hellinger.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# Data processing for the Hellinger integral

For finite measures `P` and `Q` and a map `g` that is almost everywhere measurable for `P`
and `Q`, the Hellinger integral of order `α`
does not increase under `g` when `α ≥ 1` or `α ≤ 0`, and does not decrease when `0 ≤ α ≤ 1`.
For a Markov kernel `κ`, the joint laws `P ⊗ₘ κ` and `Q ⊗ₘ κ` have the Hellinger integral of
`P` and `Q`.

For `α > 1` and `P ≪ Q`, the Hellinger integral is `∫ (dP/dQ)^α dQ`, and Jensen's inequality for
the convex function `t ↦ t^α` (`ConvexOn.integral_comp_rnDeriv_map_le`) gives the inequality. For
`0 ≤ α < 1`, the Hellinger integral only sees the part `Q.withDensity (dP/dQ)` of `P` that is
absolutely continuous with respect to `Q`. Jensen's inequality for the convex function `t ↦ -t^α`
applies to that part, and the Hellinger integral is monotone in the first measure
(`TauCeti.hellingerIntegral_mono_left`). Orders `α ≤ 0` reduce to the order `1 - α ≥ 1` by
skew symmetry.

## Main statements

* `TauCeti.hellingerIntegral_mono_left`: for `0 ≤ α`, the Hellinger integral is monotone in
  the first measure.
* `TauCeti.integrable_toReal_rnDeriv_rpow`, `TauCeti.hellingerIntegral_eq_ofReal_integral`: a
  finite Hellinger integral is the real integral `∫ (dP/dQ)^α dQ` for `0 ≤ α`, if `α < 1` or
  `P ≪ Q`.
* `TauCeti.hellingerIntegral_eq_zero_iff_of_one_le`: for `α ≥ 1`, the Hellinger integral
  vanishes exactly when `P = 0`.
* `TauCeti.hellingerIntegral_one_map`: the Hellinger integral of order `1` does not change under
  a map.
* `TauCeti.hellingerIntegral_map_le`: `H_α(P.map g, Q.map g) ≤ H_α(P, Q)` for `1 ≤ α`.
* `TauCeti.hellingerIntegral_map_le_of_nonpos`: the same for `α ≤ 0`.
* `TauCeti.hellingerIntegral_le_hellingerIntegral_map`: `H_α(P, Q) ≤ H_α(P.map g, Q.map g)` for
  `0 ≤ α ≤ 1`.
* `TauCeti.hellingerIntegral_compProd_left`: `H_α(P ⊗ₘ κ, Q ⊗ₘ κ) = H_α(P, Q)` for a Markov
  kernel `κ`.

## References

* Tim van Erven and Peter Harremoës, *Rényi divergence and Kullback-Leibler divergence*,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 1, p. 4, and Example 2, p. 5 (data processing for the Rényi divergence).
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {α : ℝ}

/-- For `0 ≤ α`, the Hellinger integral is monotone in the first measure: `P₁ ≤ P₂` gives
`H_α(P₁, Q) ≤ H_α(P₂, Q)`. -/
theorem hellingerIntegral_mono_left {P₁ P₂ Q : Measure X} [SigmaFinite P₂] [SigmaFinite Q]
    (hα : 0 ≤ α) (h : P₁ ≤ P₂) : hellingerIntegral α P₁ Q ≤ hellingerIntegral α P₂ Q := by
  have := Measure.sigmaFinite_of_le P₂ h
  have hP₂ := Measure.absolutelyContinuous_self_add P₂ Q
  have hQ := Measure.absolutelyContinuous_add_self P₂ Q
  rw [hellingerIntegral_eq_lintegral ((Measure.absolutelyContinuous_of_le h).trans hP₂) hQ,
    hellingerIntegral_eq_lintegral hP₂ hQ]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.rnDeriv_le_rnDeriv_of_le (ν := P₂ + Q) h] with x hx
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hx hα) zero_le

/-- If the Hellinger integral of σ-finite measures is finite, then `(dP/dQ)^α` is `Q`-integrable
as a real function. -/
theorem integrable_toReal_rnDeriv_rpow {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    (hH : hellingerIntegral α P Q ≠ ∞) :
    Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ α) Q := by
  rcases lt_trichotomy α 1 with hα | rfl | hα
  · rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα)] at hH
    simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top ((P.measurable_rnDeriv Q).pow_const α).aemeasurable hH
  · have : IsFiniteMeasure P := ⟨(hellingerIntegral_one P Q ▸ hH).lt_top⟩
    simpa only [Real.rpow_one] using Measure.integrable_toReal_rnDeriv
  · have hPQ : P ≪ Q := by
      by_contra hPQ
      exact hH (hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ)
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr hPQ)] at hH
    simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top ((P.measurable_rnDeriv Q).pow_const α).aemeasurable hH

/-- For `α ≥ 1`, the Hellinger integral of σ-finite measures vanishes exactly when `P = 0`. -/
theorem hellingerIntegral_eq_zero_iff_of_one_le {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] (hα : 1 ≤ α) : hellingerIntegral α P Q = 0 ↔ P = 0 := by
  rcases hα.eq_or_lt with rfl | hα
  · rw [hellingerIntegral_one, Measure.measure_univ_eq_zero]
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hPQ : P ≪ Q := by
      by_contra hPQ
      rw [hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ] at h
      exact ENNReal.top_ne_zero h
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr hPQ),
      lintegral_eq_zero_iff ((P.measurable_rnDeriv Q).pow_const α)] at h
    refine Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hPQ
      ((Measure.rnDeriv_eq_zero P Q).mp ?_)
    filter_upwards [h] with x hx
    simpa [ENNReal.rpow_eq_zero_iff, hα0, hα0.not_gt] using hx
  · subst h
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr (.zero Q)),
      lintegral_eq_zero_iff ((Measure.measurable_rnDeriv 0 Q).pow_const α)]
    filter_upwards [Measure.rnDeriv_zero Q] with x hx
    simp [hx, ENNReal.zero_rpow_of_pos hα0]

/-- If `0 ≤ α`, if `α < 1` or `P ≪ Q`, and if `(dP/dQ)^α` is `Q`-integrable, then the Hellinger
integral is `ENNReal.ofReal` of the real integral `∫ (dP/dQ)^α dQ`. -/
theorem hellingerIntegral_eq_ofReal_integral {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] (hα : 0 ≤ α) (h : α < 1 ∨ P ≪ Q)
    (hint : Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ α) Q) :
    hellingerIntegral α P Q = ENNReal.ofReal (∫ x, (P.rnDeriv Q x).toReal ^ α ∂Q) := by
  rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow h, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [P.rnDeriv_lt_top Q] with x hx
  rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hα hx.ne)]

/-- For finite measures `P` and `Q` and a Markov kernel `κ`, the joint laws `P ⊗ₘ κ` and
`Q ⊗ₘ κ` have the Hellinger integral of `P` and `Q`: the density of `P ⊗ₘ κ` with respect to
`(P + Q) ⊗ₘ κ` is the density of `P` with respect to `P + Q`, composed with `Prod.fst`. -/
theorem hellingerIntegral_compProd_left (α : ℝ) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ κ) = hellingerIntegral α P Q := by
  rw [hellingerIntegral_def, hellingerIntegral_def, ← Measure.compProd_add_left]
  calc ∫⁻ z, (P ⊗ₘ κ).rnDeriv ((P + Q) ⊗ₘ κ) z ^ α * (Q ⊗ₘ κ).rnDeriv ((P + Q) ⊗ₘ κ) z ^ (1 - α)
        ∂((P + Q) ⊗ₘ κ)
      = ∫⁻ z, P.rnDeriv (P + Q) z.1 ^ α * Q.rnDeriv (P + Q) z.1 ^ (1 - α) ∂((P + Q) ⊗ₘ κ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd_left P (P + Q) κ,
          rnDeriv_measure_compProd_left Q (P + Q) κ] with z hPz hQz
        rw [hPz, hQz]
    _ = ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q) := by
        rw [Measure.lintegral_compProd (by fun_prop)]
        simp only [lintegral_const, measure_univ, mul_one]

variable {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] {g : X → Y}

/-- At order `1`, the Hellinger integral of finite measures does not change under a map that is
almost everywhere measurable for `P`: both sides are the total mass of `P`. -/
theorem hellingerIntegral_one_map (hgP : AEMeasurable g P) :
    hellingerIntegral 1 (P.map g) (Q.map g) = hellingerIntegral 1 P Q := by
  rw [hellingerIntegral_one, hellingerIntegral_one,
    Measure.map_apply_of_aemeasurable hgP MeasurableSet.univ, preimage_univ]

/-- **Data processing** for the Hellinger integral of order `α ≥ 1`: a map that is almost
everywhere measurable for `P` and `Q` does not increase it, `H_α(P.map g, Q.map g) ≤ H_α(P, Q)`
for finite measures `P` and `Q`. -/
theorem hellingerIntegral_map_le (hα : 1 ≤ α) (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    hellingerIntegral α (P.map g) (Q.map g) ≤ hellingerIntegral α P Q := by
  rcases hα.eq_or_lt with rfl | hα
  · exact (hellingerIntegral_one_map hgP).le
  -- Replace `g` by a measurable map that agrees with it almost everywhere for `P + Q`.
  obtain ⟨g', hg, hgg'⟩ := hgP.add_measure hgQ
  rw [Measure.map_congr ((Measure.absolutelyContinuous_self_add P Q).ae_le hgg'),
    Measure.map_congr ((Measure.absolutelyContinuous_add_self P Q).ae_le hgg')]
  by_cases hPQ : P ≪ Q
  swap
  · rw [hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ]
    exact le_top
  by_cases hH : hellingerIntegral α P Q = ∞
  · rw [hH]
    exact le_top
  have hint := integrable_toReal_rnDeriv_rpow hH
  have hcont := Real.continuous_rpow_const (q := α) (by linarith)
  have hcvx := convexOn_rpow hα.le
  rw [hellingerIntegral_eq_ofReal_integral (by linarith) (.inr (hPQ.map hg))
      (ConvexOn.integrable_comp_rnDeriv_map hPQ hg hcont.stronglyMeasurable hcvx
        hcont.continuousWithinAt hint),
    hellingerIntegral_eq_ofReal_integral (by linarith) (.inr hPQ) hint]
  exact ENNReal.ofReal_le_ofReal
    (ConvexOn.integral_comp_rnDeriv_map_le hcvx hPQ hg hcont.stronglyMeasurable
      hcont.continuousWithinAt hint)

/-- **Data processing** for the Hellinger integral of order `α ≤ 0`: a map that is almost
everywhere measurable for `P` and `Q` does not increase it, `H_α(P.map g, Q.map g) ≤ H_α(P, Q)`
for finite measures `P` and `Q`. -/
theorem hellingerIntegral_map_le_of_nonpos (hα : α ≤ 0) (hgP : AEMeasurable g P)
    (hgQ : AEMeasurable g Q) :
    hellingerIntegral α (P.map g) (Q.map g) ≤ hellingerIntegral α P Q := by
  have h := hellingerIntegral_map_le (α := 1 - α) (by linarith) hgQ hgP
  rwa [hellingerIntegral_one_sub, hellingerIntegral_one_sub] at h

/-- The case `P ≪ Q` of `hellingerIntegral_le_hellingerIntegral_map`, for `0 ≤ α < 1`: Jensen's
inequality for the convex function `t ↦ -t^α`. -/
private lemma hellingerIntegral_le_hellingerIntegral_map_of_absolutelyContinuous (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hPQ : P ≪ Q) (hg : Measurable g) :
    hellingerIntegral α P Q ≤ hellingerIntegral α (P.map g) (Q.map g) := by
  have hint := integrable_toReal_rnDeriv_rpow
    (hellingerIntegral_lt_top (P := P) (Q := Q) hα0 hα1.le).ne
  have hint' := integrable_toReal_rnDeriv_rpow (P := P.map g) (Q := Q.map g)
    (hellingerIntegral_lt_top hα0 hα1.le).ne
  have hcont := (Real.continuous_rpow_const (q := α) hα0).neg
  have hJ := ConvexOn.integral_comp_rnDeriv_map_le (Real.concaveOn_rpow hα0 hα1.le).neg hPQ hg
    hcont.stronglyMeasurable hcont.continuousWithinAt hint.neg
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at hJ
  rw [hellingerIntegral_eq_ofReal_integral hα0 (.inl hα1) hint,
    hellingerIntegral_eq_ofReal_integral hα0 (.inl hα1) hint']
  exact ENNReal.ofReal_le_ofReal hJ

/-- **Data processing** for the Hellinger integral of order `0 ≤ α ≤ 1`: a map that is almost
everywhere measurable for `P` and `Q` does not decrease it,
`H_α(P, Q) ≤ H_α(P.map g, Q.map g)` for finite measures `P` and `Q`. -/
theorem hellingerIntegral_le_hellingerIntegral_map (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    hellingerIntegral α P Q ≤ hellingerIntegral α (P.map g) (Q.map g) := by
  rcases hα1.eq_or_lt with rfl | hα1
  · exact (hellingerIntegral_one_map hgP).ge
  -- Replace `g` by a measurable map that agrees with it almost everywhere for `P + Q`.
  obtain ⟨g', hg, hgg'⟩ := hgP.add_measure hgQ
  rw [Measure.map_congr ((Measure.absolutelyContinuous_self_add P Q).ae_le hgg'),
    Measure.map_congr ((Measure.absolutelyContinuous_add_self P Q).ae_le hgg')]
  -- Only the part `Q.withDensity (dP/dQ)` of `P` that is absolutely continuous with respect to
  -- `Q` contributes to the Hellinger integral of order `α < 1`.
  calc hellingerIntegral α P Q = hellingerIntegral α (Q.withDensity (P.rnDeriv Q)) Q := by
        rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα1),
          hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα1)]
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_withDensity Q (P.measurable_rnDeriv Q)] with x hx
        rw [hx]
    _ ≤ hellingerIntegral α ((Q.withDensity (P.rnDeriv Q)).map g') (Q.map g') :=
        hellingerIntegral_le_hellingerIntegral_map_of_absolutelyContinuous hα0 hα1
          (withDensity_absolutelyContinuous Q _) hg
    _ ≤ hellingerIntegral α (P.map g') (Q.map g') :=
        hellingerIntegral_mono_left hα0 (Measure.map_mono (Measure.withDensity_rnDeriv_le P Q) hg)

end TauCeti
