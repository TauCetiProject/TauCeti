/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.Hellinger.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Data processing for the Hellinger integral

For finite measures `P` and `Q` and a map `g` that is almost everywhere measurable for `P`
and `Q`, the Hellinger integral of order `α`
does not increase under `g` when `α ≥ 1` or `α ≤ 0`, and does not decrease when `0 ≤ α ≤ 1`.
For a Markov kernel `κ` and σ-finite `P` and `Q`, the joint laws `P ⊗ₘ κ` and `Q ⊗ₘ κ` have the
Hellinger integral of `P` and `Q`.

For `α > 1` and `P ≪ Q`, the Hellinger integral is `∫⁻ (dP/dQ)^α dQ`. If this integral is
infinite, the inequality is trivial. If it is finite, `(dP/dQ)^α` is `Q`-integrable, the
Hellinger integral is the real integral `∫ (dP/dQ)^α dQ`
(`TauCeti.hellingerIntegral_eq_ofReal_integral`), and Jensen's inequality for the convex function
`t ↦ t^α` (`ConvexOn.integral_comp_rnDeriv_map_le`) gives the inequality.
For `0 ≤ α < 1`, the Hellinger integral only sees the part `Q.withDensity (dP/dQ)` of `P` that
is absolutely continuous with respect to `Q`. Jensen's inequality for the convex function `t ↦ -t^α`
applies to that part, and the Hellinger integral is monotone in the first measure
(`TauCeti.hellingerIntegral_mono_left`). Orders `α ≤ 0` reduce to the order `1 - α ≥ 1` by
skew symmetry.

## Main statements

* `TauCeti.hellingerIntegral_one_map`: the Hellinger integral of order `1` does not change under
  a map.
* `TauCeti.hellingerIntegral_map_le`: `H_α(P.map g, Q.map g) ≤ H_α(P, Q)` for `1 ≤ α`.
* `TauCeti.hellingerIntegral_map_le_of_nonpos`: the same for `α ≤ 0`.
* `TauCeti.hellingerIntegral_le_hellingerIntegral_map`: `H_α(P, Q) ≤ H_α(P.map g, Q.map g)` for
  `0 ≤ α ≤ 1`.
* `TauCeti.hellingerAffinity_le_hellingerAffinity_map`: the case `α = 1/2` for the Hellinger
  affinity.
* `TauCeti.hellingerIntegral_compProd_left`: `H_α(P ⊗ₘ κ, Q ⊗ₘ κ) = H_α(P, Q)` for σ-finite `P`
  and `Q` and a Markov kernel `κ`.
* `TauCeti.hellingerIntegral_map_of_eq_withDensity_comp`: `H_α(P.map g, Q.map g) = H_α(P, Q)` for
  every `α`, if `P` and `Q` have the densities `p ∘ g` and `q ∘ g` with respect to a measure `μ`,
  the images of `P` and `Q` under `g` are σ-finite, and `g`, `p` and `q` are almost everywhere
  measurable, `g` for `μ`, and `p` and `q` for the image of `μ`.
* `MeasurableEmbedding.hellingerIntegral_map`: a measurable embedding preserves the Hellinger
  integral.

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

/-- A map through which the densities factor preserves the Hellinger integral, for every order `α`:
if `P` and `Q` have the densities `p ∘ g` and `q ∘ g` with respect to `μ`, then
`H_α(P.map g, Q.map g) = H_α(P, Q)`. The images of `P` and `Q` under `g` are assumed σ-finite, `g`
almost everywhere measurable for `μ`, and `p` and `q` almost everywhere measurable for the image of
`μ`. Nothing is assumed on `μ`: the proof replaces it by its multiple with the density
`(p + q) ∘ g`, which is `P + Q`. -/
theorem hellingerIntegral_map_of_eq_withDensity_comp {P Q μ : Measure X} {g : X → Y}
    [SigmaFinite (P.map g)] [SigmaFinite (Q.map g)] {p q : Y → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hP : P = μ.withDensity (p ∘ g)) (hQ : Q = μ.withDensity (q ∘ g))
    (hp : AEMeasurable p (μ.map g)) (hq : AEMeasurable q (μ.map g)) (α : ℝ) :
    hellingerIntegral α (P.map g) (Q.map g) = hellingerIntegral α P Q := by
  have hh : AEMeasurable (p + q) (μ.map g) := hp.add hq
  have hρ := Measure.map_withDensity_comp hg hh
  set ρ := μ.withDensity ((p + q) ∘ g)
  have hgρ : AEMeasurable g ρ := hg.withDensity _
  have : SigmaFinite ((μ.map g).withDensity (p + q)) := by
    have hadd : (μ.map g).withDensity (p + q) = P.map g + Q.map g := by
      ext s hs
      rw [hP, hQ, Measure.map_withDensity_comp hg hp, Measure.map_withDensity_comp hg hq,
        add_apply]
      simp only [withDensity_apply _ hs, Pi.add_apply]
      exact lintegral_add_left' hp.restrict _
    exact hadd ▸ inferInstance
  have : SigmaFinite (ρ.map g) := hρ ▸ ‹_›
  have : SigmaFinite ρ := .of_map ρ hgρ ‹_›
  -- A density `f ∘ g` with respect to `μ` becomes `(f / (p + q)) ∘ g` with respect to `ρ`.
  have hd {f : Y → ℝ≥0∞} (hf : AEMeasurable f (μ.map g)) (hle : f ≤ p + q) :
      μ.withDensity (f ∘ g) = ρ.withDensity ((f / (p + q)) ∘ g) :=
    eq_withDensity_div_of_eq_withDensity_mul (h := 1) (hf.comp_aemeasurable hg)
      (hh.comp_aemeasurable hg) aemeasurable_const
      (Measure.absolutelyContinuous_of_le (withDensity_mono (.of_forall fun x ↦ hle (g x))))
      (by simp [Function.comp_def]) (by simp [ρ, Function.comp_def])
  have hac {f : Y → ℝ≥0∞} (hf : AEMeasurable f (μ.map g)) : AEMeasurable f (ρ.map g) :=
    hf.mono_ac (hρ ▸ withDensity_absolutelyContinuous _ _)
  have : SigmaFinite P := .of_map P (hP ▸ hg.withDensity (p ∘ g)) ‹_›
  have : SigmaFinite Q := .of_map Q (hQ ▸ hg.withDensity (q ∘ g)) ‹_›
  replace hP := hP.trans (hd hp le_self_add)
  replace hQ := hQ.trans (hd hq le_add_self)
  replace hp := hac (hp.div hh)
  replace hq := hac (hq.div hh)
  rw [hellingerIntegral_eq_lintegral_of_eq_withDensity
      (hP ▸ Measure.map_withDensity_comp hgρ hp) (hQ ▸ Measure.map_withDensity_comp hgρ hq) hp hq,
    hellingerIntegral_eq_lintegral_of_eq_withDensity hP hQ (hp.comp_aemeasurable hgρ)
      (hq.comp_aemeasurable hgρ),
    lintegral_map' (f := fun y ↦ (p / (p + q)) y ^ α * (q / (p + q)) y ^ (1 - α)) (by fun_prop) hgρ]
  simp only [Function.comp_apply]

/-- For σ-finite measures `P` and `Q` and a Markov kernel `κ`, the joint laws `P ⊗ₘ κ` and
`Q ⊗ₘ κ` have the Hellinger integral of `P` and `Q`: the density of `P ⊗ₘ κ` with respect to
`(P + Q) ⊗ₘ κ` is the density of `P` with respect to `P + Q`, composed with `Prod.fst`. -/
@[simp]
theorem hellingerIntegral_compProd_left (α : ℝ) (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ κ) = hellingerIntegral α P Q := by
  have hd {R : Measure X} [SigmaFinite R] (hR : R ≪ P + Q) :
      R ⊗ₘ κ = ((P + Q) ⊗ₘ κ).withDensity (R.rnDeriv (P + Q) ∘ Prod.fst) := by
    rw [Function.comp_def, ← Measure.withDensity_compProd (R.measurable_rnDeriv _),
      Measure.withDensity_rnDeriv_eq _ _ hR]
  have hfst (R : Measure X) [SigmaFinite R] : (R ⊗ₘ κ).map Prod.fst = R := by
    rw [← Measure.fst, Measure.fst_compProd]
  have h (R : Measure X) [SigmaFinite R] : SigmaFinite ((R ⊗ₘ κ).map Prod.fst) := by rwa [hfst]
  simpa only [hfst] using (hellingerIntegral_map_of_eq_withDensity_comp
    measurable_fst.aemeasurable (hd (Measure.absolutelyContinuous_self_add P Q))
    (hd (Measure.absolutelyContinuous_add_self P Q)) (P.measurable_rnDeriv _).aemeasurable
    (Q.measurable_rnDeriv _).aemeasurable α).symm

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

/-- **Data processing** for the Hellinger affinity: a map that is almost everywhere measurable for
finite measures `P` and `Q` does not decrease their affinity. -/
theorem hellingerAffinity_le_hellingerAffinity_map
    (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    hellingerAffinity P Q ≤ hellingerAffinity (P.map g) (Q.map g) := by
  rw [hellingerAffinity_eq_toReal_hellingerIntegral, hellingerAffinity_eq_toReal_hellingerIntegral]
  exact ENNReal.toReal_mono (hellingerIntegral_lt_top (by norm_num) (by norm_num)).ne
    (hellingerIntegral_le_hellingerIntegral_map (by norm_num) (by norm_num) hgP hgQ)

end TauCeti

namespace MeasurableEmbedding

open TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {g : X → Y}

/-- Pushing two σ-finite measures forward along a measurable embedding preserves their Hellinger
integral, for every order. -/
theorem hellingerIntegral_map (hg : MeasurableEmbedding g) (α : ℝ) (P Q : Measure X)
    [SigmaFinite P] [SigmaFinite Q] :
    hellingerIntegral α (P.map g) (Q.map g) = hellingerIntegral α P Q := by
  rw [hellingerIntegral_def, hellingerIntegral_def, ← Measure.map_add _ _ hg.measurable,
    hg.lintegral_map]
  refine lintegral_congr_ae ?_
  filter_upwards [hg.rnDeriv_map P (P + Q), hg.rnDeriv_map Q (P + Q)] with x hP hQ
  rw [hP, hQ]

end MeasurableEmbedding
