/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Basic properties of Kullback–Leibler divergence

This file records general-purpose properties of log-likelihood ratios and Kullback–Leibler
divergence.

The quadratic bound for eventwise close measures is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/Privacy/Basic.lean`.

## Main results

* `MeasureTheory.Measure.llr_eq_log_real_div_real_singleton`: on a singleton of
  nonzero finite reference mass, the log-likelihood ratio is the logarithm of the quotient of
  the two real singleton masses.
* `MeasureTheory.Measure.klDiv_map_of_leftInverse`: relative entropy between σ-finite measures is
  invariant under a measurable map with a measurable left inverse.
* `MeasureTheory.Measure.klDiv_map_measurableEquiv`: relative entropy between σ-finite measures
  is invariant under a measurable equivalence.
* `MeasureTheory.Measure.klDiv_withDensity_ofReal_ne_top`: for a σ-finite measure `μ` and an
  a.e. measurable density `h` with `h log h` integrable, `klDiv (μ.withDensity (ofReal ∘ h)) μ`
  is finite.
* `MeasureTheory.Measure.toReal_klDiv_withDensity_ofReal`: the relative entropy of the measure
  with an a.e. nonnegative integrable real density `h` with respect to a finite measure is the
  integral of `InformationTheory.klFun ∘ h`.
* `MeasureTheory.Measure.klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le`: finite
  measures with `|μ A - ν A| ≤ δ ν A` for all measurable `A` have `klDiv μ ν ≤ δ² ν univ`.
* `TauCeti.absolutelyContinuous_of_mul_klDiv_add_mul_klDiv_ne_top`: if a combination of `klDiv μ ν`
  and `klDiv μ ρ` with nonzero coefficients is finite, then `μ ≪ ν` and `μ ≪ ρ`.
* `TauCeti.integrable_llr_of_ae_le`: for finite measures `μ ≪ ν`, the log-likelihood ratio
  `llr μ ν` is `μ`-integrable as soon as it is bounded above by a `μ`-integrable function.
* `TauCeti.klDiv_ne_top_of_le_smul`: for finite measures with `μ ≤ c • ν`, the relative entropy
  `klDiv μ ν` is finite.
* `TauCeti.klDiv_smul_right_eq_top_iff`: for a finite measure `μ` and `c ≠ 0, ∞`, the relative
  entropy `klDiv μ (c • ν)` is infinite if and only if `klDiv μ ν` is.
* `TauCeti.klDiv_inv_smul_ne_top`: for finite measures `μ ≪ ν` with `llr ν μ` integrable under
  `μ`, the relative entropy of `μ` from the scaled measure `(ν univ)⁻¹ • ν` is finite.
* `TauCeti.klDiv_le_klDiv_add_ofReal_log_mul_of_le_smul`: for a finite measure `ν` and a measure `ρ`
  of at most the same mass with `ν ≤ c • ρ`, `klDiv μ ρ ≤ klDiv μ ν + log c * μ univ`.
* `TauCeti.klDiv_le_ofReal_log_of_le_smul`: for probability measures with `μ ≤ c • ν`, the
  relative entropy `klDiv μ ν` is at most `log c`.
* `TauCeti.integral_klFun_comp`: under a finite measure, `∫ klFun ∘ h` is
  `∫ h log h + μ(univ) - ∫ h` when `h` is a.e. strongly measurable and `h log h` is integrable.

## Provenance

`TauCeti.klDiv_le_klDiv_add_ofReal_log_mul_of_le_smul` is adapted from LMLExplore
(https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/InformationTheory/KullbackLeibler/Mixture.lean`, declaration
`InformationTheory.klDiv_le_klDiv_add_log_inv_mul_of_smul_le`. The constant `c` is the inverse
of the one in LMLExplore, the measure `μ` need not be finite, and the proof compares the densities
with respect to `μ` instead of using an extended-real version of the relative entropy.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- On a singleton of nonzero finite reference mass, the log-likelihood ratio is the
logarithm of the quotient of the two real singleton masses. -/
theorem llr_eq_log_real_div_real_singleton (π R : Measure α) [π.HaveLebesgueDecomposition R]
    (x : α)
    (hR : R {x} ≠ 0) (hRtop : R {x} ≠ ∞) :
    llr π R x = Real.log (π.real {x} / R.real {x}) := by
  rw [llr, rnDeriv_eq_measure_singleton_div hR hRtop, ENNReal.toReal_div]
  rw [Measure.real, Measure.real]

/-- Relative entropy between σ-finite measures is invariant under a measurable map `f` with a
measurable left inverse `g`: the density of `μ.map f` with respect to `ν.map f` is that of `μ` with
respect to `ν`, composed with `g`. The range of `f` need not be measurable. -/
theorem klDiv_map_of_leftInverse (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    {f : α → β} {g : β → α} (hf : Measurable f) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) : klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  have hmap (ρ : Measure α) : (ρ.map f).map g = ρ := by rw [map_map hg hf, hgf.id, map_id]
  by_cases hac : μ ≪ ν
  swap
  · refine (klDiv_of_not_ac hac).symm ▸ klDiv_of_not_ac fun h ↦ hac ?_
    simpa only [hmap] using h.map hg
  have : SigmaFinite (ν.map f) := .of_map _ hg.aemeasurable (by rwa [hmap])
  have hdens : Measurable fun y ↦ μ.rnDeriv ν (g y) := (measurable_rnDeriv μ ν).comp hg
  have hwd : μ.map f = (ν.map f).withDensity fun y ↦ μ.rnDeriv ν (g y) := by
    ext s hs
    rw [map_apply hf hs, withDensity_apply _ hs, setLIntegral_map hs hdens hf]
    simp only [hgf _, setLIntegral_rnDeriv hac]
  have hllr : (fun x ↦ llr (μ.map f) (ν.map f) (f x)) =ᵐ[μ] llr μ ν := by
    have hrn := rnDeriv_withDensity (ν.map f) hdens
    rw [← hwd] at hrn
    filter_upwards [hac.ae_le (ae_of_ae_map hf.aemeasurable hrn)] with x hx
    simp only [llr, hx, hgf x]
  have hmeas := (measurable_llr (μ.map f) (ν.map f)).aestronglyMeasurable (μ := μ.map f)
  have hint : Integrable (llr (μ.map f) (ν.map f)) (μ.map f) ↔ Integrable (llr μ ν) μ := by
    rw [integrable_map_measure hmeas hf.aemeasurable]
    exact integrable_congr hllr
  by_cases hi : Integrable (llr μ ν) μ
  · rw [klDiv_of_ac_of_integrable (hac.map hf) (hint.2 hi), klDiv_of_ac_of_integrable hac hi,
      integral_map hf.aemeasurable hmeas, integral_congr_ae hllr]
    simp [measureReal_def, map_apply hf]
  · rw [klDiv_of_not_integrable hi, klDiv_of_not_integrable (mt hint.1 hi)]

/-- Relative entropy between σ-finite measures is invariant under a measurable equivalence. -/
theorem klDiv_map_measurableEquiv (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (e : α ≃ᵐ β) : klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  klDiv_map_of_leftInverse μ ν e.measurable e.symm.measurable e.symm_apply_apply

/-- For a σ-finite measure `μ` and an a.e. measurable real density `h` with `h log h` integrable,
the relative entropy `klDiv (μ.withDensity (ENNReal.ofReal ∘ h)) μ` is finite. -/
theorem klDiv_withDensity_ofReal_ne_top {μ : Measure α} [SigmaFinite μ] {h : α → ℝ}
    (hm : AEMeasurable h μ) (hlog : Integrable (fun x ↦ h x * Real.log (h x)) μ) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ ≠ ∞ := by
  have hac := withDensity_absolutelyContinuous μ fun x ↦ ENNReal.ofReal (h x)
  refine InformationTheory.klDiv_ne_top hac ((integrable_rnDeriv_mul_log_iff hac).1 ?_)
  have hpos : Integrable (fun x ↦ max (h x) 0 * Real.log (max (h x) 0)) μ := by
    refine hlog.norm.mono'
      (Real.continuous_mul_log.comp_aestronglyMeasurable
        (hm.aestronglyMeasurable.sup aestronglyMeasurable_const))
      (.of_forall fun x ↦ ?_)
    rcases le_total (h x) 0 with hx | hx
    · simp only [max_eq_right hx, zero_mul, norm_zero, norm_nonneg]
    · simp [max_eq_left hx]
  refine hpos.congr ?_
  filter_upwards [rnDeriv_withDensity₀ μ hm.ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal']

/-- The relative entropy of the measure with an a.e. nonnegative integrable real density `h` with
respect to a finite measure `μ` is `∫ (h log h + 1 - h) dμ`, the integral of
`InformationTheory.klFun ∘ h`. When this integral diverges, both sides are `0`. -/
theorem toReal_klDiv_withDensity_ofReal {μ : Measure α} [IsFiniteMeasure μ] {h : α → ℝ}
    (hh : 0 ≤ᵐ[μ] h) (hhi : Integrable h μ) :
    (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ).toReal = ∫ x, klFun (h x) ∂μ := by
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) :=
    isFiniteMeasure_withDensity_ofReal hhi.2
  rw [toReal_klDiv_eq_integral_klFun (withDensity_absolutelyContinuous _ _)]
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_withDensity₀ μ hhi.aemeasurable.ennreal_ofReal, hh] with x hx hx0
  rw [hx, ENNReal.toReal_ofReal hx0]

/-- If finite measures `μ` and `ν` satisfy `|μ A - ν A| ≤ δ ν A` for every measurable
set `A`, then `klDiv μ ν ≤ δ² ν univ`. In particular, the bound is `δ²` when `ν` is a
probability measure. -/
theorem klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}
    (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ δ * ν.real A) :
    klDiv μ ν ≤ ENNReal.ofReal (δ ^ 2) * ν Set.univ := by
  have h' (A) (hA : MeasurableSet A) : |μ.real A - ν.real A| ≤ |δ| * ν.real A :=
    (h A hA).trans (mul_le_mul_of_nonneg_right (le_abs_self δ) measureReal_nonneg)
  have hle : μ ≤ ENNReal.ofReal (1 + |δ|) • ν := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (μ := μ),
      ← ofReal_measureReal (μ := ν), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h' A hA)).2])
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  have hup := Measure.rnDeriv_le_of_le_smul hle
  have hlow : ∀ᵐ x ∂ν, ENNReal.ofReal (1 - |δ|) ≤ μ.rnDeriv ν x :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
      fun A hA _ ↦ by
        rw [Measure.setLIntegral_rnDeriv' hac hA, setLIntegral_const,
          ← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
          ← ENNReal.ofReal_mul' measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h' A hA)).1])
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  refine (lintegral_mono_ae ?_).trans_eq (lintegral_const _)
  filter_upwards [hup, hlow] with x hx1 hx2
  refine ENNReal.ofReal_le_ofReal ?_
  have hne : μ.rnDeriv ν x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx1
  have hu : (μ.rnDeriv ν x).toReal ≤ 1 + |δ| :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hx1
  have hl : 1 - |δ| ≤ (μ.rnDeriv ν x).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne).mp hx2
  refine (TauCeti.klFun_le_sq_sub_one ENNReal.toReal_nonneg).trans ?_
  nlinarith [sq_abs δ]

end MeasureTheory.Measure

namespace TauCeti

open Real

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ}

/-- If a combination of the relative entropies of `μ` with respect to `ν` and `ρ` with nonzero
coefficients is finite, then `μ` is absolutely continuous with respect to both. -/
theorem absolutelyContinuous_of_mul_klDiv_add_mul_klDiv_ne_top {ρ : Measure α} {c d : ℝ≥0∞}
    (hc : c ≠ 0) (hd : d ≠ 0) (h : c * klDiv μ ν + d * klDiv μ ρ ≠ ∞) : μ ≪ ν ∧ μ ≪ ρ := by
  obtain ⟨h₁, h₂⟩ := ENNReal.add_ne_top.mp h
  refine ⟨not_not.mp fun hac ↦ h₁ ?_, not_not.mp fun hac ↦ h₂ ?_⟩ <;>
    rw [klDiv_of_not_ac hac, ENNReal.mul_top ‹_›]

/-- For finite measures `μ ≪ ν`, an integrable upper bound on the log-likelihood ratio
`llr μ ν` makes it integrable. Its negative part needs no hypothesis: `log t ≥ 1 - t⁻¹` bounds it
below by `1 - dν/dμ`, which is `μ`-integrable since `ν` is finite. -/
theorem integrable_llr_of_ae_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, llr μ ν x ≤ g x) : Integrable (llr μ ν) μ := by
  refine integrable_of_le_of_le (measurable_llr μ ν).aestronglyMeasurable ?_ h
    ((integrable_const 1).sub (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ))) hg
  filter_upwards [Measure.inv_rnDeriv hμν, Measure.rnDeriv_pos hμν,
    hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hx hpos hlt
  rw [Pi.sub_apply, ← hx, Pi.inv_apply, ENNReal.toReal_inv]
  exact one_sub_inv_le_log_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne)

/-- **Finiteness of the relative entropy of a dominated law.** If the finite measure `μ` is at
most `c • ν` for a finite measure `ν`, then `klDiv μ ν` is finite. -/
theorem klDiv_ne_top_of_le_smul [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ≥0}
    (h : μ ≤ c • ν) : klDiv μ ν ≠ ∞ :=
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  klDiv_ne_top hac
    (integrable_llr_of_ae_le hac (integrable_const (log c)) (ae_llr_le_log_of_le_smul h))

/-- Multiplying the reference measure by a constant `c ≠ 0, ∞` does not change whether the relative
entropy of a finite measure is infinite: the log-likelihood ratio changes by the constant `log c`.
The reference measure `ν` is arbitrary. -/
theorem klDiv_smul_right_eq_top_iff [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ 0) (hc_top : c ≠ ∞) :
    klDiv μ (c • ν) = ∞ ↔ klDiv μ ν = ∞ := by
  have hac : μ ≪ c • ν ↔ μ ≪ ν :=
    ⟨fun h ↦ h.trans Measure.smul_absolutelyContinuous, fun h ↦ h.smul_right hc⟩
  rw [← not_iff_not, ← ne_eq, ← ne_eq, klDiv_ne_top_iff, klDiv_ne_top_iff, hac]
  refine and_congr_right fun h ↦ ?_
  lift c to ℝ≥0 using hc_top
  have hc' : c ≠ 0 := by simpa using hc
  by_cases hd : μ.HaveLebesgueDecomposition ν
  · rw [integrable_congr (llr_smul_right h _ hc ENNReal.coe_ne_top)]
    simpa only [sub_eq_add_neg] using integrable_add_const_iff
  · -- Without a Lebesgue decomposition, both log-likelihood ratios are `0`.
    have hd' : ¬ μ.HaveLebesgueDecomposition ((c : ℝ≥0∞) • ν) := fun _ ↦ hd <| by
      simpa only [← ENNReal.smul_def, inv_smul_smul₀ hc'] using
        Measure.haveLebesgueDecompositionSMulRight μ ((c : ℝ≥0∞) • ν) c⁻¹
    simp only [llr_def, Measure.rnDeriv_of_not_haveLebesgueDecomposition hd,
      Measure.rnDeriv_of_not_haveLebesgueDecomposition hd']

/-- For finite measures `μ ≪ ν` with `llr ν μ` integrable under `μ`, the relative entropy of `μ`
from the scaled measure `(ν univ)⁻¹ • ν` is finite. When `μ ≠ 0`, this scaled measure is the
probability measure proportional to `ν`. -/
theorem klDiv_inv_smul_ne_top [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (h : Integrable (llr ν μ) μ) : klDiv μ ((ν Set.univ)⁻¹ • ν) ≠ ∞ :=
  klDiv_ne_top (hμν.smul_right (ENNReal.inv_ne_zero.2 (measure_ne_top ν _)))
    ((integrable_congr (llr_inv_smul_ae_eq hμν)).2 ((integrable_const _).sub h))

/-- **Relative entropy from a dominating measure.** Let `ν` be a finite measure and let `ρ` be a
measure with `ν ≤ c • ρ` whose mass is at most that of `ν`. Then, for every measure `μ`, the
relative entropy of `μ` from `ρ` is at most that from `ν` plus `log c` times the mass of `μ`. An
example of such a `ρ` is a mixture of probability measures in which `ν` has weight `c⁻¹`. The
hypotheses force `1 ≤ c`, unless `ν` and `ρ` are zero. -/
theorem klDiv_le_klDiv_add_ofReal_log_mul_of_le_smul {ρ : Measure α} [IsFiniteMeasure ν] {c : ℝ≥0}
    (h : ν ≤ c • ρ) (hmass : ρ Set.univ ≤ ν Set.univ) :
    klDiv μ ρ ≤ klDiv μ ν + ENNReal.ofReal (log c) * μ Set.univ := by
  have : IsFiniteMeasure ρ := ⟨hmass.trans_lt (measure_lt_top ν _)⟩
  rcases le_or_gt c 1 with hc | hc
  · -- If `c ≤ 1`, then `ν ≤ ρ`, and the two measures are equal since their masses are.
    have hle : ν ≤ ρ := h.trans fun s ↦ by
      rw [smul_apply, Measure.nnreal_smul_coe_apply]
      exact mul_le_of_le_one_left' (ENNReal.coe_le_one_iff.2 hc)
    rw [Measure.eq_of_le_of_measure_univ_eq hle ((hle _).antisymm hmass)]
    exact le_self_add
  by_cases hμ : μ Set.univ = ∞
  · simp [hμ, ENNReal.mul_top, log_pos (NNReal.coe_lt_coe.2 hc)]
  by_cases htop : klDiv μ ν = ∞
  · simp [htop]
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hμ⟩
  obtain ⟨hμν, hint⟩ := klDiv_ne_top_iff.1 htop
  have hμρ := hμν.trans (Measure.absolutelyContinuous_of_le_smul (c := c) h)
  -- The densities with respect to `μ` satisfy `dν/dμ ≤ c dρ/dμ`.
  have hllr : ∀ᵐ x ∂μ, llr μ ρ x ≤ llr μ ν x + log c := by
    filter_upwards [llr_ae_eq_neg_log_rnDeriv hμρ, llr_ae_eq_neg_log_rnDeriv hμν,
      Measure.rnDeriv_le_rnDeriv_of_le (ν := μ) h, Measure.rnDeriv_smul_left ρ μ c,
      Measure.toReal_rnDeriv_pos' hμν, Measure.toReal_rnDeriv_pos' hμρ,
      ρ.rnDeriv_lt_top μ] with x hρ hν hle hsmul hν0 hρ0 hρtop
    rw [hsmul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hle
    have hlog := log_le_log hν0 (ENNReal.toReal_mono (by finiteness) hle)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, log_mul (by positivity) hρ0.ne'] at hlog
    linarith
  have hint' := hint.add (integrable_const (log c))
  have hintρ := integrable_llr_of_ae_le hμρ hint' hllr
  have hle := integral_mono_ae hintρ hint' hllr
  have hmass' : ρ.real Set.univ ≤ ν.real Set.univ := ENNReal.toReal_mono (measure_ne_top ν _) hmass
  simp only [Pi.add_def, integral_add hint (integrable_const _), integral_const, smul_eq_mul] at hle
  rw [klDiv_of_ac_of_integrable hμρ hintρ, klDiv_of_ac_of_integrable hμν hint, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul' measureReal_nonneg]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le

/-- **Relative entropy of a dominated law.** If the probability measure `μ` is at most `c • ν`
for a probability measure `ν`, then `dμ/dν ≤ c`, so `klDiv μ ν ≤ log c`. For instance each
component of a uniform mixture of `M` laws has divergence at most `log M` from the mixture. -/
theorem klDiv_le_ofReal_log_of_le_smul [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0} (h : μ ≤ c • ν) : klDiv μ ν ≤ ENNReal.ofReal (log c) := by
  simpa using klDiv_le_klDiv_add_ofReal_log_mul_of_le_smul (μ := μ) h (by simp)

/-- **The integral of `klFun ∘ h`.** Under a finite measure `μ`, if `h` is a.e. strongly measurable
and `h log h` is integrable, then `∫ klFun (h x) dμ = ∫ h log h dμ + μ(univ) - ∫ h dμ`; `h` is
then integrable (`MeasureTheory.AEStronglyMeasurable.integrable_of_integrable_mul_log`). -/
theorem integral_klFun_comp [IsFiniteMeasure μ] {h : α → ℝ} (hm : AEStronglyMeasurable h μ)
    (hlog : Integrable (fun x ↦ h x * log (h x)) μ) :
    ∫ x, klFun (h x) ∂μ = ∫ x, h x * log (h x) ∂μ + μ.real Set.univ - ∫ x, h x ∂μ := by
  have hh := hm.integrable_of_integrable_mul_log hlog
  simp only [klFun_apply]
  rw [integral_sub ?_ hh, integral_add hlog (integrable_const 1), integral_const, smul_eq_mul,
    mul_one]
  exact hlog.add (integrable_const 1)

end TauCeti
