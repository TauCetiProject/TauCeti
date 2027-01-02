/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.Hellinger.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.Probability.Kernel.Composition.LebesgueDecomposition

/-!
# Data processing for the Rényi divergence

For finite measures `P` and `Q` on `X`, a Markov kernel `κ` from `X` to `Y` and an order `α ≥ 0`,
the Rényi divergence does not increase under `κ`: `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)` (van Erven and
Harremoës, Theorems 1 and 9 and Example 2). A measurable map `g` is a deterministic kernel, so
`D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)`.

The statements carry no hypothesis on the order, so they also cover the orders `α < 0`, which are
not used and where `TauCeti.renyiDiv` is `0` or `∞`. There they are not an inequality of the
source, whose divergences of negative orders are nonpositive and satisfy the reversed inequality
(its Section V).

For probability measures and an order `α ≠ 0, 1`, the map form follows from the data processing
inequalities for the Hellinger integral
(`TauCeti.hellingerIntegral_map_le`, `TauCeti.hellingerIntegral_le_hellingerIntegral_map` and
`TauCeti.hellingerIntegral_map_le_of_nonpos`), because `log H / (α - 1)` increases with `H` for
`α > 1` and decreases with `H` for `α < 1`. The order `0` is the limit of the positive orders, and
at the order `1` the inequality is the one for the Kullback–Leibler divergence. The kernel form
applies the map form to the second marginals of the joint laws `P ⊗ₘ κ` and `Q ⊗ₘ κ`, whose
divergence is that of `P` and `Q`.

## Main statements

* `TauCeti.renyiDiv_map_le`: `D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)` for a map `g` that is
  almost everywhere measurable for `P` and `Q`.
* `TauCeti.renyiDiv_compProd_left`: `D_α(P ⊗ₘ κ ‖ Q ⊗ₘ κ) = D_α(P ‖ Q)` for a Markov kernel `κ`.
* `TauCeti.renyiDiv_comp_right_le`: `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)` for a Markov kernel `κ`.
* `MeasurableEmbedding.renyiDiv_map`: a measurable embedding preserves the Rényi divergence of
  σ-finite measures.

## References

* Tim van Erven and Peter Harremoës, *Rényi divergence and Kullback-Leibler divergence*,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 1, p. 4, and Example 2, p. 5; for the other orders, the summary on p. 3,
  Theorem 9, p. 8, and Section V, pp. 21–22.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Data processing for probability measures and an order different from `0` and `1`. -/
private theorem renyiDiv_map_le_of_ne {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : X → Y} (hgP : AEMeasurable g P)
    (hgQ : AEMeasurable g Q) : renyiDiv α (P.map g) (Q.map g) ≤ renyiDiv α P Q := by
  by_cases hD : renyiDiv α P Q = ∞
  · rw [hD]
    exact le_top
  have : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff hgP).mpr ‹_›
  have : IsProbabilityMeasure (Q.map g) := (Measure.isProbabilityMeasure_map_iff hgQ).mpr ‹_›
  obtain ⟨h0, htop⟩ := (renyiDiv_ne_top_iff hα₀ hα₁).mp hD
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ h0 htop]
  rcases hα₀.lt_or_gt with hα0 | hα0
  · -- For `α < 0`, `1 ≤ H'`, so the finite divergence of the images is `0`.
    have h1 := one_le_hellingerIntegral_of_nonpos (P := P.map g) (Q := Q.map g) hα0.le
    have htop' := ne_top_of_le_ne_top htop (hellingerIntegral_map_le_of_nonpos hα0.le hgP hgQ)
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ (zero_lt_one.trans_le h1).ne' htop',
      ENNReal.ofReal_eq_zero.mpr]
    · exact zero_le
    refine div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ?_) (by linarith)
    simpa using ENNReal.toReal_mono htop' h1
  rcases hα₁.lt_or_gt with hα1 | hα1
  · -- For `0 < α < 1`, `H ≤ H'` and `α - 1 < 0`.
    have hle := hellingerIntegral_le_hellingerIntegral_map (P := P) (Q := Q) hα0.le hα1.le hgP hgQ
    have htop' := (hellingerIntegral_lt_top (P := P.map g) (Q := Q.map g) hα0.le hα1.le).ne
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁
      ((pos_iff_ne_zero.mpr h0).trans_le hle).ne' htop']
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonpos_of_le (by linarith)
      (Real.log_le_log (ENNReal.toReal_pos h0 htop) (ENNReal.toReal_mono htop' hle)))
  · -- For `α > 1`, `1 ≤ H' ≤ H` and `α - 1 > 0`.
    have hle := hellingerIntegral_map_le (P := P) (Q := Q) hα1.le hgP hgQ
    have h0' := (zero_lt_one.trans_le
      (one_le_hellingerIntegral (P := P.map g) (Q := Q.map g) hα1.le)).ne'
    have htop' := ne_top_of_le_ne_top htop hle
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ h0' htop']
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.log_le_log (ENNReal.toReal_pos h0' htop') (ENNReal.toReal_mono htop hle))
      (by linarith))

/-- The normalization of the image of a measure is the image of its normalization. -/
private lemma inv_measure_univ_smul_map (P : Measure X) {g : X → Y} (hg : AEMeasurable g P) :
    ((P.map g) univ)⁻¹ • P.map g = ((P univ)⁻¹ • P).map g := by
  rw [Measure.map_smul _ hg, Measure.map_apply_of_aemeasurable hg .univ, preimage_univ]

/-- **Data processing inequality** for the Rényi divergence and a map: for finite measures `P` and
`Q` and a map `g` that is almost everywhere measurable for `P` and `Q`,
`D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)`. For `α ≥ 0` this is the data processing inequality of van
Erven and Harremoës; for `α < 0` see the module docstring. -/
theorem renyiDiv_map_le (α : ℝ) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {g : X → Y} (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    renyiDiv α (P.map g) (Q.map g) ≤ renyiDiv α P Q := by
  have hP := inv_measure_univ_smul_map P hgP
  have hQ := inv_measure_univ_smul_map Q hgQ
  rcases eq_or_ne α 1 with rfl | hα₁
  · -- Replace `g` by a measurable map that agrees with it almost everywhere for `P + Q`.
    obtain ⟨g', hg', hgg'⟩ := hgP.add_measure hgQ
    obtain ⟨hgg'P, hgg'Q⟩ := ae_add_measure_iff.mp hgg'
    rw [renyiDiv_one_def, renyiDiv_one_def, hP, hQ,
      Measure.map_congr (Measure.ae_smul_measure hgg'P _),
      Measure.map_congr (Measure.ae_smul_measure hgg'Q _)]
    exact klDiv_map_le _ _ hg'
  -- At the other orders, the divergence is infinite if one of the measures is `0`.
  rcases eq_zero_or_neZero P with rfl | hP₀
  · simp [hα₁]
  rcases eq_zero_or_neZero Q with rfl | hQ₀
  · simp
  rw [← renyiDiv_inv_measure_univ_smul α P, ← renyiDiv_inv_measure_univ_smul α (P.map g), hP, hQ]
  have hgP' := hgP.smul_measure (P univ)⁻¹
  have hgQ' := hgQ.smul_measure (Q univ)⁻¹
  rcases eq_or_ne α 0 with rfl | hα₀
  · refine le_of_tendsto_of_tendsto (tendsto_renyiDiv_nhdsGT_zero _ _)
      (tendsto_renyiDiv_nhdsGT_zero _ _) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
    exact renyiDiv_map_le_of_ne hβ.1.ne' hβ.2.ne _ _ hgP' hgQ'
  · exact renyiDiv_map_le_of_ne hα₀ hα₁ _ _ hgP' hgQ'

/-- For σ-finite measures `P` and `Q` and a Markov kernel `κ`, the joint laws `P ⊗ₘ κ` and
`Q ⊗ₘ κ` have the Rényi divergence of `P` and `Q`, for every order `α`. -/
@[simp]
theorem renyiDiv_compProd_left (α : ℝ) (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ κ) = renyiDiv α P Q := by
  have h (R : Measure X) [SFinite R] :
      ((R ⊗ₘ κ) univ)⁻¹ • (R ⊗ₘ κ) = ((R univ)⁻¹ • R) ⊗ₘ κ := by
    rw [Measure.compProd_smul_left, Measure.compProd_apply_univ]
  rcases eq_or_ne α 0 with rfl | hα₀
  · -- The density of `P ⊗ₘ κ` with respect to `Q ⊗ₘ κ` is that of `P` with respect to `Q`.
    have hs : (((Q univ)⁻¹ • Q) ⊗ₘ κ) {z | 0 < (P ⊗ₘ κ).rnDeriv (Q ⊗ₘ κ) z} =
        ((Q univ)⁻¹ • Q) {x | 0 < P.rnDeriv Q x} := by
      have hae : {z | 0 < (P ⊗ₘ κ).rnDeriv (Q ⊗ₘ κ) z} =ᵐ[((Q univ)⁻¹ • Q) ⊗ₘ κ]
          Prod.fst ⁻¹' {x | 0 < P.rnDeriv Q x} := by
        refine (Measure.smul_absolutelyContinuous.compProd_left κ).ae_le
          (Filter.eventuallyEqSet_iff.mpr ?_)
        filter_upwards [Measure.rnDeriv_compProd_left P Q κ] with z hz
        simp only [mem_ofPred_eq, mem_preimage, hz]
      rw [measure_congr hae, ← Measure.fst_apply
        (measurableSet_lt measurable_const (P.measurable_rnDeriv Q)), Measure.fst_compProd]
    rw [renyiDiv_zero_def, renyiDiv_zero_def, h, hs]
  rcases eq_or_ne α 1 with rfl | hα₁
  · rw [renyiDiv_one_def, renyiDiv_one_def, h, h, klDiv_compProd_left]
  · rw [renyiDiv_def_of_ne hα₀ hα₁, renyiDiv_def_of_ne hα₀ hα₁, h, h,
      hellingerIntegral_compProd_left]

/-- **Data processing inequality** for the Rényi divergence and a Markov kernel: for finite
measures `P` and `Q`, `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)`. For `α ≥ 0` this is the data processing
inequality of van Erven and Harremoës (Theorem 9 and Example 2); for `α < 0` see the module
docstring. -/
theorem renyiDiv_comp_right_le (α : ℝ) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) ≤ renyiDiv α P Q := by
  rw [← Measure.snd_compProd, ← Measure.snd_compProd, ← renyiDiv_compProd_left α P Q κ]
  exact renyiDiv_map_le α _ _ measurable_snd.aemeasurable measurable_snd.aemeasurable

end TauCeti

namespace MeasurableEmbedding

open TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {g : X → Y}

/-- Pushing two σ-finite measures forward along a measurable embedding preserves their Rényi
divergence, for every order. -/
theorem renyiDiv_map (hg : MeasurableEmbedding g) (α : ℝ) (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] : renyiDiv α (P.map g) (Q.map g) = renyiDiv α P Q := by
  have hnorm (R : Measure X) : ((R.map g) univ)⁻¹ • R.map g = ((R univ)⁻¹ • R).map g := by
    rw [Measure.map_smul _ hg.measurable.aemeasurable, hg.map_apply, preimage_univ]
  rcases eq_or_ne α 0 with rfl | hα₀
  · have hae : g ⁻¹' {y | 0 < (P.map g).rnDeriv (Q.map g) y} =ᵐ[(Q univ)⁻¹ • Q]
        {x | 0 < P.rnDeriv Q x} := by
      refine Measure.smul_absolutelyContinuous.ae_le (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [hg.rnDeriv_map P Q] with x hx
      simp only [mem_preimage, mem_ofPred_eq, hx]
    rw [renyiDiv_zero_def, renyiDiv_zero_def, hnorm, hg.map_apply, measure_congr hae]
  rcases eq_or_ne α 1 with rfl | hα₁
  · rw [renyiDiv_one_def, renyiDiv_one_def, hnorm, hnorm]
    rcases isEmpty_or_nonempty X with _ | _
    · simp [Measure.eq_zero_of_isEmpty P, Measure.eq_zero_of_isEmpty Q]
    obtain ⟨f, hf, hfg⟩ := hg.exists_measurable_extend measurable_id fun _ ↦ ‹Nonempty X›
    exact Measure.klDiv_map_of_leftInverse _ _ hg.measurable hf (congrFun hfg)
  · rw [renyiDiv_def_of_ne hα₀ hα₁, renyiDiv_def_of_ne hα₀ hα₁, hnorm, hnorm,
      hg.hellingerIntegral_map]

end MeasurableEmbedding
