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
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.InformationTheory.Hellinger.DataProcessing
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.Probability.Kernel.Composition.LebesgueDecomposition

/-!
# Data processing for the Rényi divergence

For an s-finite measure `P` and a measure `Q` on `X`, a Markov kernel `κ` from `X` to `Y` and an
order `α ≥ 0`,
the Rényi divergence does not increase under `κ`: `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)` (van Erven and
Harremoës, Theorems 1 and 9 and Example 2). A measurable map `g` is a deterministic kernel, so
`D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)`.

The statements for an s-finite `P` carry no hypothesis on the order, so they also cover the orders
`α < 0`, which are not used and where `TauCeti.renyiDiv` is `0` or `∞`. There they are not an
inequality of the source, whose divergences of negative orders are nonpositive and satisfy the
reversed inequality (its Section V). For an arbitrary `P`, the map form
`TauCeti.renyiDiv_map_le_of_ne_zero` needs `α ≠ 0`.

For probability measures and an order `α ≠ 0, 1`, the map form follows from the data processing
inequalities for the Hellinger integral
(`TauCeti.hellingerIntegral_map_le`, `TauCeti.hellingerIntegral_le_hellingerIntegral_map` and
`TauCeti.hellingerIntegral_map_le_of_nonpos`), because `log H / (α - 1)` increases with `H` for
`α > 1` and decreases with `H` for `α < 1`. The order `0` is the limit of the positive orders, and
at the order `1` the inequality is the one for the Kullback–Leibler divergence. The kernel form
applies the map form to the second marginals of the joint laws `P ⊗ₘ κ` and `Q ⊗ₘ κ`, whose
divergence is that of `P` and `Q`.

At an order `α ≠ 0` other measures reduce to their normalizations, which are probability measures
for nonzero finite mass and `0` otherwise. At the order `0` the normalization
of the first measure does not enter, and the reduction replaces it by a finite measure that is
mutually absolutely continuous with it.

## Main statements

* `TauCeti.renyiDiv_map_le`: `D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)` for a map `g` that is
  almost everywhere measurable for `P` and `Q`.
* `TauCeti.renyiDiv_map_le_of_ne_zero`: at an order `α ≠ 0`, the same for arbitrary measures.
* `TauCeti.renyiDiv_compProd_left`: `D_α(P ⊗ₘ κ ‖ Q ⊗ₘ κ) = D_α(P ‖ Q)` for a Markov kernel `κ`.
* `TauCeti.renyiDiv_comp_right_le`: `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)` for a Markov kernel `κ`.
* `MeasurableEmbedding.renyiDiv_map`: a measurable embedding preserves the Rényi divergence of an
  s-finite measure from any measure.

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
  have htop := ((renyiDiv_ne_top_iff hα₀ hα₁).mp hD).2
  rcases hα₀.lt_or_gt with hα0 | hα0
  · -- For `α < 0`, `1 ≤ H'`, so the finite divergence of the images is `0`.
    have h1 := one_le_hellingerIntegral_of_nonpos (P := P.map g) (Q := Q.map g) hα0.le
    have htop' := ne_top_of_le_ne_top htop (hellingerIntegral_map_le_of_nonpos hα0.le hgP hgQ)
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ (zero_lt_one.trans_le h1).ne' htop',
      ENNReal.ofReal_eq_zero.mpr]
    · exact zero_le
    refine div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ?_) (by linarith)
    simpa using ENNReal.toReal_mono htop' h1
  -- For `α > 0`, compare the Hellinger integrals.
  rcases hα₁.lt_or_gt with hα1 | hα1
  · rw [renyiDiv_le_iff_of_lt_one hα₀ hα1 (hellingerIntegral_lt_top hα0.le hα1.le).ne hD,
      ← hellingerIntegral_eq_ofReal_exp hα0 hD]
    exact hellingerIntegral_le_hellingerIntegral_map hα0.le hα1.le hgP hgQ
  · rw [renyiDiv_le_iff_of_one_lt hα1 hD, ← hellingerIntegral_eq_ofReal_exp hα0 hD]
    exact hellingerIntegral_map_le hα1.le hgP hgQ

/-- Data processing for a map and an order different from `0`, for arbitrary measures: at these
orders no s-finiteness hypothesis is needed. -/
theorem renyiDiv_map_le_of_ne_zero {α : ℝ} (hα₀ : α ≠ 0) (P Q : Measure X) {g : X → Y}
    (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    renyiDiv α (P.map g) (Q.map g) ≤ renyiDiv α P Q := by
  have hP := hgP.inv_measure_univ_smul_map
  have hQ := hgQ.inv_measure_univ_smul_map
  have hgP' := hgP.smul_measure (P univ)⁻¹
  have hgQ' := hgQ.smul_measure (Q univ)⁻¹
  rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀ P Q,
    ← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀ (P.map g), hP, hQ]
  rcases eq_or_ne α 1 with rfl | hα₁
  · -- Replace `g` by a measurable map that agrees with it almost everywhere for both measures.
    obtain ⟨g', hg', hgg'⟩ := hgP'.add_measure hgQ'
    obtain ⟨hgg'P, hgg'Q⟩ := ae_add_measure_iff.mp hgg'
    rw [Measure.map_congr hgg'P, Measure.map_congr hgg'Q, Measure.renyiDiv_one_def,
      Measure.renyiDiv_one_def, hg'.aemeasurable.inv_measure_univ_smul_map,
      hg'.aemeasurable.inv_measure_univ_smul_map]
    simp only [inv_measure_univ_smul_eq_self]
    exact klDiv_map_le _ _ hg'
  -- At the other orders, the divergence is infinite if one of the normalizations is `0`.
  rcases eq_zero_or_isProbabilityMeasure ((P univ)⁻¹ • P) with hP₀ | _
  · rw [hP₀, renyiDiv_zero_measure_left hα₁]
    exact le_top
  rcases eq_zero_or_isProbabilityMeasure ((Q univ)⁻¹ • Q) with hQ₀ | _
  · rw [hQ₀, renyiDiv_zero_measure_right]
    exact le_top
  exact renyiDiv_map_le_of_ne hα₀ hα₁ _ _ hgP' hgQ'

/-- **Data processing inequality** for the Rényi divergence and a map: for an s-finite measure `P`,
a measure `Q` and a map `g` that is almost everywhere measurable for `P` and `Q`,
`D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)`. For `α ≥ 0` this is the data processing inequality of van
Erven and Harremoës; for `α < 0` see the module docstring. -/
theorem renyiDiv_map_le (α : ℝ) (P Q : Measure X) [SFinite P] {g : X → Y}
    (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    renyiDiv α (P.map g) (Q.map g) ≤ renyiDiv α P Q := by
  rcases eq_or_ne α 0 with rfl | hα₀
  swap
  · exact renyiDiv_map_le_of_ne_zero hα₀ P Q hgP hgQ
  obtain ⟨g', hg', hgg'⟩ := hgP.add_measure hgQ
  obtain ⟨hgg'P, hgg'Q⟩ := ae_add_measure_iff.mp hgg'
  rw [Measure.map_congr hgg'P, Measure.map_congr hgg'Q,
    Measure.renyiDiv_zero_congr_left Q (absolutelyContinuous_toFinite P)
      (toFinite_absolutelyContinuous P),
    Measure.renyiDiv_zero_congr_left (Q.map g')
      ((absolutelyContinuous_toFinite P).map hg') ((toFinite_absolutelyContinuous P).map hg')]
  -- The order `0` is the limit of the positive orders.
  refine le_of_tendsto_of_tendsto (Measure.tendsto_renyiDiv_nhdsGT_zero _ _)
    (Measure.tendsto_renyiDiv_nhdsGT_zero _ _) ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact renyiDiv_map_le_of_ne_zero (ne_of_gt hβ) _ _ hg'.aemeasurable hg'.aemeasurable

/-- For an s-finite measure `P`, a measure `Q` and a Markov kernel `κ`, the joint laws `P ⊗ₘ κ` and
`Q ⊗ₘ κ` have the Rényi divergence of `P` and `Q`, for every order `α`. -/
@[simp]
theorem renyiDiv_compProd_left (α : ℝ) (P Q : Measure X) [SFinite P] (κ : Kernel X Y)
    [IsMarkovKernel κ] : renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ κ) = renyiDiv α P Q := by
  -- A measure `Q` that is not s-finite is infinite, and its composition-product is `0`.
  wlog hQ : SFinite Q generalizing Q with H
  · have hQtop : Q univ = ∞ := not_isFiniteMeasure_iff.mp fun _ ↦ hQ inferInstance
    rw [Measure.compProd_of_not_sfinite _ _ hQ,
      renyiDiv_eq_renyiDiv_zero_right_of_measure_univ_eq_top α P hQtop, ← H 0 inferInstance,
      Measure.compProd_zero_left]
  rcases eq_or_ne α 0 with rfl | hα₀
  swap
  · rcases eq_or_ne α 1 with rfl | hα₁
    · rw [Measure.renyiDiv_one_def, Measure.renyiDiv_one_def,
        Measure.inv_measure_univ_smul_compProd, Measure.inv_measure_univ_smul_compProd,
        klDiv_compProd_left]
    · rw [renyiDiv_def_of_ne hα₀ hα₁, renyiDiv_def_of_ne hα₀ hα₁,
        Measure.inv_measure_univ_smul_compProd, Measure.inv_measure_univ_smul_compProd,
        hellingerIntegral_compProd_left]
  by_cases hQtop : Q univ = ∞
  · rw [Measure.renyiDiv_zero_eq_top_of_measure_univ_eq_top P hQtop,
      Measure.renyiDiv_zero_eq_top_of_measure_univ_eq_top _ (by rwa [Measure.compProd_apply_univ])]
  have : IsFiniteMeasure Q := ⟨Ne.lt_top hQtop⟩
  rw [Measure.renyiDiv_zero_congr_left Q (absolutelyContinuous_toFinite P)
      (toFinite_absolutelyContinuous P),
    Measure.renyiDiv_zero_congr_left (Q ⊗ₘ κ)
      ((absolutelyContinuous_toFinite P).compProd_left κ)
      ((toFinite_absolutelyContinuous P).compProd_left κ)]
  -- The density of the joint laws is that of the first marginals.
  have hs : (Q ⊗ₘ κ) {z | 0 < (P.toFinite ⊗ₘ κ).rnDeriv (Q ⊗ₘ κ) z} =
      Q {x | 0 < P.toFinite.rnDeriv Q x} := by
    have h := Measure.lintegral_comp_rnDeriv_compProd_left (g := (Ioi 0).indicator fun _ ↦ 1)
      (measurable_const.indicator measurableSet_Ioi) P.toFinite Q κ
    simp only [measure_univ, mul_one] at h
    rw [lintegral_indicator_const_comp (Measure.measurable_rnDeriv _ _) measurableSet_Ioi,
      lintegral_indicator_const_comp (Measure.measurable_rnDeriv _ _) measurableSet_Ioi,
      one_mul, one_mul] at h
    -- The set where a function `f` is positive is the preimage of `(0, ∞)` under `f`.
    exact h
  rw [Measure.renyiDiv_zero_def, Measure.renyiDiv_zero_def, Measure.compProd_apply_univ,
    smul_apply, smul_apply, hs]

/-- **Data processing inequality** for the Rényi divergence and a Markov kernel: for an s-finite
measure `P` and a measure `Q`, `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)`. For `α ≥ 0` this is the data
processing inequality of van Erven and Harremoës (Theorem 9 and Example 2); for `α < 0` see the
module docstring. -/
theorem renyiDiv_comp_right_le (α : ℝ) (P Q : Measure X) [SFinite P] (κ : Kernel X Y)
    [IsMarkovKernel κ] : renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) ≤ renyiDiv α P Q := by
  -- A measure `Q` that is not s-finite is infinite, and then so is `κ ∘ₘ Q`.
  wlog hQ : SFinite Q generalizing Q with H
  · have hQtop : Q univ = ∞ := not_isFiniteMeasure_iff.mp fun _ ↦ hQ inferInstance
    rw [renyiDiv_eq_renyiDiv_zero_right_of_measure_univ_eq_top α P hQtop,
      renyiDiv_eq_renyiDiv_zero_right_of_measure_univ_eq_top α (κ ∘ₘ P) (Q := κ ∘ₘ Q)
        (by rwa [Measure.comp_apply_univ])]
    simpa using H 0 inferInstance
  rw [← Measure.snd_compProd, ← Measure.snd_compProd, ← renyiDiv_compProd_left α P Q κ]
  exact renyiDiv_map_le α _ _ measurable_snd.aemeasurable measurable_snd.aemeasurable

end TauCeti

namespace MeasurableEmbedding

open TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {g : X → Y}

/-- Pushing an s-finite measure `P` and a measure `Q` forward along a measurable embedding preserves
their Rényi divergence, for every order. -/
theorem renyiDiv_map (hg : MeasurableEmbedding g) (α : ℝ) (P Q : Measure X) [SFinite P] :
    renyiDiv α (P.map g) (Q.map g) = renyiDiv α P Q := by
  rcases isEmpty_or_nonempty X with _ | _
  · rcases eq_or_ne α 1 with rfl | hα <;>
      simp [Measure.eq_zero_of_isEmpty P, Measure.eq_zero_of_isEmpty Q, *]
  -- Data processing applies to `g` and to a measurable left inverse of it.
  refine le_antisymm
    (renyiDiv_map_le α P Q hg.measurable.aemeasurable hg.measurable.aemeasurable) ?_
  obtain ⟨f, hf, hfg⟩ := hg.exists_measurable_extend measurable_id fun _ ↦ ‹Nonempty X›
  have hmap (R : Measure X) : (R.map g).map f = R := by
    rw [Measure.map_map hf hg.measurable, hfg, Measure.map_id]
  simpa only [hmap] using renyiDiv_map_le α (P.map g) (Q.map g) hf.aemeasurable hf.aemeasurable

end MeasurableEmbedding
