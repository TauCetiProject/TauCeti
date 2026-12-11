/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.DataProcessing
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Data processing for the Rényi divergence

For probability measures `P` and `Q` on `X`, a Markov kernel `κ` from `X` to `Y` and every
order `α`, the Rényi divergence does not increase under `κ`:
`D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)`. A measurable map `g` is a deterministic kernel, so
`D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)`.

The map form follows from the data processing inequalities for the Hellinger integral
(`TauCeti.hellingerIntegral_map_le`, `TauCeti.hellingerIntegral_le_hellingerIntegral_map` and
`TauCeti.hellingerIntegral_map_le_of_nonpos`), because `log H / (α - 1)` increases with `H` for
`α > 1` and decreases with `H` for `α < 1`. For `α ≤ 0` a finite divergence of probability
measures is `0`, and for `α = 1` the divergence is `0`. The kernel form applies the map form to
the second marginals of the joint laws `P ⊗ₘ κ` and `Q ⊗ₘ κ`, whose divergence is that of `P` and
`Q`.

## Main statements

* `TauCeti.renyiDiv_map_le`: `D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)` for a map `g` that is
  almost everywhere measurable for `P` and `Q`.
* `TauCeti.renyiDiv_compProd_left`: `D_α(P ⊗ₘ κ ‖ Q ⊗ₘ κ) = D_α(P ‖ Q)` for a Markov kernel `κ`.
* `TauCeti.renyiDiv_comp_right_le`: `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)` for a Markov kernel `κ`.

## References

* Tim van Erven and Peter Harremoës, *Rényi divergence and Kullback-Leibler divergence*,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 1, p. 4, and Example 2, p. 5.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Data processing inequality** for the Rényi divergence and a map: for probability measures
`P` and `Q`, every order `α` and a map `g` that is almost everywhere measurable for `P` and `Q`,
`D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)`. -/
theorem renyiDiv_map_le (α : ℝ) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {g : X → Y} (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    renyiDiv α (P.map g) (Q.map g) ≤ renyiDiv α P Q := by
  -- Replace `g` by a measurable map that agrees with it almost everywhere for `P + Q`.
  obtain ⟨g', hg, hgg'⟩ := hgP.add_measure hgQ
  rw [Measure.map_congr ((Measure.absolutelyContinuous_self_add P Q).ae_le hgg'),
    Measure.map_congr ((Measure.absolutelyContinuous_add_self P Q).ae_le hgg')]
  by_cases hD : renyiDiv α P Q = ∞
  · rw [hD]
    exact le_top
  obtain ⟨h0, htop⟩ := renyiDiv_ne_top_iff.mp hD
  have : IsProbabilityMeasure (P.map g') :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (Q.map g') :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr ‹_›
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop]
  rcases le_or_gt α 0 with hα0 | hα0
  · -- For `α ≤ 0`, `1 ≤ H` for the images, so their finite divergence is `0`.
    have hle := hellingerIntegral_map_le_of_nonpos (P := P) (Q := Q) hα0 hg
    have h1 : 1 ≤ hellingerIntegral α (P.map g') (Q.map g') := by
      rw [← sub_sub_cancel 1 α, hellingerIntegral_one_sub]
      exact one_le_hellingerIntegral (by linarith)
    have htop' := ne_top_of_le_ne_top htop hle
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (zero_lt_one.trans_le h1).ne' htop',
      ENNReal.ofReal_eq_zero.mpr]
    · exact zero_le
    refine div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ?_) (by linarith)
    simpa using ENNReal.toReal_mono htop' h1
  rcases le_or_gt α 1 with hα1 | hα1
  · -- For `0 < α ≤ 1`, `H ≤ H'` and `α - 1 ≤ 0`.
    have hle := hellingerIntegral_le_hellingerIntegral_map (P := P) (Q := Q) hα0.le hα1 hg
    have htop' := ne_top_of_le_ne_top ENNReal.one_ne_top (hellingerIntegral_le_one
      (P := P.map g') (Q := Q.map g') hα0.le hα1)
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top
      ((pos_iff_ne_zero.mpr h0).trans_le hle).ne' htop']
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonpos_of_le (by linarith)
      (Real.log_le_log (ENNReal.toReal_pos h0 htop) (ENNReal.toReal_mono htop' hle)))
  · -- For `α > 1`, `1 ≤ H' ≤ H` and `α - 1 > 0`.
    have hle := hellingerIntegral_map_le (P := P) (Q := Q) hα1.le hg
    have h0' := (zero_lt_one.trans_le
      (one_le_hellingerIntegral (P := P.map g') (Q := Q.map g') hα1.le)).ne'
    have htop' := ne_top_of_le_ne_top htop hle
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0' htop']
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.log_le_log (ENNReal.toReal_pos h0' htop') (ENNReal.toReal_mono htop hle))
      (by linarith))

/-- For finite measures `P` and `Q` and a Markov kernel `κ`, the joint laws `P ⊗ₘ κ` and
`Q ⊗ₘ κ` have the Rényi divergence of `P` and `Q`, for every order `α`. -/
theorem renyiDiv_compProd_left (α : ℝ) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ κ) = renyiDiv α P Q := by
  have h := hellingerIntegral_compProd_left α P Q κ
  by_cases hH : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rw [renyiDiv_eq_top_iff.mpr hH, renyiDiv_eq_top_iff.mpr (by rwa [h])]
  obtain ⟨h0, htop⟩ := not_or.mp hH
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by rwa [h]) (by rwa [h]), h]

/-- **Data processing inequality** for the Rényi divergence and a Markov kernel: for probability
measures `P` and `Q` and every order `α`, `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)` (van Erven and
Harremoës, Theorem 1 and Example 2). -/
theorem renyiDiv_comp_right_le (α : ℝ) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) ≤ renyiDiv α P Q := by
  rw [← Measure.snd_compProd, ← Measure.snd_compProd, ← renyiDiv_compProd_left α P Q κ,
    Measure.snd, Measure.snd]
  exact renyiDiv_map_le α _ _ measurable_snd.aemeasurable measurable_snd.aemeasurable

end TauCeti
