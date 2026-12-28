/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.DataProcessing

/-!
# Data processing for the Rényi divergence

For probability measures `P` and `Q` on `X`, a Markov kernel `κ` from `X` to `Y` and an order
`α` with `0 < α`, `α ≠ 1`, the Rényi divergence does not increase under `κ`:
`D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)` (van Erven and Harremoës, Theorem 1 and Example 2). A
measurable map `g` is a deterministic kernel, so `D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)`.

The statements for probability measures carry no hypothesis on the order, and those for finite
measures only `0 ≤ α`. So they also cover the orders `α = 1` and `α ≤ 0`, where
`TauCeti.renyiDiv` takes conventional values, and at these orders they are not the data
processing inequality of the source. For probability measures both sides are `0` at the orders
`0` and `1`, whereas the source's divergences of these orders are `-log Q(p > 0)` and the
Kullback–Leibler divergence (its Theorem 9 covers them). For `α < 0` both sides are `0` or `∞`,
whereas the source's divergences of negative orders are nonpositive and satisfy the reversed
inequality (its Section V).

The map form follows from the data processing inequalities for the Hellinger integral
(`TauCeti.hellingerIntegral_map_le`, `TauCeti.hellingerIntegral_le_hellingerIntegral_map` and
`TauCeti.hellingerIntegral_map_le_of_nonpos`), because `log H / (α - 1)` increases with `H` for
`α > 1` and decreases with `H` for `α < 1`. For orders `α ≥ 0` finite measures are
sufficient. For `α < 0` a finite divergence of probability measures is `0`. The kernel form
applies the map form to the second marginals of the joint laws `P ⊗ₘ κ` and `Q ⊗ₘ κ`, whose
divergence is that of `P` and `Q`.

## Main statements

* `TauCeti.renyiDiv_map_le_of_nonneg`, `TauCeti.renyiDiv_comp_right_le_of_nonneg`: the map and
  kernel forms below for finite measures and orders `α ≥ 0`.
* `TauCeti.renyiDiv_map_le`: `D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)` for a map `g` that is
  almost everywhere measurable for `P` and `Q`.
* `TauCeti.renyiDiv_compProd_left`: `D_α(P ⊗ₘ κ ‖ Q ⊗ₘ κ) = D_α(P ‖ Q)` for a Markov kernel `κ`.
* `TauCeti.renyiDiv_comp_right_le`: `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)` for a Markov kernel `κ`.
* `MeasurableEmbedding.renyiDiv_map`: a measurable embedding preserves the Rényi divergence.

## References

* Tim van Erven and Peter Harremoës, *Rényi divergence and Kullback-Leibler divergence*,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 1, p. 4, and Example 2, p. 5; for the other orders, the summary on p. 3,
  Theorem 9, p. 8, and Section V, pp. 21–22.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Data processing inequality** for the Rényi divergence of finite measures and a map, for
`α ≥ 0`: for a map `g` that is almost everywhere measurable for `P` and `Q`,
`D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)`. At `α = 0` and `α = 1` it concerns the conventional
values of `renyiDiv`, not the source's divergences of these orders. -/
theorem renyiDiv_map_le_of_nonneg {α : ℝ} (hα : 0 ≤ α) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {g : X → Y} (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    renyiDiv α (P.map g) (Q.map g) ≤ renyiDiv α P Q := by
  by_cases hD : renyiDiv α P Q = ∞
  · rw [hD]
    exact le_top
  obtain ⟨h0, htop⟩ := renyiDiv_ne_top_iff.mp hD
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop]
  rcases le_or_gt α 1 with hα1 | hα1
  · -- For `0 ≤ α ≤ 1`, `H ≤ H'` and `α - 1 ≤ 0`.
    have hle := hellingerIntegral_le_hellingerIntegral_map (P := P) (Q := Q) hα hα1 hgP hgQ
    have htop' := (hellingerIntegral_lt_top (P := P.map g) (Q := Q.map g) hα hα1).ne
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top
      ((pos_iff_ne_zero.mpr h0).trans_le hle).ne' htop']
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonpos_of_le (by linarith)
      (Real.log_le_log (ENNReal.toReal_pos h0 htop) (ENNReal.toReal_mono htop' hle)))
  · -- For `α > 1`, `H' ≤ H`, `H' ≠ 0` because `P ≠ 0`, and `α - 1 > 0`.
    have hle := hellingerIntegral_map_le (P := P) (Q := Q) hα1.le hgP hgQ
    have h0' : hellingerIntegral α (P.map g) (Q.map g) ≠ 0 := by
      rwa [ne_eq, hellingerIntegral_eq_zero_iff_of_one_le hα1.le, Measure.map_eq_zero_iff hgP,
        ← hellingerIntegral_eq_zero_iff_of_one_le (Q := Q) hα1.le]
    have htop' := ne_top_of_le_ne_top htop hle
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0' htop']
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.log_le_log (ENNReal.toReal_pos h0' htop') (ENNReal.toReal_mono htop hle))
      (by linarith))

/-- **Data processing inequality** for the Rényi divergence and a map: for probability measures
`P` and `Q` and a map `g` that is almost everywhere measurable for `P` and `Q`,
`D_α(P.map g ‖ Q.map g) ≤ D_α(P ‖ Q)`. This is the data processing inequality of van Erven and
Harremoës for `0 < α`, `α ≠ 1`. At `α = 1` and `α ≤ 0` it concerns the conventional values of
`renyiDiv`, not the source's inequality: at `α = 0` and `α = 1` both sides are `0`. -/
theorem renyiDiv_map_le (α : ℝ) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {g : X → Y} (hgP : AEMeasurable g P) (hgQ : AEMeasurable g Q) :
    renyiDiv α (P.map g) (Q.map g) ≤ renyiDiv α P Q := by
  rcases le_or_gt 0 α with hα0 | hα0
  · exact renyiDiv_map_le_of_nonneg hα0 P Q hgP hgQ
  by_cases hD : renyiDiv α P Q = ∞
  · rw [hD]
    exact le_top
  obtain ⟨-, htop⟩ := renyiDiv_ne_top_iff.mp hD
  have : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hgP).mpr ‹_›
  have : IsProbabilityMeasure (Q.map g) :=
    (Measure.isProbabilityMeasure_map_iff hgQ).mpr ‹_›
  -- For `α < 0`, `1 ≤ H` for the images, so their finite divergence is `0`.
  have hle := hellingerIntegral_map_le_of_nonpos (P := P) (Q := Q) hα0.le hgP hgQ
  have h1 : 1 ≤ hellingerIntegral α (P.map g) (Q.map g) := by
    rw [← sub_sub_cancel 1 α, hellingerIntegral_one_sub]
    exact one_le_hellingerIntegral (by linarith)
  have htop' := ne_top_of_le_ne_top htop hle
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (zero_lt_one.trans_le h1).ne' htop',
    ENNReal.ofReal_eq_zero.mpr]
  · exact zero_le
  refine div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ?_) (by linarith)
  simpa using ENNReal.toReal_mono htop' h1

/-- Two pairs of measures with the same Hellinger integral of order `α` have the same Rényi
divergence of order `α`. -/
private lemma renyiDiv_eq_of_hellingerIntegral_eq {α : ℝ} {P Q : Measure X} {P' Q' : Measure Y}
    (h : hellingerIntegral α P' Q' = hellingerIntegral α P Q) :
    renyiDiv α P' Q' = renyiDiv α P Q := by
  by_cases hH : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rw [renyiDiv_eq_top_iff.mpr hH, renyiDiv_eq_top_iff.mpr (by rwa [h])]
  obtain ⟨h0, htop⟩ := not_or.mp hH
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by rwa [h]) (by rwa [h]), h]

/-- For finite measures `P` and `Q` and a Markov kernel `κ`, the joint laws `P ⊗ₘ κ` and
`Q ⊗ₘ κ` have the Rényi divergence of `P` and `Q`, for every order `α`. -/
@[simp]
theorem renyiDiv_compProd_left (α : ℝ) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ κ) = renyiDiv α P Q :=
  renyiDiv_eq_of_hellingerIntegral_eq (hellingerIntegral_compProd_left α P Q κ)

/-- **Data processing inequality** for the Rényi divergence of finite measures and a Markov
kernel, for `α ≥ 0`: `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)`. At `α = 0` and `α = 1` it concerns the
conventional values of `renyiDiv`, not the source's divergences of these orders. -/
theorem renyiDiv_comp_right_le_of_nonneg {α : ℝ} (hα : 0 ≤ α) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) ≤ renyiDiv α P Q := by
  rw [← Measure.snd_compProd, ← Measure.snd_compProd, ← renyiDiv_compProd_left α P Q κ]
  exact renyiDiv_map_le_of_nonneg hα _ _ measurable_snd.aemeasurable measurable_snd.aemeasurable

/-- **Data processing inequality** for the Rényi divergence and a Markov kernel: for probability
measures `P` and `Q`, `D_α(κ ∘ₘ P ‖ κ ∘ₘ Q) ≤ D_α(P ‖ Q)`. This is the data processing inequality
of van Erven and Harremoës (Theorem 1 and Example 2) for `0 < α`, `α ≠ 1`. At `α = 1` and
`α ≤ 0` it concerns the conventional values of `renyiDiv`, not the source's inequality: at
`α = 0` and `α = 1` both sides are `0`. -/
theorem renyiDiv_comp_right_le (α : ℝ) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] :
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
    [SigmaFinite Q] : renyiDiv α (P.map g) (Q.map g) = renyiDiv α P Q :=
  renyiDiv_eq_of_hellingerIntegral_eq (hg.hellingerIntegral_map α P Q)

end MeasurableEmbedding
