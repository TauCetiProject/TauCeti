/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Analysis.Convex.LogConcave
-- Proof-only: rpow continuity, Hölder's inequality, midpoint rewrite, layer-cake, and continuity.
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Continuity

/-!
# Ageing classes of life distributions

In reliability theory, the wear properties of a nonnegative random lifetime with law `μ` on `ℝ`
are classified through its survival function `S(t) = μ.real (Ioi t)`:

* **Increasing failure rate (`IsIFR`)**: `μ (Iio 0) = 0` and `x ↦ μ (Ioi x)` is log-concave on the
  whole line `ℝ`.
* **Increasing failure rate in average (`IsIFRA`)**: `μ (Iio 0) = 0` and `S(t) ^ α ≤ S(α t)` for
  `t ≥ 0` and `0 < α ≤ 1`.
* **New better than used (`IsNBU`)**: `μ (Iio 0) = 0` and `S(s + t) ≤ S(s) S(t)` for `s, t ≥ 0`.
* **New better than used in expectation (`IsNBUE`)**: `μ (Iio 0) = 0`, `Integrable id μ`, and
  `∫ x, max (x - t) 0 ∂μ ≤ S(t) ∫ x, x ∂μ` for `t ≥ 0`.
* **Decreasing failure rate (`IsDFR`)**: `μ (Iio 0) = 0` and `S(a s + b t) ≤ S(s) ^ a S(t) ^ b`
  for `s, t ≥ 0`, `a, b ≥ 0`, `a + b = 1` (log-convexity of `S` on `[0, ∞)`).

## Main definitions

* `TauCeti.Reliability.IsIFR`: increasing failure rate.
* `TauCeti.Reliability.IsIFRA`: increasing failure rate in average.
* `TauCeti.Reliability.IsNBU`: new better than used.
* `TauCeti.Reliability.IsNBUE`: new better than used in expectation.
* `TauCeti.Reliability.IsDFR`: decreasing failure rate.

## Main statements

* `TauCeti.Reliability.isIFR_iff`: a finite measure `μ` on `ℝ` is IFR if and only if
  `μ (Iio 0) = 0` and `S(y + h) S(x) ≤ S(x + h) S(y)` for all `x ≤ y` and `h ≥ 0`.
* `TauCeti.Reliability.IsIFR.measure_Ioi_zero_eq_zero_or_one`: an IFR probability measure satisfies
  `μ (Ioi 0) = 0` or `μ (Ioi 0) = 1`.
* `TauCeti.Reliability.IsIFR.isIFRA`, `TauCeti.Reliability.IsIFRA.isNBU`, and
  `TauCeti.Reliability.IsNBU.isNBUE`: the chain of implications `IFR ⇒ IFRA ⇒ NBU ⇒ NBUE`.
* `TauCeti.Reliability.isDFR_bind`: mixtures of DFR laws under a kernel are DFR.
* `TauCeti.Reliability.isIFR_dirac`, `TauCeti.Reliability.isDFR_dirac_zero`: Dirac laws at
  nonnegative points are IFR, and the Dirac law at `0` is DFR.

## References

* J. Enger, *Om IFRA-fördelningar*, course note, Matematisk statistik, KTH (SF2937),
  https://www.math.kth.se/matstat/gru/sf2937/ifra.pdf: Definition 1, Sats 1 and Sats 3.
* R. E. Barlow and F. Proschan, *Statistical Theory of Reliability and Life Testing*, Holt,
  Rinehart and Winston, 1975, Chapters 3 and 4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace TauCeti.Reliability

/-! ### Definitions -/

/-- Increasing failure rate: a measure on `[0, ∞)` whose survival function `x ↦ μ (Ioi x)` is
log-concave on `ℝ`. -/
def IsIFR (μ : Measure ℝ) : Prop :=
  μ (Iio 0) = 0 ∧ TauCeti.LogConcave fun x : ℝ ↦ μ (Ioi x)

/-- Increasing failure rate in average: `μ (Iio 0) = 0` and `S(t) ^ α ≤ S(α t)` for `t ≥ 0` and
`0 < α ≤ 1`. -/
def IsIFRA (μ : Measure ℝ) : Prop :=
  μ (Iio 0) = 0 ∧
    ∀ t, 0 ≤ t → ∀ α : ℝ, 0 < α → α ≤ 1 → μ.real (Ioi t) ^ α ≤ μ.real (Ioi (α * t))

/-- New better than used: `μ (Iio 0) = 0` and `S(s + t) ≤ S(s) S(t)` for `s, t ≥ 0`. -/
def IsNBU (μ : Measure ℝ) : Prop :=
  μ (Iio 0) = 0 ∧
    ∀ s t, 0 ≤ s → 0 ≤ t → μ.real (Ioi (s + t)) ≤ μ.real (Ioi s) * μ.real (Ioi t)

/-- New better than used in expectation: a measure on `[0, ∞)` with a finite mean `m` and
`∫ max (x - t) 0 dμ ≤ S(t) m` for `t ≥ 0`. -/
def IsNBUE (μ : Measure ℝ) : Prop :=
  μ (Iio 0) = 0 ∧ Integrable id μ ∧
    ∀ t, 0 ≤ t → ∫ x, max (x - t) 0 ∂μ ≤ μ.real (Ioi t) * ∫ x, x ∂μ

/-- Decreasing failure rate: a measure on `[0, ∞)` whose survival function is log-convex on
`[0, ∞)`. -/
def IsDFR (μ : Measure ℝ) : Prop :=
  μ (Iio 0) = 0 ∧
    ∀ s t a b : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ a → 0 ≤ b → a + b = 1 →
      μ.real (Ioi (a * s + b * t)) ≤ μ.real (Ioi s) ^ a * μ.real (Ioi t) ^ b

variable {μ : Measure ℝ}

/-- Unfolding lemma for `IsIFR`. -/
theorem isIFR_def : IsIFR μ ↔ μ (Iio 0) = 0 ∧ TauCeti.LogConcave fun x : ℝ ↦ μ (Ioi x) :=
  Iff.rfl

/-- Unfolding lemma for `IsIFRA`. -/
theorem isIFRA_def :
    IsIFRA μ ↔ μ (Iio 0) = 0 ∧
      ∀ t, 0 ≤ t → ∀ α : ℝ, 0 < α → α ≤ 1 → μ.real (Ioi t) ^ α ≤ μ.real (Ioi (α * t)) :=
  Iff.rfl

/-- Unfolding lemma for `IsNBU`. -/
theorem isNBU_def :
    IsNBU μ ↔ μ (Iio 0) = 0 ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → μ.real (Ioi (s + t)) ≤ μ.real (Ioi s) * μ.real (Ioi t) :=
  Iff.rfl

/-- Unfolding lemma for `IsNBUE`. -/
theorem isNBUE_def :
    IsNBUE μ ↔ μ (Iio 0) = 0 ∧ Integrable id μ ∧
      ∀ t, 0 ≤ t → ∫ x, max (x - t) 0 ∂μ ≤ μ.real (Ioi t) * ∫ x, x ∂μ :=
  Iff.rfl

/-- Unfolding lemma for `IsDFR`. -/
theorem isDFR_def :
    IsDFR μ ↔ μ (Iio 0) = 0 ∧
      ∀ s t a b : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ a → 0 ≤ b → a + b = 1 →
        μ.real (Ioi (a * s + b * t)) ≤ μ.real (Ioi s) ^ a * μ.real (Ioi t) ^ b :=
  Iff.rfl

/-- An IFR measure gives zero mass to `(-∞, 0)`. -/
theorem IsIFR.measure_Iio_zero (h : IsIFR μ) : μ (Iio 0) = 0 := h.left

/-- The survival function `x ↦ μ (Ioi x)` of an IFR measure is log-concave on `ℝ`. -/
theorem IsIFR.logConcave_measure_Ioi (h : IsIFR μ) :
    TauCeti.LogConcave fun x : ℝ ↦ μ (Ioi x) := h.right

/-- An IFRA measure gives zero mass to `(-∞, 0)`. -/
theorem IsIFRA.measure_Iio_zero (h : IsIFRA μ) : μ (Iio 0) = 0 := h.left

/-- The defining power inequality of an IFRA measure. -/
theorem IsIFRA.rpow_measureReal_Ioi_le (h : IsIFRA μ) {t α : ℝ} (ht : 0 ≤ t) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) : μ.real (Ioi t) ^ α ≤ μ.real (Ioi (α * t)) :=
  h.right t ht α hα₀ hα₁

/-- An NBU measure gives zero mass to `(-∞, 0)`. -/
theorem IsNBU.measure_Iio_zero (h : IsNBU μ) : μ (Iio 0) = 0 := h.left

/-- The defining submultiplicativity inequality of an NBU measure. -/
theorem IsNBU.measureReal_Ioi_add_le (h : IsNBU μ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    μ.real (Ioi (s + t)) ≤ μ.real (Ioi s) * μ.real (Ioi t) :=
  h.right s t hs ht

/-- An NBUE measure gives zero mass to `(-∞, 0)`. -/
theorem IsNBUE.measure_Iio_zero (h : IsNBUE μ) : μ (Iio 0) = 0 := h.left

/-- An NBUE measure has finite first moment. -/
theorem IsNBUE.integrable_id (h : IsNBUE μ) : Integrable id μ := h.right.left

/-- The defining mean residual life inequality of an NBUE measure. -/
theorem IsNBUE.integral_max_sub_zero_le (h : IsNBUE μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, max (x - t) 0 ∂μ ≤ μ.real (Ioi t) * ∫ x, x ∂μ :=
  h.right.right t ht

/-- A DFR measure gives zero mass to `(-∞, 0)`. -/
theorem IsDFR.measure_Iio_zero (h : IsDFR μ) : μ (Iio 0) = 0 := h.left

/-- The defining log-convexity inequality of a DFR measure. -/
theorem IsDFR.measureReal_Ioi_combo_le (h : IsDFR μ) {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    μ.real (Ioi (a * s + b * t)) ≤ μ.real (Ioi s) ^ a * μ.real (Ioi t) ^ b :=
  h.right s t a b hs ht ha hb hab

/-! ### IFR through conditional survival -/

/-- **IFR through conditional survival.** A finite measure `μ` on `ℝ` is IFR if and only if
`μ (Iio 0) = 0` and, for every `h ≥ 0`, the conditional survival `S(x + h) / S(x)` is nonincreasing
in `x`, written in cross-multiplied form `S(y + h) S(x) ≤ S(x + h) S(y)` for `x ≤ y`. -/
theorem isIFR_iff [IsFiniteMeasure μ] :
    IsIFR μ ↔ μ (Iio 0) = 0 ∧ ∀ x y h : ℝ, x ≤ y → 0 ≤ h →
      μ.real (Ioi (y + h)) * μ.real (Ioi x) ≤ μ.real (Ioi (x + h)) * μ.real (Ioi y) := by
  constructor
  · intro hIFR
    refine ⟨hIFR.measure_Iio_zero, fun x y h hxy hh ↦ ?_⟩
    have htp := hIFR.logConcave_measure_Ioi.mul_le_mul_add_sub (s := x) (u := x + h) (t := y + h)
      (by linarith) (by linarith)
    rw [show x + (y + h) - (x + h) = y by ring, mul_comm (μ (Ioi x))] at htp
    have hfin : μ (Ioi (x + h)) * μ (Ioi y) ≠ ∞ :=
      ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
    simpa only [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin htp
  · rintro ⟨h0, hcond⟩
    have hanti : Antitone fun x : ℝ ↦ μ (Ioi x) := fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)
    refine ⟨h0, hanti.logConcave_of_midpoint fun x y ↦ ?_⟩
    rw [TauCeti.midpoint_eq_add_div_two]
    have hprod : μ (Ioi x) * μ (Ioi y) ≤ μ (Ioi ((x + y) / 2)) * μ (Ioi ((x + y) / 2)) := by
      have hreal : μ.real (Ioi x) * μ.real (Ioi y) ≤
          μ.real (Ioi ((x + y) / 2)) * μ.real (Ioi ((x + y) / 2)) := by
        rcases le_total x y with hxy | hyx
        · have h := hcond x ((x + y) / 2) ((y - x) / 2) (by linarith) (by linarith)
          rw [show (x + y) / 2 + (y - x) / 2 = y by ring,
            show x + (y - x) / 2 = (x + y) / 2 by ring, mul_comm] at h
          exact h
        · have h := hcond y ((x + y) / 2) ((x - y) / 2) (by linarith) (by linarith)
          rw [show (x + y) / 2 + (x - y) / 2 = x by ring,
            show y + (x - y) / 2 = (x + y) / 2 by ring] at h
          exact h
      have hfinL : μ (Ioi x) * μ (Ioi y) ≠ ∞ :=
        ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
      have hfinR : μ (Ioi ((x + y) / 2)) * μ (Ioi ((x + y) / 2)) ≠ ∞ :=
        ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
      exact (ENNReal.toReal_le_toReal hfinL hfinR).mp (by simpa [measureReal_def] using hreal)
    have hrpow := ENNReal.rpow_le_rpow hprod (show (0 : ℝ) ≤ 1 / 2 by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)] at hrpow
    simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one] using hrpow

/-! ### Chain of implications: IFR ⇒ IFRA ⇒ NBU ⇒ NBUE -/

/-- For an IFR probability measure and positive `t', δ`, log-concavity between `-δ` and `t'`
bounds `μ.real (Ioi 0)` below by `μ.real (Ioi t') ^ (δ / (t' + δ))`. -/
private theorem IsIFR.rpow_measureReal_Ioi_le_zero [IsProbabilityMeasure μ] (h : IsIFR μ)
    {t' δ : ℝ} (ht' : 0 < t') (hδ : 0 < δ) :
    μ.real (Ioi t') ^ (δ / (t' + δ)) ≤ μ.real (Ioi 0) := by
  have hneg : μ (Ioi (-δ)) = 1 := by
    have hIic : μ (Iic (-δ)) = 0 :=
      measure_mono_null (Iic_subset_Iio.mpr (neg_lt_zero.mpr hδ)) h.measure_Iio_zero
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hIic, tsub_zero]
  have hlc := h.logConcave_measure_Ioi.rpow_mul_rpow_le (x := -δ) (y := t') (a := t' / (t' + δ))
    (b := δ / (t' + δ)) (by positivity) (by positivity) (by field_simp)
  have hcombo : (t' / (t' + δ)) • (-δ) + (δ / (t' + δ)) • t' = 0 := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hneg, ENNReal.one_rpow, one_mul, hcombo] at hlc
  simpa only [measureReal_def, ENNReal.toReal_rpow] using
    ENNReal.toReal_mono (measure_ne_top μ _) hlc

/-- An IFR probability measure has no partial atom at `0`: either `μ (Ioi 0) = 0` (so `μ = δ_0`)
or `μ (Ioi 0) = 1`. -/
theorem IsIFR.measure_Ioi_zero_eq_zero_or_one [IsProbabilityMeasure μ] (h : IsIFR μ) :
    μ (Ioi 0) = 0 ∨ μ (Ioi 0) = 1 := by
  by_cases h0 : μ (Ioi 0) = 0
  · exact Or.inl h0
  right
  refine le_antisymm prob_le_one ?_
  have hpos : (0 : ℝ≥0∞) < μ {y : ℝ | 0 < id y} := by
    simpa only [id_eq, ← Set.Ioi_def] using pos_iff_ne_zero.mpr h0
  obtain ⟨t', ht', hn⟩ := Measure.exists_lt_lt_measure_setOf_lt μ hpos
  have ht'_ne : μ.real (Ioi t') ≠ 0 := by
    simp only [id_eq] at hn
    rw [Set.Ioi_def] at hn
    exact (ENNReal.toReal_pos hn.ne' (measure_ne_top μ _)).ne'
  have hexp : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) / (t' + 1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hδ0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiv := hδ0.div ((tendsto_const_nhds (x := t')).add hδ0) (by linarith)
    rw [add_zero, zero_div] at hdiv
    exact hdiv
  have hlim : Tendsto (fun k : ℕ ↦
      μ.real (Ioi t') ^ ((1 / ((k : ℝ) + 1)) / (t' + 1 / ((k : ℝ) + 1)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow ht'_ne).tendsto.comp hexp
  have h1 : 1 ≤ μ.real (Ioi 0) := le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (Eventually.of_forall fun k ↦ h.rpow_measureReal_Ioi_le_zero ht' (by positivity))
  simpa only [ENNReal.ofReal_one, ofReal_measureReal (measure_ne_top μ _)]
    using ENNReal.ofReal_le_ofReal h1

/-- **IFR implies IFRA** for probability measures. -/
theorem IsIFR.isIFRA [IsProbabilityMeasure μ] (h : IsIFR μ) : IsIFRA μ := by
  refine ⟨h.measure_Iio_zero, fun t ht α hα₀ hα₁ ↦ ?_⟩
  rcases h.measure_Ioi_zero_eq_zero_or_one with h0 | h1
  · have hμt : μ (Ioi t) = 0 := measure_mono_null (Ioi_subset_Ioi ht) h0
    rw [measureReal_def, hμt, ENNReal.toReal_zero, Real.zero_rpow hα₀.ne']
    exact measureReal_nonneg
  · have hlc := h.logConcave_measure_Ioi.rpow_mul_rpow_le (x := t) (y := 0) (a := α) (b := 1 - α)
      hα₀.le (sub_nonneg.mpr hα₁) (by ring)
    rw [h1, ENNReal.one_rpow, mul_one, smul_eq_mul, smul_zero, add_zero] at hlc
    simpa only [measureReal_def, ENNReal.toReal_rpow] using
      ENNReal.toReal_mono (measure_ne_top μ _) hlc

/-- **IFRA implies NBU** for finite measures (in particular, for probability measures). -/
theorem IsIFRA.isNBU [IsFiniteMeasure μ] (h : IsIFRA μ) : IsNBU μ := by
  refine ⟨h.measure_Iio_zero, fun s t hs ht ↦ ?_⟩
  have hS0 : μ.real (Ioi 0) = 0 ∨ 1 ≤ μ.real (Ioi 0) := by
    have hhalf := h.rpow_measureReal_Ioi_le le_rfl (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    rw [mul_zero] at hhalf
    have hsq := mul_self_le_mul_self (Real.rpow_nonneg measureReal_nonneg _) hhalf
    rw [← Real.rpow_add' measureReal_nonneg (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hsq
    rcases (measureReal_nonneg (μ := μ) (s := Ioi 0)).eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr (by nlinarith)
  have hzero : ∀ u, 0 ≤ u → μ.real (Ioi u) ≤ μ.real (Ioi 0) * μ.real (Ioi u) := by
    intro u hu
    rcases hS0 with h0 | h1
    · have hle : μ.real (Ioi u) ≤ 0 := h0 ▸ measureReal_mono (Ioi_subset_Ioi hu)
      rw [le_antisymm hle measureReal_nonneg]; positivity
    · exact le_mul_of_one_le_left measureReal_nonneg h1
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add]
    exact hzero t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [add_zero, mul_comm]
    exact hzero s hs.le
  rcases (measureReal_nonneg (μ := μ) (s := Ioi (s + t))).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have hst : 0 < s + t := add_pos hs ht
  have hs_le := h.rpow_measureReal_Ioi_le hst.le (div_pos hs hst)
    ((div_le_one hst).mpr (by linarith))
  have ht_le := h.rpow_measureReal_Ioi_le hst.le (div_pos ht hst)
    ((div_le_one hst).mpr (by linarith))
  rw [div_mul_cancel₀ _ hst.ne'] at hs_le ht_le
  calc μ.real (Ioi (s + t))
      = μ.real (Ioi (s + t)) ^ (s / (s + t) + t / (s + t)) := by
        rw [← add_div, div_self hst.ne', Real.rpow_one]
    _ = μ.real (Ioi (s + t)) ^ (s / (s + t)) * μ.real (Ioi (s + t)) ^ (t / (s + t)) :=
        Real.rpow_add hpos _ _
    _ ≤ μ.real (Ioi s) * μ.real (Ioi t) :=
        mul_le_mul hs_le ht_le (Real.rpow_nonneg measureReal_nonneg _) measureReal_nonneg

/-- **NBU with finite mean implies NBUE.** No finiteness hypothesis on `μ` is needed beyond
`Integrable id μ`. -/
theorem IsNBU.isNBUE (h : IsNBU μ) (hμ : Integrable id μ) : IsNBUE μ := by
  refine ⟨h.measure_Iio_zero, hμ, fun t ht ↦ ?_⟩
  have hnn : 0 ≤ᵐ[μ] id := by
    rw [EventuallyLE, ae_iff]
    exact measure_mono_null (fun x hx ↦ not_le.mp hx) h.measure_Iio_zero
  have hg_int {s : ℝ} (hs : 0 ≤ s) : Integrable (fun x : ℝ ↦ max (x - s) 0) μ := by
    refine hμ.mono' (by fun_prop) ?_
    filter_upwards [hnn] with x (hx : 0 ≤ x)
    rw [Real.norm_of_nonneg (le_max_right _ _), id_eq]
    exact max_le (by linarith) hx
  have hL : ∫ x, max (x - t) 0 ∂μ = ∫ u in Ioi (0 : ℝ), μ.real (Ioi (t + u)) :=
    (hg_int ht).integral_max_sub_zero_eq_integral_measureReal_Ioi
  have hR : ∫ x, x ∂μ = ∫ u in Ioi (0 : ℝ), μ.real (Ioi u) := by
    have hae : (fun x : ℝ ↦ x) =ᵐ[μ] fun x ↦ max (x - 0) 0 :=
      hnn.mono fun x (hx : 0 ≤ x) ↦ by simp only [sub_zero, max_eq_left hx]
    simpa only [zero_add] using
      (integral_congr_ae hae).trans
        (hg_int le_rfl).integral_max_sub_zero_eq_integral_measureReal_Ioi
  have htail : IntegrableOn (fun u : ℝ ↦ μ.real (Ioi u)) (Ioi 0) := by
    simpa only [zero_add] using (hg_int le_rfl).integrableOn_measureReal_Ioi_add
  rw [hL, hR, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg) (htail.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  exact h.measureReal_Ioi_add_le ht hu.le

/-! ### Mixtures of DFR laws -/

/-- **Mixtures of DFR laws are DFR.** For any measure `ρ` and kernel `κ` into `ℝ` whose mixture
`κ ∘ₘ ρ` is finite (in particular, whenever `ρ` is a probability measure and `κ` is a Markov
kernel), if `κ a` is DFR for `ρ`-almost every `a`, then `κ ∘ₘ ρ` is DFR. -/
theorem isDFR_bind {α : Type*} [MeasurableSpace α] (ρ : Measure α) (κ : Kernel α ℝ)
    [IsFiniteMeasure (κ ∘ₘ ρ)] (h : ∀ᵐ a ∂ρ, IsDFR (κ a)) : IsDFR (κ ∘ₘ ρ) := by
  have h0 : (κ ∘ₘ ρ) (Iio 0) = 0 := by
    rw [Measure.bind_apply measurableSet_Iio κ.aemeasurable]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h] with x hx
    exact hx.measure_Iio_zero
  have hfin_ae : ∀ᵐ x ∂ρ, κ x (Ioi 0) < ∞ := by
    refine ae_lt_top (κ.measurable_coe measurableSet_Ioi) ?_
    rw [← Measure.bind_apply measurableSet_Ioi κ.aemeasurable]
    exact measure_ne_top (κ ∘ₘ ρ) _
  refine ⟨h0, fun s t a b hs ht ha hb hab ↦ ?_⟩
  have hle : (κ ∘ₘ ρ) (Ioi (a * s + b * t)) ≤
      (κ ∘ₘ ρ) (Ioi s) ^ a * (κ ∘ₘ ρ) (Ioi t) ^ b := by
    rw [Measure.bind_apply measurableSet_Ioi κ.aemeasurable,
      Measure.bind_apply measurableSet_Ioi κ.aemeasurable,
      Measure.bind_apply measurableSet_Ioi κ.aemeasurable]
    calc ∫⁻ x, κ x (Ioi (a * s + b * t)) ∂ρ
        ≤ ∫⁻ x, κ x (Ioi s) ^ a * κ x (Ioi t) ^ b ∂ρ := by
          refine lintegral_mono_ae ?_
          filter_upwards [h, hfin_ae] with x hx hxf
          have hxs : κ x (Ioi s) ≠ ∞ :=
            ne_top_of_le_ne_top hxf.ne (measure_mono (Ioi_subset_Ioi hs))
          have hxt : κ x (Ioi t) ≠ ∞ :=
            ne_top_of_le_ne_top hxf.ne (measure_mono (Ioi_subset_Ioi ht))
          have hxst : κ x (Ioi (a * s + b * t)) ≠ ∞ :=
            ne_top_of_le_ne_top hxf.ne (measure_mono (Ioi_subset_Ioi (by positivity)))
          calc κ x (Ioi (a * s + b * t))
              = ENNReal.ofReal ((κ x).real (Ioi (a * s + b * t))) := (ofReal_measureReal hxst).symm
            _ ≤ ENNReal.ofReal ((κ x).real (Ioi s) ^ a * (κ x).real (Ioi t) ^ b) :=
                ENNReal.ofReal_le_ofReal (hx.measureReal_Ioi_combo_le hs ht ha hb hab)
            _ = κ x (Ioi s) ^ a * κ x (Ioi t) ^ b := by
                rw [ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
                  ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg ha,
                  ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hb,
                  ofReal_measureReal hxs, ofReal_measureReal hxt]
      _ ≤ (∫⁻ x, κ x (Ioi s) ∂ρ) ^ a * (∫⁻ x, κ x (Ioi t) ∂ρ) ^ b :=
          ENNReal.lintegral_mul_norm_pow_le
            (κ.measurable_coe measurableSet_Ioi).aemeasurable
            (κ.measurable_coe measurableSet_Ioi).aemeasurable ha hb hab
  have htop : (κ ∘ₘ ρ) (Ioi s) ^ a * (κ ∘ₘ ρ) (Ioi t) ^ b ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha (measure_ne_top _ _))
      (ENNReal.rpow_ne_top_of_nonneg hb (measure_ne_top _ _))
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_rpow] using
    ENNReal.toReal_mono htop hle

/-! ### Basic examples and sharpness checks -/

/-- Every Dirac mass at a nonnegative point is IFR. -/
theorem isIFR_dirac {c : ℝ} (hc : 0 ≤ c) : IsIFR (Measure.dirac c) := by
  refine ⟨by simp [hc], ?_⟩
  have hfun : (fun x : ℝ ↦ Measure.dirac c (Ioi x)) = (Iio c).indicator fun _ ↦ (1 : ℝ≥0∞) := by
    ext x
    by_cases hxc : x < c <;> simp [hxc]
  rw [hfun]
  exact (convex_Iio c).logConcave_indicator 1

/-- The Dirac mass at `0` is DFR. -/
theorem isDFR_dirac_zero : IsDFR (Measure.dirac 0) := by
  refine ⟨by simp, fun s t a b hs ht _ _ _ ↦ ?_⟩
  have hst : 0 ≤ a * s + b * t := by positivity
  have hzero : (Measure.dirac (0 : ℝ)).real (Ioi (a * s + b * t)) = 0 := by
    simp [measureReal_def, not_lt.mpr hst]
  rw [hzero]
  positivity

/-- Numerical refutation shared by the sharpness examples at `S = 1 / 2`, `α = 1 / 2`. -/
private theorem not_rpow_half_le_half : ¬ ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 2) :=
  not_le.mpr <| by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)

/-- Sharpness of `[IsFiniteMeasure μ]` in `isIFR_iff`: the infinite measure `∞ • δ_0 + δ_1`
satisfies `μ (Iio 0) = 0` and the real conditional-survival inequality everywhere, yet is not
IFR. -/
example : ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧
    (∀ x y h : ℝ, x ≤ y → 0 ≤ h →
      μ.real (Ioi (y + h)) * μ.real (Ioi x) ≤ μ.real (Ioi (x + h)) * μ.real (Ioi y)) ∧
    ¬ IsIFR μ := by
  let μ : Measure ℝ := (∞ : ℝ≥0∞) • Measure.dirac 0 + Measure.dirac 1
  refine ⟨μ, by simp [μ], ?_, ?_⟩
  · intro x y h hxy hh
    have hval (z : ℝ) : μ.real (Ioi z) = if 0 ≤ z ∧ z < 1 then 1 else 0 := by
      rw [measureReal_def]
      by_cases h0 : z < 0
      · have hnot : ¬ (0 ≤ z ∧ z < 1) := fun h ↦ h0.not_ge h.left
        simp [μ, h0, hnot]
      · have h0' : 0 ≤ z := not_lt.mp h0
        by_cases h1 : z < 1 <;> simp [μ, h0, h0', h1]
    simp only [hval]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> try linarith
    · exact absurd ⟨by linarith, by linarith⟩ h4
    · exact absurd ⟨by linarith, by linarith⟩ h3
    · exact absurd ⟨by linarith, by linarith⟩ h3
  · intro hIFR
    have hlc := hIFR.logConcave_measure_Ioi.rpow_mul_rpow_le (x := (-1 : ℝ)) (y := (1 / 2 : ℝ))
      (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 / 4 : ℝ) • (-1 : ℝ) + (3 / 4 : ℝ) • (1 / 2 : ℝ) = 1 / 8 := by norm_num
    rw [hcomb] at hlc
    have hL : μ (Ioi (-1 : ℝ)) = ∞ := by simp [μ]
    have hM : μ (Ioi (1 / 2 : ℝ)) = 1 := by simp [μ]; norm_num
    have hR : μ (Ioi (1 / 8 : ℝ)) = 1 := by simp [μ]; norm_num
    rw [hL, hM, hR, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.one_rpow, mul_one] at hlc
    exact ENNReal.top_ne_one (top_le_iff.mp hlc).symm

/-- Sharpness of `[IsProbabilityMeasure μ]` in `IsIFR.isIFRA`: the sub-probability measure
`(1 / 2) • δ_1` is finite and IFR, yet fails IFRA at `t = 0`, `α = 1 / 2`. -/
example : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ IsIFR μ ∧ ¬ IsIFRA μ := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  refine ⟨μ, hfin, ?_, ?_⟩
  · refine ⟨by simp [μ], ?_⟩
    have hfun : (fun x : ℝ ↦ μ (Ioi x)) = (Iio (1 : ℝ)).indicator fun _ ↦ (1 / 2 : ℝ≥0∞) := by
      ext x
      by_cases hx : x < 1 <;> simp [μ, hx]
    rw [hfun]
    exact (convex_Iio (1 : ℝ)).logConcave_indicator (1 / 2)
  · intro hIFRA
    have h := hIFRA.rpow_measureReal_Ioi_le (t := 0) le_rfl (α := 1 / 2) (by norm_num) (by norm_num)
    have hval : μ.real (Ioi 0) = 1 / 2 := by simp [μ, measureReal_def]
    rw [mul_zero, hval] at h
    exact not_rpow_half_le_half h

/-- A probability measure with a partial atom at `0`, `(1 / 2) • δ_0 + (1 / 2) • δ_1`, is neither
IFRA nor IFR. -/
example : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧ ¬ IsIFRA μ ∧ ¬ IsIFR μ := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hnotIFRA : ¬ IsIFRA μ := by
    intro hIFRA
    have h := hIFRA.rpow_measureReal_Ioi_le (t := 1 / 2) (by norm_num) (α := 1 / 2)
      (by norm_num) (by norm_num)
    have h1 : μ.real (Ioi (1 / 2 : ℝ)) = 1 / 2 := by simp [μ, measureReal_def]; norm_num
    have h2 : μ.real (Ioi (1 / 2 * (1 / 2) : ℝ)) = 1 / 2 := by simp [μ, measureReal_def]; norm_num
    rw [h1, h2] at h
    exact not_rpow_half_le_half h
  exact ⟨μ, hprob, by simp [μ], hnotIFRA, fun h ↦ hnotIFRA h.isIFRA⟩

/-- Helper for the sharpness example of `IsIFRA.isNBU`: the harmonic atom sum has finite upper
tails on `(0, ∞)` and infinite mass on `(0, ∞)`. -/
private theorem measure_dirac_one_add_sum_tails {ν : Measure ℝ}
    (hν : ν = Measure.dirac 1 + Measure.sum fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 2))) :
    ν (Iio 0) = 0 ∧ ν (Ioi 0) = ∞ ∧ ∀ t : ℝ, 0 < t → ν (Ioi t) ≠ ∞ := by
  subst hν
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · simp only [FunLike.coe_add, Pi.add_apply, Measure.sum_apply _ measurableSet_Iio,
      Measure.dirac_apply' _ measurableSet_Iio]
    have h1 : (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) 1 = 0 := by simp
    have h2 : ∀ n : ℕ, (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (1 / ((n : ℝ) + 2)) = 0 := fun n ↦
      indicator_of_notMem (not_lt.mpr (by positivity)) _
    simp_rw [h1, h2]
    simp
  · simp only [FunLike.coe_add, Pi.add_apply, Measure.sum_apply _ measurableSet_Ioi,
      Measure.dirac_apply' _ measurableSet_Ioi]
    have hterm : ∀ n : ℕ, (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (1 / ((n : ℝ) + 2)) = 1 :=
      fun n ↦ indicator_of_mem (show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity) _
    simp_rw [hterm]
    simp
  · have hsum : (Measure.sum fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 2))) (Ioi t) < ∞ := by
      rw [Measure.sum_apply _ measurableSet_Ioi]
      have hsupp : Function.support (fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 2)) (Ioi t)) ⊆
          (Finset.range ⌈1 / t⌉₊ : Set ℕ) := by
        intro n hn
        simp only [Function.mem_support, ne_eq, Measure.dirac_apply' _ measurableSet_Ioi,
          indicator_apply_eq_zero, Pi.one_apply, one_ne_zero, imp_false, not_not, mem_Ioi] at hn
        have hlt : (n : ℝ) < 1 / t := by
          have : t * ((n : ℝ) + 2) < 1 := (lt_div_iff₀ (by positivity)).mp hn
          have : (n : ℝ) + 2 < 1 / t := (lt_div_iff₀' ht).mpr this
          linarith
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt))
      rw [tsum_eq_sum (s := Finset.range ⌈1 / t⌉₊) fun n hn ↦ by
        by_contra hne; exact hn (Finset.mem_coe.mp (hsupp hne))]
      exact ENNReal.sum_lt_top.mpr fun n _ ↦ measure_lt_top _ _
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hsum.ne⟩

/-- Sharpness of `[IsFiniteMeasure μ]` in `IsIFRA.isNBU`: the infinite measure
`δ_1 + ∑' n, δ_{1 / (n + 2)}` is IFRA yet fails NBU at `s = 0`, `t = 1 / 2`. -/
example : ∃ μ : Measure ℝ, IsIFRA μ ∧ ¬ IsNBU μ := by
  set ν : Measure ℝ := Measure.dirac 1 + Measure.sum fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 2))
  obtain ⟨hneg, h0, hfin⟩ := measure_dirac_one_add_sum_tails (ν := ν) rfl
  refine ⟨ν, ⟨hneg, fun t ht α hα₀ hα₁ ↦ ?_⟩, ?_⟩
  · rcases ht.eq_or_lt with rfl | htpos
    · rw [mul_zero, measureReal_def, h0, ENNReal.toReal_top, Real.zero_rpow hα₀.ne']
    · rcases le_or_gt 1 t with ht1 | ht1
      · have hzero : ν (Ioi t) = 0 := by
          simp only [ν, FunLike.coe_add, Pi.add_apply, Measure.sum_apply _ measurableSet_Ioi,
            Measure.dirac_apply' _ measurableSet_Ioi]
          have h1 : (Ioi t).indicator (1 : ℝ → ℝ≥0∞) 1 = 0 :=
            indicator_of_notMem (not_lt.mpr ht1) _
          have h2 : ∀ n : ℕ, (Ioi t).indicator (1 : ℝ → ℝ≥0∞) (1 / ((n : ℝ) + 2)) = 0 := fun n ↦ by
            have hle : 1 / ((n : ℝ) + 2) ≤ t := by
              have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
              linarith
            exact indicator_of_notMem (not_lt.mpr hle) _
          simp_rw [h1, h2]
          simp
        rw [measureReal_def, hzero, ENNReal.toReal_zero, Real.zero_rpow hα₀.ne']
        exact measureReal_nonneg
      · have hge1 : 1 ≤ ν.real (Ioi t) := by
          have hd : (1 : ℝ≥0∞) ≤ ν (Ioi t) :=
            (show (1 : ℝ≥0∞) = Measure.dirac 1 (Ioi t) by simp [ht1]).trans_le le_self_add
          rw [measureReal_def]
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (hfin t htpos) hd
        have hmono : ν.real (Ioi t) ≤ ν.real (Ioi (α * t)) :=
          ENNReal.toReal_mono (hfin (α * t) (mul_pos hα₀ htpos))
            (measure_mono (Ioi_subset_Ioi (mul_le_of_le_one_left htpos.le hα₁)))
        exact (Real.rpow_le_self_of_one_le hge1 hα₁).trans hmono
  · intro hNBU
    have h := hNBU.measureReal_Ioi_add_le (s := 0) (t := 1 / 2) le_rfl (by norm_num)
    have hS0 : ν.real (Ioi 0) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_top]
    have hS1 : 1 ≤ ν.real (Ioi (1 / 2 : ℝ)) := by
      have hd : (1 : ℝ≥0∞) ≤ ν (Ioi (1 / 2 : ℝ)) :=
        (show (1 : ℝ≥0∞) = Measure.dirac 1 (Ioi (1 / 2 : ℝ)) by simp; norm_num).trans_le le_self_add
      rw [measureReal_def]
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (hfin (1 / 2) (by norm_num)) hd
    rw [zero_add, hS0, zero_mul] at h
    linarith

/-- Call-site check: `isDFR_bind` applies directly to a probability measure and a Markov kernel. -/
example {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    (κ : Kernel α ℝ) [IsMarkovKernel κ] (h : ∀ᵐ a ∂ρ, IsDFR (κ a)) : IsDFR (κ ∘ₘ ρ) :=
  isDFR_bind ρ κ h

end TauCeti.Reliability
