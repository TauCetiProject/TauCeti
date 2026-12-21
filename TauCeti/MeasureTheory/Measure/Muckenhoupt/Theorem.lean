/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.WeakType
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# Openness of `A_p` and Muckenhoupt's theorem

This file proves the uniform self-improvement (openness) property of Muckenhoupt `A_p` weights and
**Muckenhoupt's theorem** for the weighted strong-type `(p, p)` boundedness of the uncentred
Hardy–Littlewood maximal operator on a pseudometric space `(X, μ)` with a doubling measure `μ`.
All constants depend uniformly on `(D, p, K)` for weights with `[w]_{A_p} ≤ K`. For the
necessity direction `[w]_{A_p} ≤ C` from weak-type or strong-type `(p, p)` bounds, see
`TauCeti.MeasureTheory.Measure.Muckenhoupt.WeakType`.

## Main results

* `TauCeti.exists_apConst_sub_le`: **uniform openness (self-improvement)** of `A_p`: given
  `D : ℝ≥0`, `1 < p`, and `K : ℝ≥0`, there exist `0 < δ < p - 1` and `K' < ∞` such that every
  `w ∈ A_p` with `[w]_{A_p} ≤ K` satisfies `w ∈ A_{p - δ}` with `[w]_{A_{p - δ}} ≤ K'`.
* `TauCeti.IsMuckenhouptAp.exists_lt_isMuckenhouptAp`: per-weight corollary of openness.
* `TauCeti.exists_lintegral_rpow_uncenteredMaximalFunction_le`: **Muckenhoupt's theorem
  (uniform sufficiency)**: given `D : ℝ≥0`, `1 < p`, and `K : ℝ≥0`, there exists `C < ∞` such
  that for every `w ∈ A_p` with `[w]_{A_p} ≤ K`,
  `∫⁻ x, M_u f x ^ p ∂(μ.withDensity w) ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`.
* `TauCeti.IsMuckenhouptAp.exists_lintegral_rpow_uncenteredMaximalFunction_le`: per-weight
  corollary of Muckenhoupt's theorem.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*,
  Trans. Amer. Math. Soc. **165** (1972), 207–226.
* R. R. Coifman and C. Fefferman, *Weighted norm inequalities for maximal functions and
  singular integrals*, Studia Math. **51** (1974), 241–250.
* J. Duoandikoetxea, *Fourier Analysis*, Grad. Stud. Math. **29**, AMS (2001), Chapter 7.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- **Uniform openness (self-improvement) of `A_p`:** given `D : ℝ≥0`, `1 < p`, and `K : ℝ≥0`,
there exist `0 < δ < p - 1` and `K' < ∞` (depending only on `D, p, K`) such that on every
locally finite open-positive `D`-doubling pseudometric space `(X, μ)` and for every `w ∈ A_p`
with `[w]_{A_p} ≤ K`, we have `w ∈ A_{p - δ}` and `[w]_{A_{p - δ}} ≤ K'`. -/
theorem exists_apConst_sub_le (D : ℝ≥0) {p : ℝ} (hp : 1 < p) (K : ℝ≥0) :
    ∃ (δ : ℝ) (K' : ℝ≥0∞), 0 < δ ∧ δ < p - 1 ∧ K' < ∞ ∧
      ∀ {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
        {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure],
        IsDoubling μ D → ∀ {w : X → ℝ≥0∞}, IsMuckenhouptAp μ p w →
          muckenhouptApConst μ p w ≤ K →
          IsMuckenhouptAp μ (p - δ) w ∧ muckenhouptApConst μ (p - δ) w ≤ K' := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hp' : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  obtain ⟨ε, C, hε0, hC, hRH⟩ := exists_reverseHolder D hp' (K ^ (p - 1)⁻¹)
  have h1ε : 1 < 1 + ε := lt_add_of_pos_right 1 hε0
  set q : ℝ := 1 + (p - 1) / (1 + ε)
  set δ : ℝ := p - q
  have h1q : 1 < q := lt_add_of_pos_right 1 (div_pos hp1 (by linarith))
  have hqp : q < p := by have : (p - 1) / (1 + ε) < p - 1 := div_lt_self hp1 h1ε; linarith
  have hpδ : p - δ = q := by dsimp only [δ]; ring
  set K' : ℝ≥0∞ := C ^ (p - 1) * K
  have hK' : K' < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp1.le hC.ne) ENNReal.coe_lt_top
  refine ⟨δ, K', sub_pos.2 hqp, by linarith, hK', ?_⟩
  intro X _ _ _ μ _ _ hD w hw hK
  rw [hpδ]
  have hdualK : muckenhouptApConst μ (p / (p - 1)) (fun x ↦ w x ^ (-(p - 1)⁻¹)) ≤
      ((K ^ (p - 1)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [muckenhouptApConst_dual hp, ENNReal.coe_rpow_of_nonneg K hinv.le]
    exact ENNReal.rpow_le_rpow hK hinv.le
  have hRHw := hRH hD hw.dual hdualK
  have hexp : (-(q - 1)⁻¹) = (-(p - 1)⁻¹) * (1 + ε) := by
    have hq1 : q - 1 = (p - 1) / (1 + ε) := by ring
    rw [hq1, inv_div]; ring
  have hle : muckenhouptApConst μ q w ≤ K' := by
    refine muckenhouptApConst_le fun x r hr ↦ ?_
    have hpow : (⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ) ^ (q - 1) ≤
        C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
      have hq1_eq : q - 1 = (1 / (1 + ε)) * (p - 1) := by dsimp only [q]; ring
      rw [show ⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ =
          ⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) ∂μ by
        congr 1; ext z; rw [← ENNReal.rpow_mul, ← hexp]]
      calc (⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) ∂μ) ^ (q - 1)
          = ((⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) ∂μ) ^ (1 / (1 + ε))) ^
              (p - 1) := by rw [← ENNReal.rpow_mul, ← hq1_eq]
        _ ≤ (C * ⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) :=
            ENNReal.rpow_le_rpow (hRHw x r hr) hp1.le
        _ = C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) :=
            ENNReal.mul_rpow_of_nonneg _ _ hp1.le
    calc (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ) ^ (q - 1)
        ≤ (⨍⁻ z in ball x r, w z ∂μ) *
            (C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by gcongr
      _ = C ^ (p - 1) * ((⨍⁻ z in ball x r, w z ∂μ) *
            (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by ring
      _ ≤ C ^ (p - 1) * muckenhouptApConst μ p w := by
          gcongr; exact setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x hr
      _ ≤ K' := by dsimp only [K']; gcongr
  exact ⟨⟨h1q, hw.aemeasurable, hw.ae_pos, hw.ae_lt_top, hle.trans_lt hK'⟩, hle⟩

/-- Per-weight corollary of `TauCeti.exists_apConst_sub_le`: if `w ∈ A_p` (`1 < p`), then there
exists `1 < q < p` such that `w ∈ A_q`. -/
theorem IsMuckenhouptAp.exists_lt_isMuckenhouptAp {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {D : ℝ≥0} (hD : IsDoubling μ D) {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptAp μ p w) :
    ∃ q : ℝ, 1 < q ∧ q < p ∧ IsMuckenhouptAp μ q w := by
  obtain ⟨δ, _, hδ0, hδp, _, hopen⟩ :=
    exists_apConst_sub_le D hw.one_lt (muckenhouptApConst μ p w).toNNReal
  exact ⟨p - δ, by linarith, by linarith,
    (hopen hD hw (by rw [ENNReal.coe_toNNReal hw.const_lt_top.ne])).1⟩

/-- **Muckenhoupt's theorem (uniform sufficiency):** given `D : ℝ≥0`, `1 < p`, and `K : ℝ≥0`,
there exists `C < ∞` (depending only on `D, p, K`) such that on every locally finite
open-positive `D`-doubling pseudometric space `(X, μ)` and for every `w ∈ A_p` with
`[w]_{A_p} ≤ K`, the uncentred Hardy–Littlewood maximal operator satisfies
`∫⁻ x, M_u f x ^ p ∂(μ.withDensity w) ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`
for every `f : X → E` that is a.e. measurable with respect to `μ.withDensity w`. -/
theorem exists_lintegral_rpow_uncenteredMaximalFunction_le (D : ℝ≥0) {p : ℝ} (hp : 1 < p)
    (K : ℝ≥0) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
        {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
        [ESeminormedAddMonoid E]
        {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure],
        IsDoubling μ D → ∀ {w : X → ℝ≥0∞}, IsMuckenhouptAp μ p w →
          muckenhouptApConst μ p w ≤ K →
          ∀ (f : X → E), AEMeasurable f (μ.withDensity w) →
            ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
              C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  have hp0 : 0 < p := one_pos.trans hp
  obtain ⟨δ, K', hδ0, hδp, hK', hopen⟩ := exists_apConst_sub_le D hp K
  set q : ℝ := p - δ
  have h1q : 1 < q := by linarith
  have hq0 : 0 < q := one_pos.trans h1q
  have hqp : q < p := by linarith
  set θ : ℝ := 1 - q / p
  have hθ0 : 0 < θ := sub_pos.2 ((div_lt_one hp0).2 hqp)
  have hθ1 : θ < 1 := sub_lt_self _ (div_pos hq0 hp0)
  have hp_eq : p⁻¹ = (1 - θ) / q := by simp only [θ]; field_simp [hp0.ne', hq0.ne']; ring
  set A₀ : ℝ≥0∞ := (D : ℝ≥0∞) ^ (2 * q) * K'
  set C : ℝ≥0∞ := ENNReal.ofReal (p / (p - q)) *
    (A₀ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q))) *
    ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ (p - q))
  have hCfin : C < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) hK')
      ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top
  refine ⟨C, hCfin, ?_⟩
  intro X _ _ _ E _ _ _ _ μ _ _ hD w hw hK f hf
  obtain ⟨hwq, hK'w⟩ := hopen hD hw hK
  set ν := μ.withDensity w
  have hac : μ ≪ ν := withDensity_absolutelyContinuous' hw.aemeasurable
    (hw.ae_pos.mono fun _ hx ↦ hx.ne')
  -- Interpolate between weighted weak-type `(q, q)` and strong-type `(∞, ∞)` via Marcinkiewicz.
  have hM := lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup
    (T := uncenteredMaximalFunction μ) (μ := ν) (ν := ν) (p₀ := q) (q₀ := q) (p := p) (q := p)
    (b := 1) (d := 1 / 2) (e := 1 / 2) (A₀ := A₀)
    hf (measurable_uncenteredMaximalFunction μ f).aemeasurable hq0 le_rfl hθ0 hθ1 hp_eq hp_eq
    zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (fun g h hg _ ↦ .of_forall fun x ↦
      uncenteredMaximalFunction_add_le (hg.mono_ac hac).eNorm x)
    (fun g hg r ↦ by
      rw [div_self hq0.ne', ENNReal.rpow_one]
      have hweak : r ^ q * ν {x | r < uncenteredMaximalFunction μ g x} ≤
          A₀ * ∫⁻ x, ‖g x‖ₑ ^ q * w x ∂μ :=
        (hwq.rpow_mul_meas_lt_uncenteredMaximalFunction_le hD ((hg.mono_ac hac).eNorm) r).trans
          (by dsimp only [A₀]; gcongr)
      refine hweak.trans_eq ?_
      congr 1
      rw [show ν = μ.withDensity w from rfl,
        lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
          ((hg.mono_ac hac).eNorm.pow_const q)]
      refine lintegral_congr fun x ↦ mul_comm _ _)
    (fun g _ ↦ .of_forall fun x ↦ by
      rw [ENNReal.ofReal_one, one_mul]
      exact (uncenteredMaximalFunction_le_eLpNormEssSup μ g x).trans
        (eLpNormEssSup_mono_measure g hac))
  simpa only [div_self hp0.ne', ENNReal.rpow_one] using hM

/-- Per-weight corollary of `TauCeti.exists_lintegral_rpow_uncenteredMaximalFunction_le`: if
`w ∈ A_p` (`1 < p`), then `M_u` is strong-type `(p, p)` with respect to `μ.withDensity w`. -/
theorem IsMuckenhouptAp.exists_lintegral_rpow_uncenteredMaximalFunction_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [ESeminormedAddMonoid E]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {D : ℝ≥0}
    (hD : IsDoubling μ D) {p : ℝ} {w : X → ℝ≥0∞} (hw : IsMuckenhouptAp μ p w) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (f : X → E), AEMeasurable f (μ.withDensity w) →
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
        C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  obtain ⟨C, hC, hM⟩ :=
    TauCeti.exists_lintegral_rpow_uncenteredMaximalFunction_le D hw.one_lt
      (muckenhouptApConst μ p w).toNNReal
  exact ⟨C, hC, hM hD hw (by rw [ENNReal.coe_toNNReal hw.const_lt_top.ne])⟩

end TauCeti
