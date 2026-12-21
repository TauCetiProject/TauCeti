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

This file proves the self-improvement (openness) property of Muckenhoupt `A_p` weights and
**Muckenhoupt's theorem** characterizing the weighted strong-type `(p, p)` boundedness of the
uncentred Hardy–Littlewood maximal operator on a metric space `(X, μ)` with a doubling
measure `μ`.

## Main results

* `TauCeti.IsMuckenhouptAp.exists_lt_isMuckenhouptAp`: **openness (self-improvement)** of `A_p`:
  if `w ∈ A_p` (`1 < p`), there exists `1 < q < p` such that `w ∈ A_q`.
* `TauCeti.IsMuckenhouptAp.exists_lintegral_rpow_uncenteredMaximalFunction_le`:
  **Muckenhoupt's theorem (sufficiency)**: if `w ∈ A_p` (`1 < p`), then the uncentred maximal
  operator `uncenteredMaximalFunction μ` is strong-type `(p, p)` with respect to
  `μ.withDensity w`.
* `TauCeti.muckenhouptApConst_le_of_strongType`: **Muckenhoupt's theorem (necessity)**:
  if `uncenteredMaximalFunction μ` is strong-type `(p, p)` with constant `C` for
  `μ.withDensity w`, then `[w]_{A_p} ≤ C`.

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

section OpennessAndMuckenhoupt

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {D : ℝ≥0} {p : ℝ} {w : X → ℝ≥0∞}

/-- **Openness (self-improvement) of `A_p`:** if `w ∈ A_p` (`1 < p`), then there exists
`1 < q < p` such that `w ∈ A_q`. -/
theorem IsMuckenhouptAp.exists_lt_isMuckenhouptAp [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w) :
    ∃ q : ℝ, 1 < q ∧ q < p ∧ IsMuckenhouptAp μ q w := by
  have hp1 : 0 < p - 1 := sub_pos.2 hw.one_lt
  obtain ⟨ε, C, hε0, hC, hRH⟩ := (hw.dual).exists_reverseHolder hD
  have h1ε : 1 < 1 + ε := lt_add_of_pos_right 1 hε0
  set q : ℝ := 1 + (p - 1) / (1 + ε)
  have h1q : 1 < q := lt_add_of_pos_right 1 (div_pos hp1 (by linarith))
  have hqp : q < p := by
    have : (p - 1) / (1 + ε) < p - 1 := div_lt_self hp1 h1ε
    linarith
  have hexp : (-(q - 1)⁻¹) = (-(p - 1)⁻¹) * (1 + ε) := by
    have hq1 : q - 1 = (p - 1) / (1 + ε) := by ring
    rw [hq1, inv_div]; ring
  refine ⟨q, h1q, hqp, h1q, hw.aemeasurable, hw.ae_pos, hw.ae_lt_top, ?_⟩
  -- Apply the reverse Hölder inequality for the dual weight `w^{-(p-1)⁻¹}` on each ball.
  have hle : muckenhouptApConst μ q w ≤ C ^ (p - 1) * muckenhouptApConst μ p w := by
    refine muckenhouptApConst_le fun x r hr ↦ ?_
    have hrh := hRH x r hr
    have hpow : (⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ) ^ (q - 1) ≤
        C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
      have hcongr : ⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ =
          ⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) ∂μ := by
        congr 1; ext z; rw [← ENNReal.rpow_mul, ← hexp]
      rw [hcongr]
      have hq1_eq : q - 1 = (1 / (1 + ε)) * (p - 1) := by
        have hq1 : q - 1 = (p - 1) / (1 + ε) := by ring
        rw [hq1]; ring
      calc (⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) ∂μ) ^ (q - 1)
          = ((⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) ∂μ) ^ (1 / (1 + ε))) ^
              (p - 1) := by rw [← ENNReal.rpow_mul, ← hq1_eq]
        _ ≤ (C * ⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) :=
            ENNReal.rpow_le_rpow hrh hp1.le
        _ = C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) :=
            ENNReal.mul_rpow_of_nonneg _ _ hp1.le
    calc (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ) ^ (q - 1)
        ≤ (⨍⁻ z in ball x r, w z ∂μ) *
            (C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by gcongr
      _ = C ^ (p - 1) *
            ((⨍⁻ z in ball x r, w z ∂μ) *
              (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by ring
      _ ≤ C ^ (p - 1) * muckenhouptApConst μ p w := by
          gcongr; exact setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x hr
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp1.le hC.ne) hw.const_lt_top)

/-- **Muckenhoupt's theorem (sufficiency):** if `w ∈ A_p` (`1 < p`), then there exists a finite
constant `C < ∞` such that the uncentred Hardy–Littlewood maximal operator satisfies the
weighted strong-type `(p, p)` bound
`∫⁻ x, M_u f x ^ p ∂(μ.withDensity w) ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`
for every `f : X → E` that is a.e. measurable with respect to `μ.withDensity w`. -/
theorem IsMuckenhouptAp.exists_lintegral_rpow_uncenteredMaximalFunction_le
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [ESeminormedAddMonoid E]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (f : X → E), AEMeasurable f (μ.withDensity w) →
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
        C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  obtain ⟨q, h1q, hqp, hwq⟩ := hw.exists_lt_isMuckenhouptAp hD
  have hq0 : 0 < q := one_pos.trans h1q
  set ν := μ.withDensity w
  have hac : μ ≪ ν := withDensity_absolutelyContinuous' hw.aemeasurable
    (hw.ae_pos.mono fun _ hx ↦ hx.ne')
  set θ : ℝ := 1 - q / p
  have hθ0 : 0 < θ := sub_pos.2 ((div_lt_one hp0).2 hqp)
  have hθ1 : θ < 1 := sub_lt_self _ (div_pos hq0 hp0)
  have hp_eq : p⁻¹ = (1 - θ) / q := by simp only [θ]; field_simp [hp0.ne', hq0.ne']; ring
  set A₀ : ℝ≥0∞ := (D : ℝ≥0∞) ^ (2 * q) * muckenhouptApConst μ q w
  set C : ℝ≥0∞ := ENNReal.ofReal (p / (p - q)) *
    (A₀ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q))) *
    ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ (p - q))
  have hCfin : C < ∞ := by
    have hA₀ : A₀ < ∞ := ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) hwq.const_lt_top
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hA₀ ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top
  refine ⟨C, hCfin, fun f hf ↦ ?_⟩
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
      have hweak := hwq.rpow_mul_meas_lt_uncenteredMaximalFunction_le hD
        ((hg.mono_ac hac).eNorm) r
      refine hweak.trans_eq ?_
      congr 1
      rw [show ν = μ.withDensity w from rfl,
        lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
          ((hg.mono_ac hac).eNorm.pow_const q)]
      refine lintegral_congr fun x ↦ mul_comm _ _)
    (fun g _ ↦ .of_forall fun x ↦ by
      rw [ENNReal.ofReal_one, one_mul]
      dsimp only
      exact (uncenteredMaximalFunction_le_eLpNormEssSup μ g x).trans
        (eLpNormEssSup_mono_measure g hac))
  simpa only [div_self hp0.ne', ENNReal.rpow_one] using hM

/-- **Muckenhoupt's theorem (necessity):** if `M_u` satisfies the weighted strong-type `(p, p)`
bound with constant `C` for all a.e. measurable nonnegative functions, then `[w]_{A_p} ≤ C`. -/
theorem muckenhouptApConst_le_of_strongType (hp : 1 < p) (hw : AEMeasurable w μ)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ ∞) {C : ℝ≥0∞}
    (hstrong : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ →
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
        C * ∫⁻ x, f x ^ p * w x ∂μ) :
    muckenhouptApConst μ p w ≤ C := by
  have hp0 : 0 < p := one_pos.trans hp
  refine muckenhouptApConst_le_of_weakType hp hw hfin fun f hf t ↦ ?_
  calc t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x}
      ≤ t ^ p * (μ.withDensity w) {x | t ^ p ≤ uncenteredMaximalFunction μ f x ^ p} := by
        gcongr
        exact fun hx ↦ ENNReal.rpow_le_rpow hx.le hp0.le
    _ ≤ ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) :=
        mul_meas_ge_le_lintegral₀
          ((measurable_uncenteredMaximalFunction μ f).pow_const p).aemeasurable _
    _ ≤ C * ∫⁻ x, f x ^ p * w x ∂μ := hstrong f hf

end OpennessAndMuckenhoupt

end TauCeti

