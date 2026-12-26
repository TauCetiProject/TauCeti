/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder.Inequality

/-!
# Openness of the Muckenhoupt condition `A_p`

An `A_p` weight for a doubling measure belongs to `A_{p - δ}` for some `δ > 0`, and `δ` and the new
constant depend only on `p`, the doubling constant and a bound for `[w]_{A_p}`.

## Main results

* `MeasureTheory.Measure.muckenhouptApConst_le_of_setLAverage_rpow_le`: a reverse Hölder inequality
  with exponent `s` and constant `C` for the dual weight `w ^ (-(p - 1)⁻¹)`, `1 ≤ p`, gives
  `[w]_{A_q} ≤ C ^ (p - 1) * [w]_{A_p}` for `q = 1 + (p - 1) / s`.
* `TauCeti.exists_isMuckenhouptAp_sub`: openness, uniformly over all doubling measures with
  constant `D` and all weights with `[w]_{A_p} ≤ K`.
* `MeasureTheory.Measure.IsMuckenhouptAp.exists_lt_isMuckenhouptAp`: an `A_p` weight for a doubling
  measure is an `A_q` weight for some `q < p`.

## Proof

The dual weight `σ = w ^ (-(p - 1)⁻¹)` is an `A_{p'}` weight, `p' = p / (p - 1)`, so it satisfies
a reverse Hölder inequality with some exponent `1 + ε`. Since `σ ^ (1 + ε) = w ^ (-(q - 1)⁻¹)` for
`q = 1 + (p - 1) / (1 + ε) < p`, this bounds the `A_q` products of `w` by its `A_p` products.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* R. R. Coifman and C. Fefferman, *Weighted norm inequalities for maximal functions and singular
  integrals*, Studia Math. **51** (1974), 241–250.
-/

public section

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal

universe u

namespace MeasureTheory.Measure

/-- **A reverse Hölder inequality for the dual weight lowers the exponent of `A_p`.** Let `1 ≤ p`
and `σ = w ^ (-(p - 1)⁻¹)`. If `(⨍_B σ ^ s dμ) ^ (1 / s) ≤ C ⨍_B σ dμ` for every open ball `B` of
positive radius, then `[w]_{A_q} ≤ C ^ (p - 1) * [w]_{A_p}` for `q = 1 + (p - 1) / s`. Neither `w`
nor the balls need be measurable, and `s` is any real number. -/
theorem muckenhouptApConst_le_of_setLAverage_rpow_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {p s : ℝ} (hp : 1 ≤ p) {w : X → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ (x : X) (r : ℝ), 0 < r → (⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ s ∂μ) ^ s⁻¹ ≤
      C * ⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) :
    μ.muckenhouptApConst (1 + (p - 1) / s) w ≤ C ^ (p - 1) * μ.muckenhouptApConst p w := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.2 hp
  refine muckenhouptApConst_le_iff.2 fun x r hr ↦ ?_
  have hexp : -((p - 1) / s)⁻¹ = -(p - 1)⁻¹ * s := by rw [inv_div]; ring
  simp only [add_sub_cancel_left, hexp, ENNReal.rpow_mul]
  rw [div_eq_inv_mul, ENNReal.rpow_mul]
  calc (⨍⁻ z in ball x r, w z ∂μ) *
        ((⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ s ∂μ) ^ s⁻¹) ^ (p - 1)
      ≤ (⨍⁻ z in ball x r, w z ∂μ) * (C * ⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
        gcongr
        exact hC x r hr
    _ = C ^ (p - 1) * ((⨍⁻ z in ball x r, w z ∂μ) *
          (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, mul_left_comm]
    _ ≤ C ^ (p - 1) * μ.muckenhouptApConst p w := by
        gcongr
        exact setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x r

end MeasureTheory.Measure

namespace TauCeti

/-- **Openness of `A_p`, with uniform constants.** For `D`, `1 < p` and `K` there are
`0 < δ < p - 1` and `K'` such that for every doubling measure `μ` with constant `D` on a
pseudometric Borel space (in a fixed universe), every `A_p` weight `w` with `[w]_{A_p} ≤ K` is an
`A_{p - δ}` weight with `[w]_{A_{p - δ}} ≤ K'`. -/
theorem exists_isMuckenhouptAp_sub (D : ℝ≥0) {p : ℝ} (hp : 1 < p) (K : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < p - 1 ∧ ∃ K' : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X]
      [MeasurableSpace X] [BorelSpace X] {μ : Measure X}, IsDoubling μ D → ∀ {w : X → ℝ≥0∞},
        μ.IsMuckenhouptAp p w → μ.muckenhouptApConst p w ≤ K →
          μ.IsMuckenhouptAp (p - δ) w ∧ μ.muckenhouptApConst (p - δ) w ≤ K' := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hpq := Real.HolderConjugate.conjExponent hp
  have hq : 0 ≤ p.conjExponent - 1 := hpq.symm.sub_one_pos.le
  have hdual : 1 - p.conjExponent = -(p - 1)⁻¹ := by
    rw [Real.conjExponent]
    field_simp
    ring
  obtain ⟨ε, hε, C, hRH⟩ :=
    exists_setLAverage_rpow_rpow_inv_le_mul_setLAverage_of_isMuckenhouptAp p.conjExponent D
      (K ^ (p.conjExponent - 1))
  have hlt : (p - 1) / (1 + ε) < p - 1 := div_lt_self hp1 (by linarith)
  have hpos : 0 < (p - 1) / (1 + ε) := by positivity
  refine ⟨p - 1 - (p - 1) / (1 + ε), sub_pos.2 hlt, sub_lt_self _ hpos, C ^ (p - 1) * K,
    fun {X} _ _ _ {μ} hD {w} hw hK ↦ ?_⟩
  rw [show p - (p - 1 - (p - 1) / (1 + ε)) = 1 + (p - 1) / (1 + ε) by ring]
  have hle : μ.muckenhouptApConst (1 + (p - 1) / (1 + ε)) w ≤ (C ^ (p - 1) * K : ℝ≥0) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp1.le]
    refine (Measure.muckenhouptApConst_le_of_setLAverage_rpow_le hp.le fun x r _ ↦ ?_).trans
      (mul_le_mul_right hK _)
    rw [← hdual]
    refine hRH hD ((Measure.isMuckenhouptAp_rpow_one_sub_iff hpq).2 hw) ?_ x r
    rw [Measure.muckenhouptApConst_rpow_one_sub hpq, ENNReal.coe_rpow_of_nonneg _ hq]
    exact ENNReal.rpow_le_rpow hK hq
  exact ⟨⟨by linarith, hw.aemeasurable, hw.ae_pos, hw.ae_lt_top, hw.measure_ball_lt_top,
    hle.trans_lt ENNReal.coe_lt_top⟩, hle⟩

end TauCeti

namespace MeasureTheory.Measure

/-- **Openness of `A_p`.** An `A_p` weight for a doubling measure on a pseudometric Borel space is
an `A_q` weight for some `q < p`. For `q` depending only on `p`, the doubling constant and a bound
for `[w]_{A_p}` see `TauCeti.exists_isMuckenhouptAp_sub`. -/
theorem IsMuckenhouptAp.exists_lt_isMuckenhouptAp {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {D : ℝ≥0} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : μ.IsMuckenhouptAp p w) (hD : IsDoubling μ D) : ∃ q < p, μ.IsMuckenhouptAp q w := by
  obtain ⟨δ, hδ, -, K', h⟩ :=
    exists_isMuckenhouptAp_sub D hw.one_lt (μ.muckenhouptApConst p w).toNNReal
  exact ⟨p - δ, sub_lt_self p hδ, (h hD hw (ENNReal.coe_toNNReal hw.const_lt_top.ne).ge).1⟩

end MeasureTheory.Measure
