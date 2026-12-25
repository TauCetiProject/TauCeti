/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Extrapolation.Algorithm
public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Extrapolation.RubioDeFrancia
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Strong

/-!
# The Rubio de Francia majorant is an `A₁` weight

Let `M_u` be the uncentred maximal function of a measure `μ` on a pseudometric space with measurable
open sets, and let `R h = ∑ₖ (2C)⁻ᵏ M_uᵏ h` be the majorant of `h ≥ 0` given by the Rubio de Francia
algorithm (`TauCeti.rubioDeFrancia`). We show that `R h` is an `A₁` weight for `μ`, with
`[R h]_{A₁} ≤ 2C`, when `C` is a finite bound for `M_u` on an `Lᵖ` space containing `h`, under the
hypotheses listed below.

## Main results

* `MeasureTheory.Measure.isMuckenhouptA1_rubioDeFrancia`: `μ` is finite on balls, `1 ≤ p ≤ ∞`, `M_u`
  is bounded on `Lᵖ(ν)` with finite constant `C` for a measure `ν` with `μ ≪ ν`, and `h ∈ Lᵖ(ν)` has
  nonzero integral with respect to `μ`. In extrapolation, `ν` is a weighted measure `w dμ`.
* `TauCeti.IsDoubling.isMuckenhouptA1_rubioDeFrancia`: `μ` is locally finite and doubling with
  constant `D`, `1 < p < ∞`, `h ∈ Lᵖ(μ)` has nonzero integral, and `C` is any finite constant with
  `D ^ (2 / p) p / (p - 1) ≤ C`.

The other two properties of the majorant are `TauCeti.le_rubioDeFrancia` (`h ≤ R h`) and
`TauCeti.eLpNorm_rubioDeFrancia_le` (`‖R h‖_p ≤ 2 ‖h‖_p`).

## References

* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. **106**
  (1984), 533–547.
* D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of Rubio
  de Francia*, Operator Theory: Advances and Applications **215**, Birkhäuser, 2011, Chapter 3.
-/

public section

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {p C : ℝ≥0∞} {h : X → ℝ≥0∞}

/-- **The Rubio de Francia majorant is an `A₁` weight.** Let open sets be measurable and `μ` be
finite on every open ball, and let the uncentred maximal function of `μ` be bounded on `Lᵖ(ν)` with
finite constant `C`, where `1 ≤ p` and `μ ≪ ν`. If `h : X → ℝ≥0∞` lies in `Lᵖ(ν)` and its integral
with respect to `μ` is not zero, then `R h = ∑ₖ (2C)⁻ᵏ M_uᵏ h` is an `A₁` weight for `μ` with
`[R h]_{A₁} ≤ 2C`. -/
theorem MeasureTheory.Measure.isMuckenhouptA1_rubioDeFrancia
    (hball : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞) {ν : Measure X} (hμν : μ ≪ ν) (hp : 1 ≤ p)
    (hC : C ≠ ∞)
    (hbound : ∀ u : X → ℝ≥0∞, AEMeasurable u ν →
      eLpNorm (uncenteredMaximalFunction μ u) p ν ≤ C * eLpNorm u p ν)
    (hh : eLpNorm h p ν ≠ ∞) (h0 : ∫⁻ x, h x ∂μ ≠ 0) :
    μ.IsMuckenhouptA1 (rubioDeFrancia (uncenteredMaximalFunction μ) C h) ∧
      μ.muckenhouptA1Const (rubioDeFrancia (uncenteredMaximalFunction μ) C h) ≤ 2 * C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hhν : AEMeasurable h ν := (aestronglyMeasurable_of_eLpNorm_ne_top hh).aemeasurable
  have hM (ρ : Measure X) (u : X → ℝ≥0∞) (_ : AEMeasurable u ρ) :
      AEMeasurable (uncenteredMaximalFunction μ u) ρ :=
    (measurable_uncenteredMaximalFunction μ u).aemeasurable
  have hpos (x : X) : uncenteredMaximalFunction μ h x ≠ 0 := fun hx ↦ h0 <| by
    simpa only [eNorm_eq_self] using
      lintegral_enorm_eq_zero_of_uncenteredMaximalFunction_eq_zero (fun r ↦ (hball x r).ne) hx
  have hC0 : C ≠ 0 := by
    rintro rfl
    have hzero := (eLpNorm_eq_zero_iff hp0).1
      (le_antisymm ((hbound h hhν).trans_eq (zero_mul _)) zero_le)
    exact h0 (lintegral_eq_zero_of_ae_eq_zero
      ((hzero.filter_mono hμν.ae_le).mono fun x hx ↦ (hpos x hx).elim))
  have hle : μ.muckenhouptA1Const (rubioDeFrancia (uncenteredMaximalFunction μ) C h) ≤ 2 * C :=
    Measure.muckenhouptA1Const_le_of_ae_le <| .of_forall <| apply_rubioDeFrancia_le (hM μ)
      (fun _ hu ↦ uncenteredMaximalFunction_tsum_le hu)
      (fun c u hc _ x ↦
        (uncenteredMaximalFunction_const_smul (c := c) hc u x).le) hC0 hC (hhν.mono_ac hμν)
  have h2C : 2 * C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC
  refine ⟨⟨aemeasurable_rubioDeFrancia (hM μ) C (hhν.mono_ac hμν), .of_forall fun x ↦ ?_,
    hμν.ae_le (ae_lt_top_of_eLpNorm_ne_top hp0 ?_), hball, hle.trans_lt h2C.lt_top⟩, hle⟩
  · rw [rubioDeFrancia_eq_add]
    refine (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 h2C) ?_).trans_le le_add_self
    exact ((pos_iff_ne_zero.2 (hpos x)).trans_le (le_rubioDeFrancia _ C _ x)).ne'
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hh)
      (eLpNorm_rubioDeFrancia_le (hM ν) hp hbound hhν)

/-- **The Rubio de Francia majorant for a doubling measure.** Let `μ` be a locally finite doubling
measure with constant `D` on a pseudometric space with measurable open sets, let `1 < p < ∞`, and
let `C` be a finite constant with `D ^ (2 / p) p / (p - 1) ≤ C`. If `h : X → ℝ≥0∞` lies in `Lᵖ(μ)`
and its integral is not zero, then `R h = ∑ₖ (2C)⁻ᵏ M_uᵏ h` is an `A₁` weight with
`[R h]_{A₁} ≤ 2C`. -/
theorem TauCeti.IsDoubling.isMuckenhouptA1_rubioDeFrancia [IsLocallyFiniteMeasure μ] {D : ℝ≥0}
    (hD : IsDoubling μ D) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hDC : ENNReal.ofReal ((D : ℝ) ^ (2 / p.toReal) * (p.toReal / (p.toReal - 1))) ≤ C)
    (hC : C ≠ ∞) (hh : eLpNorm h p μ ≠ ∞) (h0 : ∫⁻ x, h x ∂μ ≠ 0) :
    μ.IsMuckenhouptA1 (rubioDeFrancia (uncenteredMaximalFunction μ) C h) ∧
      μ.muckenhouptA1Const (rubioDeFrancia (uncenteredMaximalFunction μ) C h) ≤ 2 * C :=
  Measure.isMuckenhouptA1_rubioDeFrancia (fun x r ↦ (hD.measure_ball_ne_top x r).lt_top) .rfl hp.le
    hC (fun u _ ↦ (eLpNorm_uncenteredMaximalFunction_le_of_isDoubling hD u hp hp_top).trans
      (by gcongr)) hh h0
