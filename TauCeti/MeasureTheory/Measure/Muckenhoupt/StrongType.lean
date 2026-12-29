/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint
import TauCeti.MeasureTheory.Measure.Muckenhoupt.Necessity
import TauCeti.MeasureTheory.Measure.Muckenhoupt.Openness
import TauCeti.MeasureTheory.Measure.Muckenhoupt.WeakType

/-!
# Strong-type maximal inequalities for Muckenhoupt weights

Let `μ` be a doubling measure with constant `D` on a pseudometric space with measurable open sets,
and let `M_u` be the uncentred Hardy–Littlewood maximal operator of `μ`. If `w ∈ A_q` and `q < p`,
then `M_u` is bounded on `Lᵖ(w dμ)`. Muckenhoupt's theorem is the case `q = p` on a pseudometric
Borel space, with a constant uniform in `μ` and `w`, together with its converse.

## Main results

* `MeasureTheory.Measure.IsMuckenhouptAp.lintegral_rpow_uncenteredMaximalFunction_le_of_lt`: for
  `w ∈ A_q` and `q < p`, the bound
  `∫ (M_u f)^p w dμ ≤ 2^p * p / (p - q) * D^(2q) * [w]_{A_q} * ∫ ‖f‖^p w dμ` for every `f`.
* `TauCeti.exists_lintegral_rpow_uncenteredMaximalFunction_le`: Muckenhoupt's theorem,
  `∫ (M_u f)^p w dμ ≤ C * ∫ ‖f‖^p w dμ` for `w ∈ A_p`, with `C` depending only on `D`, `p` and
  a bound for `[w]_{A_p}`.
* `MeasureTheory.Measure.isMuckenhouptAp_iff_exists_lintegral_rpow_uncenteredMaximalFunction_le`:
  if `μ` is finite on every ball, `1 < p`, and `w` is a.e. measurable with `0 < w < ∞` a.e., then
  this inequality for some finite `C` and all a.e. strongly measurable `f : X → ℂ` is equivalent
  to `w ∈ A_p`.

## Proof

The weak type `(q, q)` inequality for `w dμ`
(`MeasureTheory.Measure.IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le`) and the
bound `M_u f ≤ ‖f‖_∞` are interpolated by the Marcinkiewicz theorem
`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup`. A function `f` that is
not measurable is first replaced by a measurable minorant of `‖f‖` with the same integral over
every set. For `w ∈ A_p` this applies with some `q < p`, by the openness of `A_p`
(`TauCeti.exists_isMuckenhouptAp_sub`). The converse is
`MeasureTheory.Measure.muckenhouptApConst_le_of_strongType`.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
-/

public section

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

universe u v

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}
  {p q : ℝ} {w : X → ℝ≥0∞}

namespace MeasureTheory.Measure

/-- The bound of `IsMuckenhouptAp.lintegral_rpow_uncenteredMaximalFunction_le_of_lt` for a
measurable function `g : X → ℝ≥0∞`. -/
private theorem IsMuckenhouptAp.lintegral_rpow_uncenteredMaximalFunction_le_of_measurable
    [OpensMeasurableSpace X] (hw : μ.IsMuckenhouptAp q w) (hD : IsDoubling μ D) (hqp : q < p)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, uncenteredMaximalFunction μ g x ^ p * w x ∂μ ≤
      ENNReal.ofReal (2 ^ p * (p / (p - q))) * ((D : ℝ≥0∞) ^ (2 * q) * μ.muckenhouptApConst q w) *
        ∫⁻ x, g x ^ p * w x ∂μ := by
  have hq : 0 < q := one_pos.trans hw.one_lt
  have hp : 0 < p := hq.trans hqp
  have hac : μ ≪ μ.withDensity w :=
    withDensity_absolutelyContinuous' hw.aemeasurable (hw.ae_pos.mono fun _ hx ↦ hx.ne')
  have hν {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (s : ℝ) :
      ∫⁻ x, f x ^ s ∂(μ.withDensity w) = ∫⁻ x, f x ^ s * w x ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable (hf.pow_const s)]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have hM := measurable_uncenteredMaximalFunction μ g
  have hexp : p⁻¹ = (1 - (1 - q / p)) / q := by field_simp; ring
  have key := lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup
    (T := fun f : X → ℝ≥0∞ ↦ uncenteredMaximalFunction μ f) (b := 1) (d := 1 / 2) (e := 1 / 2)
    (P := fun f ↦ AEMeasurable f (μ.withDensity w))
    (A₀ := (D : ℝ≥0∞) ^ (2 * q) * μ.muckenhouptApConst q w)
    (hg.aemeasurable (μ := μ.withDensity w)).eNorm
    (hM.aemeasurable (μ := μ.withDensity w)) hq le_rfl (sub_pos.2 ((div_lt_one hp).2 hqp))
    (sub_lt_self _ (div_pos hq hp)) hexp hexp (by norm_num) (by norm_num) (by norm_num)
    (fun _S hS ↦ hg.aemeasurable.indicator₀ hS)
    (fun f h hf _ ↦ .of_forall fun x ↦
      uncenteredMaximalFunction_add_le (hf.mono_ac hac).eNorm x)
    (fun f hf t ↦ by
      simpa only [div_self hq.ne', ENNReal.rpow_one, eNorm_eq_self, hν (hf.mono_ac hac)] using
        hw.rpow_mul_meas_lt_uncenteredMaximalFunction_le hD f t)
    (fun f _ ↦ .of_forall fun x ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using
        (uncenteredMaximalFunction_le_eLpNormEssSup μ f x).trans
          (eLpNormEssSup_mono_measure f hac))
  simp only [div_self hp.ne', ENNReal.rpow_one, eNorm_eq_self, hν hM.aemeasurable,
    hν hg.aemeasurable] at key
  refine key.trans_eq ?_
  have hpow : (1 / 2 : ℝ) ^ (-q) * (1 / (1 / 2)) ^ (p - q) = 2 ^ p := calc
    (1 / 2 : ℝ) ^ (-q) * (1 / (1 / 2)) ^ (p - q) = (2 : ℝ) ^ q * (2 : ℝ) ^ (p - q) := by
      simp only [one_div, inv_inv, Real.rpow_neg_eq_inv_rpow]
    _ = (2 : ℝ) ^ (q + (p - q)) := (Real.rpow_add two_pos q (p - q)).symm
    _ = (2 : ℝ) ^ p := by congr 1; ring
  have hc : (2 : ℝ) ^ p * (p / (p - q)) =
      p / (p - q) * (1 / 2) ^ (-q) * (1 / (1 / 2)) ^ (p - q) := by
    rw [mul_assoc, hpow, mul_comm]
  have hpq : 0 ≤ p / (p - q) := (div_pos hp (sub_pos.2 hqp)).le
  rw [hc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hpq]
  ring

/-- **Strong type above the exponent of an `A_q` weight.** Let `μ` be doubling with constant `D`
on a pseudometric space with measurable open sets, let `w ∈ A_q` and let `q < p`. Then for every
`f`, measurable or not,
`∫ (M_u f)^p w dμ ≤ 2^p * p / (p - q) * D^(2q) * [w]_{A_q} * ∫ ‖f‖ₑ^p w dμ`. -/
theorem IsMuckenhouptAp.lintegral_rpow_uncenteredMaximalFunction_le_of_lt [OpensMeasurableSpace X]
    [ENorm F] (hw : μ.IsMuckenhouptAp q w) (hD : IsDoubling μ D) (hqp : q < p) (f : X → F) :
    ∫⁻ x, uncenteredMaximalFunction μ f x ^ p * w x ∂μ ≤
      ENNReal.ofReal (2 ^ p * (p / (p - q))) * ((D : ℝ≥0∞) ^ (2 * q) * μ.muckenhouptApConst q w) *
        ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  have hp : 0 < p := (one_pos.trans hw.one_lt).trans hqp
  have : SigmaFinite μ := by
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · rw [μ.eq_zero_of_isEmpty]
      infer_instance
    · exact hD.sigmaFinite_of_measure_ball_ne_top one_pos (hw.measure_ball_lt_top x₀ 1).ne
  -- A measurable minorant `g` of `‖f‖ₑ` with the same averages has the same maximal function.
  obtain ⟨g, hg, hgf, hint⟩ := exists_measurable_le_forall_setLIntegral_eq μ (‖f ·‖ₑ)
  have hfg : uncenteredMaximalFunction μ f = uncenteredMaximalFunction μ g := by
    funext x
    simp only [uncenteredMaximalFunction_def, setLAverage_eq, eNorm_eq_self, hint]
  rw [hfg]
  refine (hw.lintegral_rpow_uncenteredMaximalFunction_le_of_measurable hD hqp hg).trans ?_
  gcongr with x
  exact hgf x

end MeasureTheory.Measure

namespace TauCeti

/-- **Muckenhoupt's theorem.** For `D`, `p` and `K` there is a finite constant `C` such that for
every doubling measure `μ` with constant `D` on a pseudometric Borel space (in a fixed universe),
every `A_p` weight `w` with `[w]_{A_p} ≤ K` (so `1 < p`) and every `f`, measurable or
not, `∫ (M_u f)^p w dμ ≤ C * ∫ ‖f‖ₑ^p w dμ`. -/
theorem exists_lintegral_rpow_uncenteredMaximalFunction_le (D : ℝ≥0) (p : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {X : Type u} {F : Type v} [PseudoMetricSpace X] [MeasurableSpace X]
      [BorelSpace X] [ENorm F] {μ : Measure X}, IsDoubling μ D → ∀ {w : X → ℝ≥0∞},
        μ.IsMuckenhouptAp p w → μ.muckenhouptApConst p w ≤ K → ∀ f : X → F,
          ∫⁻ x, uncenteredMaximalFunction μ f x ^ p * w x ∂μ ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  by_cases hp : 1 < p
  swap
  · exact ⟨0, fun _ _ hw ↦ absurd hw.one_lt hp⟩
  obtain ⟨δ, hδ, hδp, K', h⟩ := exists_isMuckenhouptAp_sub D hp K
  have hq : 0 ≤ 2 * (p - δ) := by linarith
  refine ⟨(2 ^ p * (p / (p - (p - δ)))).toNNReal * (D ^ (2 * (p - δ)) * K'),
    fun {X F} _ _ _ _ {μ} hD {w} hw hK f ↦ ?_⟩
  obtain ⟨hwq, hK'⟩ := h hD hw hK
  refine (hwq.lintegral_rpow_uncenteredMaximalFunction_le_of_lt hD (sub_lt_self p hδ) f).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal, ENNReal.coe_rpow_of_nonneg _ hq]
  gcongr

end TauCeti

namespace MeasureTheory.Measure

/-- **Muckenhoupt's theorem as an equivalence.** Let `μ` be a doubling measure on a pseudometric
Borel space that is finite on every ball, let `1 < p`, and let `w` be an a.e. measurable weight with
`0 < w < ∞` almost everywhere. Then `w ∈ A_p` if and only if there is a finite constant `C` with
`∫ (M_u f)^p w dμ ≤ C * ∫ ‖f‖^p w dμ` for every a.e. strongly measurable `f : X → ℂ`. For
`w ∈ A_p` the bound holds without the measurability of `f`, by
`TauCeti.exists_lintegral_rpow_uncenteredMaximalFunction_le`. -/
theorem isMuckenhouptAp_iff_exists_lintegral_rpow_uncenteredMaximalFunction_le [BorelSpace X]
    (hD : IsDoubling μ D) (hμ : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞) (hp : 1 < p)
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 < w x) (hwtop : ∀ᵐ x ∂μ, w x < ∞) :
    μ.IsMuckenhouptAp p w ↔ ∃ C : ℝ≥0, ∀ f : X → ℂ, AEStronglyMeasurable f μ →
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p * w x ∂μ ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦ ⟨hp, hw, hw0, hwtop, hμ,
    (muckenhouptApConst_le_of_strongType (C := C) hp fun f ↦ ?_).trans_lt ENNReal.coe_lt_top⟩⟩
  · obtain ⟨C, hC⟩ :=
      exists_lintegral_rpow_uncenteredMaximalFunction_le D p (μ.muckenhouptApConst p w).toNNReal
    exact ⟨C, fun f _ ↦ hC hD h (ENNReal.coe_toNNReal h.const_lt_top.ne).ge f⟩
  · have hf (x : X) : ‖((f x : ℝ) : ℂ)‖ₑ = ‖f x‖ₑ := by simp [eNorm_eq_nnNorm]
    simpa only [uncenteredMaximalFunction_def, hf] using hC (fun x ↦ ((f x : ℝ) : ℂ))
      ((Complex.continuous_ofReal.comp NNReal.continuous_coe).comp_aestronglyMeasurable
        f.aestronglyMeasurable)

end MeasureTheory.Measure
