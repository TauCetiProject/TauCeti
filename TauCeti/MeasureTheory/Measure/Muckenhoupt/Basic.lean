/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Average

/-!
# Muckenhoupt weights `A_p` and `A₁`

Let `μ` be a measure on a pseudometric space `X` and `w : X → ℝ≥0∞` a weight. For `1 < p < ∞`,
the **Muckenhoupt `A_p` constant** of `w` is

`[w]_{A_p} = sup_{B = B(x, r), r > 0} (⨍_B w dμ) (⨍_B w^{-(p - 1)⁻¹} dμ)^{p - 1}`

(`TauCeti.muckenhouptApConst`), and `w` belongs to `A_p` (`TauCeti.IsMuckenhouptAp`) when
`1 < p`, `w` is a.e. measurable, `0 < w < ∞` almost everywhere, and `[w]_{A_p} < ∞`. The
**`A₁` constant** is `[w]_{A₁} = essSup (M_u w / w)` (`TauCeti.muckenhouptA1Const`), and `w`
belongs to `A₁` (`TauCeti.IsMuckenhouptA1`) when `w` is a.e. measurable, `0 < w < ∞` almost
everywhere, and `[w]_{A₁} < ∞`.

## Main results

* `TauCeti.one_le_muckenhouptApConst`, `TauCeti.one_le_muckenhouptA1Const`: `[w]_{A_p} ≥ 1` and
  `[w]_{A₁} ≥ 1` on a nonempty space where balls have positive finite measure.
* `TauCeti.muckenhouptApConst_dual`, `TauCeti.isMuckenhouptAp_dual_iff`: duality
  `w ∈ A_p ↔ w^{-(p - 1)⁻¹} ∈ A_{p'}` with `[w^{-(p - 1)⁻¹}]_{A_{p'}} = [w]_{A_p}^{(p - 1)⁻¹}`.
* `TauCeti.muckenhouptApConst_le_of_exponent_ge`, `TauCeti.IsMuckenhouptAp.mono`,
  `TauCeti.IsMuckenhouptA1.isMuckenhouptAp`: nesting `A₁ ⊆ A_p ⊆ A_q` for `1 < p ≤ q`, with
  `[w]_{A_q} ≤ [w]_{A_p} ≤ [w]_{A₁}`.
* `TauCeti.IsMuckenhouptAp.measure_mul_rpow_setLAverage_le`,
  `TauCeti.IsMuckenhouptAp.measure_div_rpow_le`: the Hölder average bound
  `w(B) (⨍_B f)^p ≤ [w]_{A_p} ∫_B f^p w` and the measure-ratio bound
  `(μ(E) / μ(B))^p ≤ [w]_{A_p} w(E) / w(B)` for `E ⊆ B`.
* `TauCeti.muckenhouptA1Const_le_of_ae_le`, `TauCeti.muckenhouptA1Const_le_iff`: introduction
  lemmas for `[w]_{A₁} ≤ C`.
* `TauCeti.IsMuckenhouptAp.isDoubling`, `TauCeti.IsMuckenhouptA1.isDoubling`: weighted
  doubling `w(2B) ≤ D^p [w]_{A_p} w(B)` and `w(2B) ≤ D [w]_{A₁} w(B)`.
* `TauCeti.IsMuckenhouptAp.withDensity_le_of_measure_le_half`,
  `TauCeti.IsMuckenhouptAp.exists_aInfty_measure_le`: small-measure `A_∞` property of `A_p`.
For the weak-type maximal inequalities and characterization of `A_p`, see
`TauCeti.MeasureTheory.Measure.Muckenhoupt.WeakType`.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
* J. Duoandikoetxea, *Fourier Analysis*, AMS GSM 29, 2001, Chapter 7.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **Muckenhoupt `A_p` constant** of a weight `w : X → ℝ≥0∞` with respect to `μ` for
`1 < p < ∞`: the supremum over all open balls `B(x, r)` (`r > 0`) of
`(⨍_B w dμ) (⨍_B w^{-(p - 1)⁻¹} dμ)^{p - 1}`. -/
noncomputable def muckenhouptApConst (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)

/-- The defining formula of `TauCeti.muckenhouptApConst`. -/
theorem muckenhouptApConst_def (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) :
    muckenhouptApConst μ p w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) :=
  (rfl)

/-- A weight `w : X → ℝ≥0∞` belongs to the **Muckenhoupt class `A_p`** (`1 < p < ∞`) with
respect to `μ` if it is a.e. measurable, satisfies `0 < w < ∞` almost everywhere, and has finite
`A_p` constant. -/
structure IsMuckenhouptAp (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : Prop where
  /-- The exponent `p` satisfies `1 < p`. -/
  one_lt : 1 < p
  /-- The weight `w` is almost everywhere measurable with respect to `μ`. -/
  aemeasurable : AEMeasurable w μ
  /-- The weight `w` is strictly positive almost everywhere with respect to `μ`. -/
  ae_pos : ∀ᵐ x ∂μ, 0 < w x
  /-- The weight `w` is finite almost everywhere with respect to `μ`. -/
  ae_lt_top : ∀ᵐ x ∂μ, w x < ∞
  /-- The Muckenhoupt `A_p` constant `muckenhouptApConst μ p w` is finite. -/
  const_lt_top : muckenhouptApConst μ p w < ∞

/-- The **Muckenhoupt `A₁` constant** of a weight `w : X → ℝ≥0∞` with respect to `μ`: the
essential supremum of `M_u w / w`. -/
noncomputable def muckenhouptA1Const (μ : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  essSup (fun x ↦ uncenteredMaximalFunction μ w x / w x) μ

/-- The defining formula of `TauCeti.muckenhouptA1Const`. -/
theorem muckenhouptA1Const_def (μ : Measure X) (w : X → ℝ≥0∞) :
    muckenhouptA1Const μ w = essSup (fun x ↦ uncenteredMaximalFunction μ w x / w x) μ :=
  (rfl)

/-- A weight `w : X → ℝ≥0∞` belongs to the **Muckenhoupt class `A₁`** with respect to `μ` if
it is a.e. measurable, satisfies `0 < w < ∞` almost everywhere, and has finite `A₁` constant. -/
structure IsMuckenhouptA1 (μ : Measure X) (w : X → ℝ≥0∞) : Prop where
  /-- The weight `w` is almost everywhere measurable with respect to `μ`. -/
  aemeasurable : AEMeasurable w μ
  /-- The weight `w` is strictly positive almost everywhere with respect to `μ`. -/
  ae_pos : ∀ᵐ x ∂μ, 0 < w x
  /-- The weight `w` is finite almost everywhere with respect to `μ`. -/
  ae_lt_top : ∀ᵐ x ∂μ, w x < ∞
  /-- The Muckenhoupt `A₁` constant `muckenhouptA1Const μ w` is finite. -/
  const_lt_top : muckenhouptA1Const μ w < ∞

end Definitions

section BasicAPI

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {p : ℝ}
  {w v : X → ℝ≥0∞}

/-- Each ball's `A_p` product is bounded by `TauCeti.muckenhouptApConst`. -/
theorem setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst (μ : Measure X) (p : ℝ)
    (w : X → ℝ≥0∞) (x : X) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) ≤
      muckenhouptApConst μ p w :=
  le_iSup₂_of_le x r (le_iSup (fun _ : 0 < r ↦
    (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) hr)

/-- To bound `TauCeti.muckenhouptApConst` by `C`, it suffices to bound the `A_p` product on
every open ball of positive radius. -/
theorem muckenhouptApConst_le {C : ℝ≥0∞}
    (h : ∀ (x : X) (r : ℝ), 0 < r →
      (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) ≤ C) :
    muckenhouptApConst μ p w ≤ C :=
  iSup₂_le fun x r ↦ iSup_le fun hr ↦ h x r hr

/-- To bound `TauCeti.muckenhouptA1Const` by `C`, it suffices that `M_u w ≤ C * w` almost
everywhere. -/
theorem muckenhouptA1Const_le_of_ae_le {C : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ C * w x) :
    muckenhouptA1Const μ w ≤ C := by
  rw [muckenhouptA1Const_def]
  exact essSup_le_of_ae_le C (h.mono fun _ hx ↦ ENNReal.div_le_of_le_mul hx)

/-- Characterization of `[w]_{A₁} ≤ C` for a weight satisfying `0 < w < ∞` almost everywhere. -/
theorem muckenhouptA1Const_le_iff (hw0 : ∀ᵐ x ∂μ, 0 < w x) (hwtop : ∀ᵐ x ∂μ, w x < ∞)
    {C : ℝ≥0∞} :
    muckenhouptA1Const μ w ≤ C ↔ ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ C * w x := by
  constructor
  · intro hC
    filter_upwards [ae_le_essSup (μ := μ) (f := fun x ↦ uncenteredMaximalFunction μ w x / w x),
      hw0, hwtop] with x hx hx0 hxtop
    exact (ENNReal.div_le_iff_le_mul (.inl hx0.ne') (.inl hxtop.ne)).1 (hx.trans hC)
  · exact muckenhouptA1Const_le_of_ae_le

/-- `TauCeti.muckenhouptApConst` is invariant under a.e. equality of weights. -/
theorem muckenhouptApConst_congr_ae (h : w =ᵐ[μ] v) :
    muckenhouptApConst μ p w = muckenhouptApConst μ p v := by
  simp only [muckenhouptApConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have h1 : w =ᵐ[μ.restrict (ball x r)] v := ae_restrict_of_ae h
  have h2 : (fun z ↦ w z ^ (-(p - 1)⁻¹)) =ᵐ[μ.restrict (ball x r)] fun z ↦ v z ^ (-(p - 1)⁻¹) :=
    h1.mono fun z hz ↦ congrArg (· ^ (-(p - 1)⁻¹)) hz
  rw [laverage_congr h1, laverage_congr h2]

/-- `TauCeti.IsMuckenhouptAp` is invariant under a.e. equality of weights. -/
theorem IsMuckenhouptAp.congr_ae (hw : IsMuckenhouptAp μ p w) (h : w =ᵐ[μ] v) :
    IsMuckenhouptAp μ p v where
  one_lt := hw.one_lt
  aemeasurable := hw.aemeasurable.congr h
  ae_pos := hw.ae_pos.congr (h.mono fun _ hx ↦ by rw [hx])
  ae_lt_top := hw.ae_lt_top.congr (h.mono fun _ hx ↦ by rw [hx])
  const_lt_top := by rw [← muckenhouptApConst_congr_ae h]; exact hw.const_lt_top

/-- Scaling invariance of `TauCeti.muckenhouptApConst`: multiplying a weight by a positive finite
constant leaves its `A_p` constant unchanged. -/
theorem muckenhouptApConst_const_mul (hp : 1 < p) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    muckenhouptApConst μ p (fun x ↦ c * w x) = muckenhouptApConst μ p w := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  simp only [muckenhouptApConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hpow : (fun z ↦ (c * w z) ^ (-(p - 1)⁻¹)) =
      fun z ↦ c ^ (-(p - 1)⁻¹) * w z ^ (-(p - 1)⁻¹) := by
    ext z
    rw [ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ hinv.le,
      ENNReal.mul_inv (.inl (ENNReal.rpow_pos_of_nonneg hc0.bot_lt hinv.le).ne')
        (.inl (ENNReal.rpow_ne_top_of_nonneg hinv.le hc)),
      ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
  have hc_pow : c ^ (-(p - 1)⁻¹) ≠ ∞ := by
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos_of_nonneg hc0.bot_lt hinv.le).ne'
  rw [hpow, laverage_const_mul hc, laverage_const_mul hc_pow,
    ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul, neg_mul,
    inv_mul_cancel₀ hp1.ne', ENNReal.rpow_neg_one]
  calc c * (⨍⁻ z in ball x r, w z ∂μ) *
        (c⁻¹ * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1))
      = (c * c⁻¹) * ((⨍⁻ z in ball x r, w z ∂μ) *
          (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by ring
    _ = (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
        rw [ENNReal.mul_inv_cancel hc0 hc, one_mul]

/-- `TauCeti.muckenhouptA1Const` is invariant under a.e. equality of weights. -/
theorem muckenhouptA1Const_congr_ae (h : w =ᵐ[μ] v) :
    muckenhouptA1Const μ w = muckenhouptA1Const μ v := by
  simp only [muckenhouptA1Const_def]
  have hM : uncenteredMaximalFunction μ w = uncenteredMaximalFunction μ v :=
    funext fun _ ↦ uncenteredMaximalFunction_congr_ae (h.mono fun _ hy ↦ by simp [hy])
  refine essSup_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hM, hx]

/-- `TauCeti.IsMuckenhouptA1` is invariant under a.e. equality of weights. -/
theorem IsMuckenhouptA1.congr_ae (hw : IsMuckenhouptA1 μ w) (h : w =ᵐ[μ] v) :
    IsMuckenhouptA1 μ v where
  aemeasurable := hw.aemeasurable.congr h
  ae_pos := hw.ae_pos.congr (h.mono fun _ hx ↦ by rw [hx])
  ae_lt_top := hw.ae_lt_top.congr (h.mono fun _ hx ↦ by rw [hx])
  const_lt_top := by rw [← muckenhouptA1Const_congr_ae h]; exact hw.const_lt_top

/-- The defining pointwise a.e. inequality of an `A₁` weight:
`M_u w x ≤ [w]_{A₁} * w x` almost everywhere. -/
theorem IsMuckenhouptA1.ae_uncenteredMaximalFunction_le (hw : IsMuckenhouptA1 μ w) :
    ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ muckenhouptA1Const μ w * w x := by
  filter_upwards [ae_le_essSup (μ := μ) (f := fun x ↦ uncenteredMaximalFunction μ w x / w x),
    hw.ae_pos, hw.ae_lt_top] with x hx hpos htop
  exact (ENNReal.div_le_iff_le_mul (.inl hpos.ne') (.inl htop.ne)).1 hx

/-- A constant positive finite weight has `A_p` constant `1` on a nonempty space where every
open ball of positive radius has positive finite measure. -/
theorem muckenhouptApConst_const [Nonempty X] (hp : 1 < p)
    (hpos : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ ∞)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    muckenhouptApConst μ p (fun _ ↦ c) = 1 := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  simp only [muckenhouptApConst_def]
  have hball (x : X) (r : ℝ) (hr : 0 < r) :
      (⨍⁻ _ in ball x r, c ∂μ) * (⨍⁻ _ in ball x r, c ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) = 1 := by
    have : NeZero (μ.restrict (ball x r)) := ⟨by simp [hpos x r hr]⟩
    have : IsFiniteMeasure (μ.restrict (ball x r)) := ⟨by simp [(hfin x r hr).lt_top]⟩
    rw [laverage_const, laverage_const, ← ENNReal.rpow_mul, neg_mul,
      inv_mul_cancel₀ hp1.ne', ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hc0 hc]
  refine le_antisymm (iSup₂_le fun x r ↦ iSup_le fun hr ↦ (hball x r hr).le) ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (hball x 1 one_pos).ge.trans
    (setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p (fun _ ↦ c) x one_pos)

/-- Every positive finite constant weight is in `A_p` on a space where balls have positive finite
measure. -/
theorem isMuckenhouptAp_const (hp : 1 < p)
    (hpos : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ ∞)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    IsMuckenhouptAp μ p (fun _ ↦ c) := by
  refine ⟨hp, aemeasurable_const, .of_forall fun _ ↦ hc0.bot_lt, .of_forall fun _ ↦ hc.lt_top, ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [muckenhouptApConst_def]
  · rw [muckenhouptApConst_const hp hpos hfin hc0 hc]
    exact ENNReal.one_lt_top

/-- A constant positive finite weight has `A₁` constant at most `1`. -/
theorem muckenhouptA1Const_const_le {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    muckenhouptA1Const μ (fun _ ↦ c) ≤ 1 := by
  rw [muckenhouptA1Const_def]
  refine essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)
  rw [ENNReal.div_le_iff_le_mul (.inl hc0) (.inl hc), one_mul]
  simpa only [eNorm_eq_self] using uncenteredMaximalFunction_const_le μ c x

/-- Every positive finite constant weight belongs to `A₁`. -/
theorem isMuckenhouptA1_const {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    IsMuckenhouptA1 μ (fun _ ↦ c) :=
  ⟨aemeasurable_const, .of_forall fun _ ↦ hc0.bot_lt, .of_forall fun _ ↦ hc.lt_top,
    (muckenhouptA1Const_const_le hc0 hc).trans_lt ENNReal.one_lt_top⟩

end BasicAPI

section LowerBoundAndDuality

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {p q : ℝ}
  {w : X → ℝ≥0∞}

omit [PseudoMetricSpace X] in
/-- Shared Hölder split: for `1 < p`, a.e. `0 < w < ∞`, and a.e. measurable `f, w`,
`(∫⁻_s f)^p ≤ (∫⁻_s f^p w) * (∫⁻_s w^{-(p - 1)⁻¹})^{p - 1}`. -/
private lemma rpow_setLIntegral_le_mul_rpow {s : Set X} {f : X → ℝ≥0∞} (hp : 1 < p)
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 < w x) (hwtop : ∀ᵐ x ∂μ, w x < ∞)
    (hf : AEMeasurable f μ) :
    (∫⁻ z in s, f z ∂μ) ^ p ≤
      (∫⁻ z in s, f z ^ p * w z ∂μ) * (∫⁻ z in s, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hconj : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.2 ⟨hp, by
    field_simp [hp1.ne']; ring⟩
  set ν := μ.restrict s
  have hae : ∀ᵐ z ∂ν, f z = ((f * fun z ↦ w z ^ p⁻¹) * (fun z ↦ w z ^ (-p⁻¹))) z := by
    filter_upwards [ae_restrict_of_ae hw0, ae_restrict_of_ae hwtop] with z hz0 hztop
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ hz0.ne' hztop.ne, add_neg_cancel, ENNReal.rpow_zero,
      mul_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (hf.restrict.mul (hw.restrict.pow_const p⁻¹)) (hw.restrict.pow_const (-p⁻¹))
  rw [← lintegral_congr_ae hae, one_div, one_div] at hH
  have hfac1 : ∫⁻ z, (f * fun z ↦ w z ^ p⁻¹) z ^ p ∂ν = ∫⁻ z in s, f z ^ p * w z ∂μ :=
    lintegral_congr fun z ↦ by
      simp only [Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
        ENNReal.rpow_one]
  have hfac2 : ∫⁻ z, (w z ^ (-p⁻¹)) ^ (p / (p - 1)) ∂ν = ∫⁻ z in s, w z ^ (-(p - 1)⁻¹) ∂μ :=
    lintegral_congr fun z ↦ by rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp0.ne', hp1.ne']
  rw [hfac1, hfac2] at hH
  have hrpow := ENNReal.rpow_le_rpow hH hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul,
    show (p / (p - 1))⁻¹ * p = p - 1 by field_simp [hp0.ne', hp1.ne']] at hrpow

/-- **Lower bound `[w]_{A_p} ≥ 1`.** On a nonempty space where every ball of positive radius has
positive finite measure, any a.e. measurable weight with `0 < w < ∞` a.e. has `A_p` constant at
least `1`. -/
theorem one_le_muckenhouptApConst [Nonempty X] (hp : 1 < p)
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 < w x) (hwtop : ∀ᵐ x ∂μ, w x < ∞)
    (hpos : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ ∞) :
    1 ≤ muckenhouptApConst μ p w := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hp0 : 0 < p := one_pos.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hrpow := rpow_setLIntegral_le_mul_rpow (s := ball x 1) (f := fun _ ↦ 1) hp hw hw0 hwtop
    aemeasurable_const
  simp only [setLIntegral_const, one_mul, ENNReal.one_rpow] at hrpow
  have hdiv : 1 ≤ (⨍⁻ z in ball x 1, w z ∂μ) *
      (⨍⁻ z in ball x 1, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
    rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hp1.le,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      show (μ (ball x 1))⁻¹ * (∫⁻ z in ball x 1, w z ∂μ) *
          ((μ (ball x 1) ^ (p - 1))⁻¹ * (∫⁻ z in ball x 1, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) =
        ((∫⁻ z in ball x 1, w z ∂μ) * (∫⁻ z in ball x 1, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) /
          (μ (ball x 1) ^ p) by
        rw [ENNReal.rpow_eq_mul_rpow_sub_one _ hp, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (.inl (hpos x 1 one_pos)) (.inl (hfin x 1 one_pos))]
        ring,
      ENNReal.le_div_iff_mul_le
        (.inl (ENNReal.rpow_pos_of_nonneg (hpos x 1 one_pos).bot_lt hp0.le).ne')
        (.inl (ENNReal.rpow_ne_top_of_nonneg hp0.le (hfin x 1 one_pos))),
      one_mul]
    exact hrpow
  exact hdiv.trans (setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x one_pos)

/-- **Duality for the `A_p` constant:** for `1 < p` and `p' = p / (p - 1)`,
`[w^{-(p - 1)⁻¹}]_{A_{p'}} = [w]_{A_p}^{(p - 1)⁻¹}`. -/
theorem muckenhouptApConst_dual (hp : 1 < p) (w : X → ℝ≥0∞) :
    muckenhouptApConst μ (p / (p - 1)) (fun x ↦ w x ^ (-(p - 1)⁻¹)) =
      muckenhouptApConst μ p w ^ (p - 1)⁻¹ := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hp'1 : p / (p - 1) - 1 = (p - 1)⁻¹ := by field_simp [hp1.ne']; ring
  simp only [muckenhouptApConst_def, hp'1, inv_inv]
  rw [ENNReal.iSup_rpow_of_pos (inv_pos.2 hp1)]
  refine iSup_congr fun x ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos (inv_pos.2 hp1)]
  refine iSup_congr fun r ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos (inv_pos.2 hp1)]
  refine iSup_congr fun _ ↦ ?_
  have hdual_exp : (fun z ↦ (w z ^ (-(p - 1)⁻¹)) ^ (-(p - 1))) = w := by
    ext z
    rw [← ENNReal.rpow_mul, neg_mul_neg, inv_mul_cancel₀ hp1.ne', ENNReal.rpow_one]
  rw [hdual_exp, ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.2 hp1).le, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp1.ne', ENNReal.rpow_one, mul_comm]

/-- **Duality for `A_p`:** if `w ∈ A_p`, then `σ = w^{-(p - 1)⁻¹} ∈ A_{p'}`. -/
theorem IsMuckenhouptAp.dual (hw : IsMuckenhouptAp μ p w) :
    IsMuckenhouptAp μ (p / (p - 1)) (fun x ↦ w x ^ (-(p - 1)⁻¹)) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hw.one_lt
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  refine ⟨by rw [one_lt_div hp1]; linarith, hw.aemeasurable.pow_const _, ?_, ?_, ?_⟩
  · filter_upwards [hw.ae_lt_top] with x hx
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_pos.2 (ENNReal.rpow_ne_top_of_nonneg hinv.le hx.ne)
  · filter_upwards [hw.ae_pos] with x hx
    rw [ENNReal.rpow_neg]
    exact (ENNReal.inv_ne_top.2 (ENNReal.rpow_pos_of_nonneg hx hinv.le).ne').lt_top
  · rw [muckenhouptApConst_dual hw.one_lt]
    exact ENNReal.rpow_lt_top_of_nonneg hinv.le hw.const_lt_top.ne

/-- **Duality equivalence:** `w^{-(p - 1)⁻¹} ∈ A_{p'} ↔ w ∈ A_p` for `1 < p`. -/
theorem isMuckenhouptAp_dual_iff (hp : 1 < p) :
    IsMuckenhouptAp μ (p / (p - 1)) (fun x ↦ w x ^ (-(p - 1)⁻¹)) ↔ IsMuckenhouptAp μ p w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.dual⟩
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hp'' : p / (p - 1) / (p / (p - 1) - 1) = p := by field_simp [hp1.ne']; ring
  have hw'' : (fun x ↦ (w x ^ (-(p - 1)⁻¹)) ^ (-(p / (p - 1) - 1)⁻¹)) = w := by
    ext x
    have hp'1 : p / (p - 1) - 1 = (p - 1)⁻¹ := by field_simp [hp1.ne']; ring
    rw [hp'1, inv_inv, ← ENNReal.rpow_mul, neg_mul_neg, inv_mul_cancel₀ hp1.ne', ENNReal.rpow_one]
  simpa only [hp'', hw''] using h.dual

/-- **Monotonicity of `A_p` constants:** for `1 < p ≤ q`, `[w]_{A_q} ≤ [w]_{A_p}`. -/
theorem muckenhouptApConst_le_of_exponent_ge (hp : 1 < p) (hpq : p ≤ q) (w : X → ℝ≥0∞) :
    muckenhouptApConst μ q w ≤ muckenhouptApConst μ p w := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq1 : 0 < q - 1 := by linarith
  have hrat : 1 ≤ (q - 1) / (p - 1) := (one_le_div hp1).2 (by linarith)
  refine muckenhouptApConst_le fun x r hr ↦ ?_
  refine le_trans ?_ (setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x hr)
  gcongr
  have hj := rpow_laverage_le_laverage_rpow (μ := μ.restrict (ball x r))
    (u := fun z ↦ w z ^ (-(q - 1)⁻¹)) hrat
  have hj' := ENNReal.rpow_le_rpow hj hp1.le
  rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp1.ne'] at hj'
  refine hj'.trans_eq ?_
  congr 1
  refine laverage_congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← ENNReal.rpow_mul]
  congr 1
  field_simp [hp1.ne', hq1.ne']

/-- **Nesting of `A_p` classes:** if `1 < p ≤ q` and `w ∈ A_p`, then `w ∈ A_q`. -/
theorem IsMuckenhouptAp.mono (hw : IsMuckenhouptAp μ p w) (hpq : p ≤ q) :
    IsMuckenhouptAp μ q w where
  one_lt := hw.one_lt.trans_le hpq
  aemeasurable := hw.aemeasurable
  ae_pos := hw.ae_pos
  ae_lt_top := hw.ae_lt_top
  const_lt_top := (muckenhouptApConst_le_of_exponent_ge hw.one_lt hpq w).trans_lt hw.const_lt_top

/-- **`A₁ ⊆ A_p` constant bound:** for `1 < p` and `w ∈ A₁`, `[w]_{A_p} ≤ [w]_{A₁}`. -/
theorem IsMuckenhouptA1.muckenhouptApConst_le [OpensMeasurableSpace X]
    (hw : IsMuckenhouptA1 μ w) (hp : 1 < p) :
    muckenhouptApConst μ p w ≤ muckenhouptA1Const μ w := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  refine TauCeti.muckenhouptApConst_le fun x r _ ↦ ?_
  set a := ⨍⁻ z in ball x r, w z ∂μ
  set C := muckenhouptA1Const μ w
  have hae : ∀ᵐ z ∂μ.restrict (ball x r), a ≤ C * w z := by
    filter_upwards [ae_restrict_of_ae hw.ae_uncenteredMaximalFunction_le,
      ae_restrict_mem measurableSet_ball] with z hz hzb
    exact (setLAverage_le_uncenteredMaximalFunction μ w hzb).trans hz
  rcases eq_or_ne a 0 with ha0 | ha0
  · simp [ha0]
  have hle : ∀ᵐ z ∂μ.restrict (ball x r), w z ^ (-(p - 1)⁻¹) ≤ (C / a) ^ (p - 1)⁻¹ := by
    filter_upwards [hae] with z hz
    have h1 : a / C ≤ w z := by
      rcases eq_or_ne C 0 with hC0 | hC0
      · rw [hC0, zero_mul, nonpos_iff_eq_zero] at hz
        exact (ha0 hz).elim
      exact (ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hw.const_lt_top.ne)).2 (by rwa [mul_comm])
    refine (ENNReal.rpow_le_rpow_of_nonpos h1 (neg_nonpos.2 hinv.le)).trans_eq ?_
    rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow, ENNReal.inv_div (.inl hw.const_lt_top.ne) (.inr ha0)]
  have havg : (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ≤ (C / a) ^ (p - 1)⁻¹ :=
    (laverage_mono_ae hle).trans (laverage_const_le _)
  have hpow := ENNReal.rpow_le_rpow havg hp1.le
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp1.ne', ENNReal.rpow_one] at hpow
  calc a * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)
      ≤ a * (C / a) := by gcongr
    _ ≤ C := ENNReal.mul_div_le

/-- **Nesting `A₁ ⊆ A_p`:** every `A₁` weight belongs to `A_p` for every `1 < p < ∞`. -/
theorem IsMuckenhouptA1.isMuckenhouptAp [OpensMeasurableSpace X]
    (hw : IsMuckenhouptA1 μ w) (hp : 1 < p) :
    IsMuckenhouptAp μ p w where
  one_lt := hp
  aemeasurable := hw.aemeasurable
  ae_pos := hw.ae_pos
  ae_lt_top := hw.ae_lt_top
  const_lt_top := (hw.muckenhouptApConst_le hp).trans_lt hw.const_lt_top

/-- **Lower bound `[w]_{A₁} ≥ 1`:** on a nonempty space where every ball of positive radius has
positive finite measure, any `A₁` weight has `[w]_{A₁} ≥ 1`. -/
theorem one_le_muckenhouptA1Const [OpensMeasurableSpace X] [Nonempty X]
    (hw : IsMuckenhouptA1 μ w)
    (hpos : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ ∞) :
    1 ≤ muckenhouptA1Const μ w :=
  (one_le_muckenhouptApConst one_lt_two hw.aemeasurable hw.ae_pos hw.ae_lt_top hpos hfin).trans
    (hw.muckenhouptApConst_le one_lt_two)

end LowerBoundAndDuality

section HolderAndDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0} {p : ℝ} {w : X → ℝ≥0∞}

/-- **Weighted Hölder average bound for `A_p`:** for every `w ∈ A_p`, every a.e. measurable
`f : X → ℝ≥0∞`, and every ball `B = B(x, r)` (`r > 0`) with `μ(B) ≠ ∞`,
`w(B) * (⨍_B f dμ)^p ≤ [w]_{A_p} * ∫_B f^p w dμ`. -/
theorem IsMuckenhouptAp.measure_mul_rpow_setLAverage_le (hw : IsMuckenhouptAp μ p w)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (x : X) {r : ℝ} (hr : 0 < r)
    (hfin : μ (ball x r) ≠ ∞) :
    (μ.withDensity w) (ball x r) * (⨍⁻ z in ball x r, f z ∂μ) ^ p ≤
      muckenhouptApConst μ p w * ∫⁻ z in ball x r, f z ^ p * w z ∂μ := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  have hp1 : 0 < p - 1 := sub_pos.2 hw.one_lt
  rcases eq_or_ne (μ (ball x r)) 0 with hμ0 | hμ0
  · rw [withDensity_apply w measurableSet_ball, Measure.restrict_eq_zero.2 hμ0]
    simp
  have hrpow := rpow_setLIntegral_le_mul_rpow (s := ball x r) hw.one_lt hw.aemeasurable hw.ae_pos
    hw.ae_lt_top hf
  have hAp := setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x hr
  rw [withDensity_apply w measurableSet_ball, setLAverage_eq,
    ENNReal.div_rpow_of_nonneg _ _ hp0.le]
  calc (∫⁻ z in ball x r, w z ∂μ) * ((∫⁻ z in ball x r, f z ∂μ) ^ p / μ (ball x r) ^ p)
      ≤ (∫⁻ z in ball x r, w z ∂μ) *
          (((∫⁻ z in ball x r, f z ^ p * w z ∂μ) *
            (∫⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) / μ (ball x r) ^ p) := by
        gcongr
    _ = ((⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) *
          ∫⁻ z in ball x r, f z ^ p * w z ∂μ := by
        rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hp1.le,
          ENNReal.rpow_eq_mul_rpow_sub_one _ hw.one_lt, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (.inl hμ0) (.inl hfin)]
        ring
    _ ≤ muckenhouptApConst μ p w * ∫⁻ z in ball x r, f z ^ p * w z ∂μ := by gcongr

/-- **Weighted average bound for `A₁`:** for every `w ∈ A₁`, every nonnegative function
`f : X → ℝ≥0∞`, and every ball `B = B(x, r)` with `μ(B) ≠ ∞`,
`w(B) * (⨍_B f dμ) ≤ [w]_{A₁} * ∫_B f w dμ`. -/
theorem IsMuckenhouptA1.measure_mul_setLAverage_le (hw : IsMuckenhouptA1 μ w)
    (f : X → ℝ≥0∞) (x : X) {r : ℝ} (hfin : μ (ball x r) ≠ ∞) :
    (μ.withDensity w) (ball x r) * (⨍⁻ z in ball x r, f z ∂μ) ≤
      muckenhouptA1Const μ w * ∫⁻ z in ball x r, f z * w z ∂μ := by
  rw [withDensity_apply w measurableSet_ball, ← measure_mul_setLAverage _ hfin,
    setLAverage_eq (f := f)]
  have hcancel : μ (ball x r) * ((∫⁻ z in ball x r, f z ∂μ) / μ (ball x r)) ≤
      ∫⁻ z in ball x r, f z ∂μ := ENNReal.mul_div_le
  calc (μ (ball x r) * ⨍⁻ z in ball x r, w z ∂μ) * ((∫⁻ z in ball x r, f z ∂μ) / μ (ball x r))
      = (⨍⁻ z in ball x r, w z ∂μ) *
          (μ (ball x r) * ((∫⁻ z in ball x r, f z ∂μ) / μ (ball x r))) := by ring
    _ ≤ (⨍⁻ z in ball x r, w z ∂μ) * ∫⁻ z in ball x r, f z ∂μ := by gcongr
    _ ≤ ∫⁻ z in ball x r, (⨍⁻ y in ball x r, w y ∂μ) * f z ∂μ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ z in ball x r, muckenhouptA1Const μ w * (f z * w z) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hw.ae_uncenteredMaximalFunction_le,
          ae_restrict_mem measurableSet_ball] with z hz hzb
        calc (⨍⁻ y in ball x r, w y ∂μ) * f z
            ≤ uncenteredMaximalFunction μ w z * f z := by
              gcongr
              exact setLAverage_le_uncenteredMaximalFunction μ w hzb
          _ ≤ (muckenhouptA1Const μ w * w z) * f z := by gcongr
          _ = muckenhouptA1Const μ w * (f z * w z) := by ring
    _ = muckenhouptA1Const μ w * ∫⁻ z in ball x r, f z * w z ∂μ :=
        lintegral_const_mul' _ _ hw.const_lt_top.ne

/-- **Measure-ratio bound for `A_p`:** for `w ∈ A_p`, a ball `B = B(x, r)` (`r > 0`) with
`μ(B) ≠ ∞`, and a measurable subset `E ⊆ B`,
`w(B) * (μ(E) / μ(B))^p ≤ [w]_{A_p} * w(E)`. -/
theorem IsMuckenhouptAp.measure_mul_div_rpow_le (hw : IsMuckenhouptAp μ p w)
    (x : X) {r : ℝ} (hr : 0 < r) (hfin : μ (ball x r) ≠ ∞)
    {E : Set X} (hEm : MeasurableSet E) (hEB : E ⊆ ball x r) :
    (μ.withDensity w) (ball x r) * (μ E / μ (ball x r)) ^ p ≤
      muckenhouptApConst μ p w * (μ.withDensity w) E := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  have h := hw.measure_mul_rpow_setLAverage_le
    (f := E.indicator (1 : X → ℝ≥0∞)) (aemeasurable_const.indicator hEm) x hr hfin
  have havg : ⨍⁻ z in ball x r, E.indicator (1 : X → ℝ≥0∞) z ∂μ = μ E / μ (ball x r) := by
    rw [setLAverage_eq, lintegral_indicator hEm, Measure.restrict_restrict hEm,
      inter_eq_left.2 hEB]
    simp
  have hrhs : ∫⁻ z in ball x r, (E.indicator (1 : X → ℝ≥0∞) z) ^ p * w z ∂μ =
      (μ.withDensity w) E := by
    have hfun : (fun z ↦ (E.indicator (1 : X → ℝ≥0∞) z) ^ p * w z) = E.indicator w := by
      ext z
      by_cases hz : z ∈ E <;> simp [hz, ENNReal.zero_rpow_of_pos hp0]
    rw [hfun, lintegral_indicator hEm, Measure.restrict_restrict hEm, inter_eq_left.2 hEB,
      withDensity_apply w hEm]
  rwa [havg, hrhs] at h

/-- **Quotient form of the measure-ratio bound for `A_p`:** for `w ∈ A_p`, a ball
`B = B(x, r)` (`r > 0`) with `μ(B) ≠ ∞`, and a measurable subset `E ⊆ B`,
`(μ(E) / μ(B))^p ≤ [w]_{A_p} * (w(E) / w(B))`. -/
theorem IsMuckenhouptAp.measure_div_rpow_le (hw : IsMuckenhouptAp μ p w)
    (x : X) {r : ℝ} (hr : 0 < r) (hfin : μ (ball x r) ≠ ∞)
    (hwB0 : (μ.withDensity w) (ball x r) ≠ 0) (hwBtop : (μ.withDensity w) (ball x r) ≠ ∞)
    {E : Set X} (hEm : MeasurableSet E) (hEB : E ⊆ ball x r) :
    (μ E / μ (ball x r)) ^ p ≤
      muckenhouptApConst μ p w * ((μ.withDensity w) E / (μ.withDensity w) (ball x r)) := by
  rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl hwB0) (.inl hwBtop), mul_comm]
  exact hw.measure_mul_div_rpow_le x hr hfin hEm hEB

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
/-- Shared positivity helper: an a.e.-positive a.e.-measurable function has positive set integral
over any set of positive measure. -/
private lemma setLIntegral_pos_of_ae_pos {s : Set X} {g : X → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict s))
    (hg0 : ∀ᵐ z ∂μ.restrict s, 0 < g z) (hpos : μ s ≠ 0) :
    0 < ∫⁻ z in s, g z ∂μ := by
  refine pos_iff_ne_zero.2 fun h0 ↦ hpos ?_
  have hzero : g =ᵐ[μ.restrict s] 0 := (lintegral_eq_zero_iff' hg).1 h0
  have hbot : ∀ᵐ z ∂μ.restrict s, False := by
    filter_upwards [hg0, hzero] with z hz0 hz
    exact hz0.ne' hz
  simpa [Measure.restrict_apply_univ] using ae_iff.1 hbot

/-- **Weighted balls have finite measure:** for `w ∈ A_p` and a ball `B = B(x, r)` (`r > 0`) with
`0 < μ(B) < ∞`, the weighted measure `w(B)` is finite. -/
theorem IsMuckenhouptAp.withDensity_ball_ne_top (hw : IsMuckenhouptAp μ p w)
    (x : X) {r : ℝ} (hr : 0 < r) (hpos : μ (ball x r) ≠ 0) (hfin : μ (ball x r) ≠ ∞) :
    (μ.withDensity w) (ball x r) ≠ ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.2 hw.one_lt
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  have hAp := (setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x hr).trans_lt
    hw.const_lt_top
  have hdual_pos : 0 < ⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ := by
    rw [setLAverage_eq]
    refine ENNReal.div_pos (setLIntegral_pos_of_ae_pos
      (hw.aemeasurable.restrict.pow_const _) ?_ hpos).ne' hfin
    filter_upwards [ae_restrict_of_ae hw.ae_lt_top] with z hz
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_pos.2 (ENNReal.rpow_ne_top_of_nonneg hinv.le hz.ne)
  have hpow_pos : (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg hdual_pos hp1.le).ne'
  have havg_ne_top : ⨍⁻ z in ball x r, w z ∂μ ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_mul hpow_pos] at hAp
    exact hAp.false
  rw [withDensity_apply w measurableSet_ball, ← measure_mul_setLAverage _ hfin]
  exact ENNReal.mul_ne_top hfin havg_ne_top

/-- **Weighted balls have positive measure:** for `w ∈ A_p` and a ball `B = B(x, r)` with
`μ(B) ≠ 0`, the weighted measure `w(B)` is positive. -/
theorem IsMuckenhouptAp.withDensity_ball_pos (hw : IsMuckenhouptAp μ p w)
    (x : X) {r : ℝ} (hpos : μ (ball x r) ≠ 0) :
    0 < (μ.withDensity w) (ball x r) := by
  rw [withDensity_apply w measurableSet_ball]
  exact setLIntegral_pos_of_ae_pos hw.aemeasurable.restrict
    (ae_restrict_of_ae hw.ae_pos) hpos

/-- **Weighted doubling for `A_p`:** if `μ` is locally finite, open-positive and doubling with
constant `D`, and `w ∈ A_p`, then `μ.withDensity w` is doubling with constant
`D ^ p * [w]_{A_p}`. -/
theorem IsMuckenhouptAp.isDoubling [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w) :
    IsDoubling (μ.withDensity w) (D ^ p * (muckenhouptApConst μ p w).toNNReal) := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  rw [isDoubling_iff]
  intro x r
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
  obtain ⟨hD_pos, hD_le⟩ := hD.inv_le_measure_ball_div_two_mul x hr
  have hmr := hw.measure_mul_div_rpow_le x (mul_pos two_pos hr)
    (hD.measure_ball_ne_top x (2 * r)) measurableSet_ball (ball_subset_ball (by linarith))
  have hD_rpow : ((D : ℝ≥0∞) ^ p)⁻¹ ≤ (μ (ball x r) / μ (ball x (2 * r))) ^ p := by
    rw [← ENNReal.inv_rpow]
    exact ENNReal.rpow_le_rpow hD_le hp0.le
  have h1 : (μ.withDensity w) (ball x (2 * r)) * ((D : ℝ≥0∞) ^ p)⁻¹ ≤
      muckenhouptApConst μ p w * (μ.withDensity w) (ball x r) :=
    (mul_le_mul_right hD_rpow _).trans hmr
  rw [ENNReal.mul_inv_le_iff (ENNReal.rpow_pos_of_nonneg hD_pos hp0.le).ne'
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top)] at h1
  refine h1.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg D hp0.le,
    ENNReal.coe_toNNReal hw.const_lt_top.ne]
  ring

/-- **Weighted doubling for `A₁`:** if `μ` is locally finite, open-positive and doubling with
constant `D`, and `w ∈ A₁`, then `μ.withDensity w` is doubling with constant
`D * [w]_{A₁}`. -/
theorem IsMuckenhouptA1.isDoubling [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptA1 μ w) :
    IsDoubling (μ.withDensity w) (D * (muckenhouptA1Const μ w).toNNReal) := by
  rw [isDoubling_iff]
  intro x r
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
  obtain ⟨hD_pos, hD_le⟩ := hD.inv_le_measure_ball_div_two_mul x hr
  -- Apply the `A₁` average bound to `1_{B(x, r)}` on `B(x, 2r)`.
  have h := hw.measure_mul_setLAverage_le ((ball x r).indicator (1 : X → ℝ≥0∞)) x
    (hD.measure_ball_ne_top x (2 * r))
  have havg : ⨍⁻ z in ball x (2 * r), (ball x r).indicator (1 : X → ℝ≥0∞) z ∂μ =
      μ (ball x r) / μ (ball x (2 * r)) := by
    rw [setLAverage_eq, lintegral_indicator measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 (ball_subset_ball (by linarith))]
    simp
  have hrhs : ∫⁻ z in ball x (2 * r), (ball x r).indicator (1 : X → ℝ≥0∞) z * w z ∂μ =
      (μ.withDensity w) (ball x r) := by
    have hfun : (fun z ↦ (ball x r).indicator (1 : X → ℝ≥0∞) z * w z) = (ball x r).indicator w := by
      ext z; by_cases hz : z ∈ ball x r <;> simp [hz]
    rw [hfun, lintegral_indicator measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 (ball_subset_ball (by linarith)), withDensity_apply w measurableSet_ball]
  rw [havg, hrhs] at h
  have h1 : (μ.withDensity w) (ball x (2 * r)) * (D : ℝ≥0∞)⁻¹ ≤
      muckenhouptA1Const μ w * (μ.withDensity w) (ball x r) :=
    (mul_le_mul_right hD_le _).trans h
  rw [ENNReal.mul_inv_le_iff hD_pos.ne' ENNReal.coe_ne_top] at h1
  refine h1.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hw.const_lt_top.ne]
  ring


/-- **Explicit small-measure `A_∞` estimate for `A_p` weights:** if `w ∈ A_p` (`1 < p`), `μ` is
locally finite, open-positive and `D`-doubling, and `E ⊆ B(y, r)` is measurable with
`μ(E) ≤ 2⁻¹ * μ(B(y, r))`, then
`(μ.withDensity w)(E) ≤ (1 - (2 ^ p * max [w]_{A_p} 1)⁻¹) * (μ.withDensity w)(B(y, r))`. -/
theorem IsMuckenhouptAp.withDensity_le_of_measure_le_half [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w)
    {y : X} {r : ℝ} {E : Set X} (hEm : MeasurableSet E) (hEB : E ⊆ ball y r)
    (hμE : μ E ≤ (2 : ℝ≥0∞)⁻¹ * μ (ball y r)) :
    (μ.withDensity w) E ≤
      (1 - ((2 : ℝ≥0∞) ^ p * max (muckenhouptApConst μ p w) 1)⁻¹) *
        (μ.withDensity w) (ball y r) := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  rcases le_or_gt r 0 with hr | hr
  · simp [subset_empty_iff.1 (hEB.trans (ball_eq_empty.2 hr).subset), ball_eq_empty.2 hr]
  have hfin : μ (ball y r) ≠ ∞ := hD.measure_ball_ne_top y r
  have hpos : μ (ball y r) ≠ 0 := (measure_ball_pos μ y hr).ne'
  have hwBfin : (μ.withDensity w) (ball y r) ≠ ∞ := hw.withDensity_ball_ne_top y hr hpos hfin
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * max (muckenhouptApConst μ p w) 1
  have hKfin : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
    (max_lt hw.const_lt_top ENNReal.one_lt_top).ne
  have hKpos : K ≠ 0 := mul_ne_zero (ENNReal.rpow_pos_of_nonneg two_pos hp0.le).ne'
    (one_pos.trans_le (le_max_right _ _)).ne'
  have hKinv_le : K⁻¹ ≤ 1 := ENNReal.inv_le_one.2 <|
    (ENNReal.one_lt_rpow (by norm_num) hp0).le.trans
      (le_mul_of_one_le_right zero_le (le_max_right _ _))
  -- From `μ(E) ≤ 2⁻¹ μ(B)`, the complement `B \ E` has `μ(B \ E) ≥ 2⁻¹ μ(B)`.
  have hcompl : (2 : ℝ≥0∞)⁻¹ * μ (ball y r) ≤ μ (ball y r \ E) := by
    rw [measure_sdiff hEB hEm.nullMeasurableSet (ne_top_of_le_ne_top hfin (measure_mono hEB))]
    have hhalf : (1 - (2 : ℝ≥0∞)⁻¹) * μ (ball y r) = (2 : ℝ≥0∞)⁻¹ * μ (ball y r) := by
      congr 1; exact ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm
    rw [← hhalf, ENNReal.sub_mul (fun _ _ ↦ hfin), one_mul]
    exact tsub_le_tsub_left hμE _
  have hrat : (2 : ℝ≥0∞)⁻¹ ≤ μ (ball y r \ E) / μ (ball y r) :=
    (ENNReal.le_div_iff_mul_le (.inl hpos) (.inl hfin)).2 hcompl
  have hmr := hw.measure_mul_div_rpow_le y hr hfin (measurableSet_ball.diff hEm) sdiff_subset
  have hpow : ((2 : ℝ≥0∞) ^ p)⁻¹ ≤ (μ (ball y r \ E) / μ (ball y r)) ^ p := by
    rw [← ENNReal.inv_rpow]; exact ENNReal.rpow_le_rpow hrat hp0.le
  have hνcompl : K⁻¹ * (μ.withDensity w) (ball y r) ≤ (μ.withDensity w) (ball y r \ E) := by
    rw [ENNReal.inv_mul_le_iff hKpos hKfin]
    have h1 : (μ.withDensity w) (ball y r) * ((2 : ℝ≥0∞) ^ p)⁻¹ ≤
        max (muckenhouptApConst μ p w) 1 * (μ.withDensity w) (ball y r \ E) :=
      ((mul_le_mul_right hpow _).trans hmr).trans (by gcongr; exact le_max_left _ _)
    rw [ENNReal.mul_inv_le_iff (ENNReal.rpow_pos_of_nonneg two_pos hp0.le).ne'
      (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))] at h1
    exact h1.trans_eq (by ring)
  -- Convert `K⁻¹ w(B) ≤ w(B \ E)` to `w(E) ≤ (1 - K⁻¹) w(B)`.
  rw [measure_sdiff hEB hEm.nullMeasurableSet
    (ne_top_of_le_ne_top hwBfin (measure_mono hEB))] at hνcompl
  rw [ENNReal.sub_mul (fun _ _ ↦ hwBfin), one_mul]
  refine ENNReal.le_sub_of_add_le_right
    (ENNReal.mul_ne_top (hKinv_le.trans_lt ENNReal.one_lt_top).ne hwBfin) ?_
  rw [add_comm]
  exact (ENNReal.le_sub_iff_add_le_right
    (ne_top_of_le_ne_top hwBfin (measure_mono hEB)) (measure_mono hEB)).1 hνcompl

/-- Every `A_p` weight (`1 < p`) satisfies the small-measure `A_∞` condition: there exist
`α ∈ (0, 1)` and `β < 1` such that for every measurable `E ⊆ B(y, r)` with `μ(E) ≤ α * μ(B(y, r))`,
`(μ.withDensity w)(E) ≤ β * (μ.withDensity w)(B(y, r))`. -/
theorem IsMuckenhouptAp.exists_aInfty_measure_le [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w) :
    ∃ (α β : ℝ≥0∞), 0 < α ∧ α < 1 ∧ β < 1 ∧
      ∀ (y : X) (r : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y r →
        μ E ≤ α * μ (ball y r) →
        (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y r) := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  have hKfin : (2 : ℝ≥0∞) ^ p * max (muckenhouptApConst μ p w) 1 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
      (max_lt hw.const_lt_top ENNReal.one_lt_top).ne
  exact ⟨(2 : ℝ≥0∞)⁻¹, 1 - ((2 : ℝ≥0∞) ^ p * max (muckenhouptApConst μ p w) 1)⁻¹,
    by simp, ENNReal.inv_lt_one.2 (by norm_num),
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.inv_ne_zero.2 hKfin),
    fun _ _ _ hEm hEB hμE ↦ hw.withDensity_le_of_measure_le_half hD hEm hEB hμE⟩

end HolderAndDoubling

end TauCeti
