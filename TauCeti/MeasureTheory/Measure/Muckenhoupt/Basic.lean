/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Covering.Vitali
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
* `TauCeti.muckenhouptApConst_le_of_le`, `TauCeti.IsMuckenhouptAp.mono`,
  `TauCeti.IsMuckenhouptA1.isMuckenhouptAp`: nesting `A₁ ⊆ A_p ⊆ A_q` for `1 < p ≤ q`, with
  `[w]_{A_q} ≤ [w]_{A_p} ≤ [w]_{A₁}`.
* `TauCeti.IsMuckenhouptAp.measure_mul_rpow_setLAverage_le`,
  `TauCeti.IsMuckenhouptAp.measure_div_rpow_le`: the Hölder average bound
  `w(B) (⨍_B f)^p ≤ [w]_{A_p} ∫_B f^p w` and the measure-ratio bound
  `(μ(E) / μ(B))^p ≤ [w]_{A_p} w(E) / w(B)` for `E ⊆ B`.
* `TauCeti.IsMuckenhouptAp.isDoubling`, `TauCeti.IsMuckenhouptA1.isDoubling`: weighted
  doubling `w(2B) ≤ D^p [w]_{A_p} w(B)` and `w(2B) ≤ D [w]_{A₁} w(B)`.
* `TauCeti.IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le`,
  `TauCeti.muckenhouptApConst_le_of_weakType`: the weak-type `(p, p)` characterization of `A_p`
  for the uncentred maximal function `M_u`, with constant `D^{2p} [w]_{A_p}`.
* `TauCeti.IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le`: the weak-type `(1, 1)`
  bound for `M_u` with `A₁` weights, with constant `D² [w]_{A₁}`.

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
  one_lt : 1 < p
  aemeasurable : AEMeasurable w μ
  ae_pos : ∀ᵐ x ∂μ, 0 < w x
  ae_lt_top : ∀ᵐ x ∂μ, w x < ∞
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
  aemeasurable : AEMeasurable w μ
  ae_pos : ∀ᵐ x ∂μ, 0 < w x
  ae_lt_top : ∀ᵐ x ∂μ, w x < ∞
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

/-- Helper: `a ^ p = a * a ^ (p - 1)` in `ℝ≥0∞` for `1 < p`. -/
private lemma rpow_eq_mul_rpow_sub_one (a : ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    a ^ p = a * a ^ (p - 1) := by
  have hp1 : 0 ≤ p - 1 := (sub_pos.2 hp).le
  have h1 : p = 1 + (p - 1) := by ring
  conv_lhs => rw [h1, ENNReal.rpow_add_of_nonneg (x := a) (y := 1) (z := p - 1) zero_le_one hp1,
    ENNReal.rpow_one]

/-- Helper: the lower average of a constant `c` is at most `c`. -/
private lemma laverage_const_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ≥0∞) :
    ⨍⁻ _, c ∂μ ≤ c := by
  rw [laverage_eq, lintegral_const, mul_comm, mul_div_assoc]
  exact ENNReal.mul_div_le

/-- Helper: negative powers reverse inequalities in `ℝ≥0∞`. -/
private lemma rpow_neg_le_rpow_neg {a b : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (h : a ≤ b) :
    b ^ (-r) ≤ a ^ (-r) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hr)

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
  have hconj : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.2 ⟨hp, by
    field_simp [hp1.ne']; ring⟩
  set ν := μ.restrict (ball x 1)
  -- Split `1 = w ^ (1 / p) * w ^ (-1 / p)` a.e. and apply Hölder's inequality on `B(x, 1)`.
  have h1 : ν univ = ∫⁻ z, ((fun z ↦ w z ^ p⁻¹) * (fun z ↦ w z ^ (-p⁻¹))) z ∂ν := by
    rw [← lintegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hw0, ae_restrict_of_ae hwtop] with z hz0 hztop
    simp only [Pi.mul_apply]
    rw [← ENNReal.rpow_add _ _ hz0.ne' hztop.ne, add_neg_cancel, ENNReal.rpow_zero]
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (hw.restrict.pow_const p⁻¹) (hw.restrict.pow_const (-p⁻¹))
  have hpow1 : (∫⁻ z, (w z ^ p⁻¹) ^ p ∂ν) = ∫⁻ z, w z ∂ν :=
    lintegral_congr fun z ↦ by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  have hpow2 : (∫⁻ z, (w z ^ (-p⁻¹)) ^ (p / (p - 1)) ∂ν) = ∫⁻ z, w z ^ (-(p - 1)⁻¹) ∂ν :=
    lintegral_congr fun z ↦ by rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp0.ne', hp1.ne']
  rw [← h1, hpow1, hpow2, one_div, one_div] at hHolder
  have hrpow := ENNReal.rpow_le_rpow hHolder hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul,
    show (p / (p - 1))⁻¹ * p = p - 1 by field_simp [hp0.ne', hp1.ne']] at hrpow
  -- Divide by `μ(B(x, 1)) ^ p = μ(B(x, 1)) * μ(B(x, 1)) ^ (p - 1)`.
  have hdiv : (1 : ℝ≥0∞) ≤
      (⨍⁻ z in ball x 1, w z ∂μ) * (⨍⁻ z in ball x 1, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
    rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hp1.le]
    have hrearr :
        (μ (ball x 1))⁻¹ * (∫⁻ z in ball x 1, w z ∂μ) *
          (((μ (ball x 1)) ^ (p - 1))⁻¹ * (∫⁻ z in ball x 1, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) =
        ((μ (ball x 1))⁻¹ * ((μ (ball x 1)) ^ (p - 1))⁻¹) *
          ((∫⁻ z in ball x 1, w z ∂μ) * (∫⁻ z in ball x 1, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by
      ring
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, hrearr,
      ← ENNReal.mul_inv (.inl (hpos x 1 one_pos)) (.inl (hfin x 1 one_pos)),
      ← rpow_eq_mul_rpow_sub_one _ hp, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le
        (.inl (ENNReal.rpow_pos_of_nonneg (hpos x 1 one_pos).bot_lt hp0.le).ne')
        (.inl (ENNReal.rpow_ne_top_of_nonneg hp0.le (hfin x 1 one_pos))),
      one_mul]
    simpa [ν] using hrpow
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
theorem muckenhouptApConst_le_of_le (hp : 1 < p) (hpq : p ≤ q) (w : X → ℝ≥0∞) :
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
  const_lt_top := (muckenhouptApConst_le_of_le hw.one_lt hpq w).trans_lt hw.const_lt_top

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
    refine (rpow_neg_le_rpow_neg hinv.le h1).trans_eq ?_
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
  have hconj : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.2 ⟨hw.one_lt, by
    field_simp [hp1.ne']; ring⟩
  set ν := μ.restrict (ball x r)
  rcases eq_or_ne (μ (ball x r)) 0 with hμ0 | hμ0
  · have hν0 : ν = 0 := by simp [ν, hμ0]
    rw [withDensity_apply w measurableSet_ball]
    simp [ν, hν0]
  -- Split `f = (f * w ^ (1 / p)) * w ^ (-1 / p)` a.e. and apply Hölder's inequality.
  have hae : ∀ᵐ z ∂ν, f z = ((f * fun z ↦ w z ^ p⁻¹) * (fun z ↦ w z ^ (-p⁻¹))) z := by
    filter_upwards [ae_restrict_of_ae hw.ae_pos, ae_restrict_of_ae hw.ae_lt_top] with z hz0 hztop
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ hz0.ne' hztop.ne, add_neg_cancel, ENNReal.rpow_zero,
      mul_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (hf.restrict.mul (hw.aemeasurable.restrict.pow_const p⁻¹))
    (hw.aemeasurable.restrict.pow_const (-p⁻¹))
  rw [← lintegral_congr_ae hae, one_div, one_div] at hH
  have hfac1 : ∫⁻ z, (f * fun z ↦ w z ^ p⁻¹) z ^ p ∂ν = ∫⁻ z in ball x r, f z ^ p * w z ∂μ :=
    lintegral_congr fun z ↦ by
      simp only [Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
        ENNReal.rpow_one]
  have hfac2 : ∫⁻ z, (w z ^ (-p⁻¹)) ^ (p / (p - 1)) ∂ν =
      ∫⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ :=
    lintegral_congr fun z ↦ by rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp0.ne', hp1.ne']
  rw [hfac1, hfac2] at hH
  have hrpow := ENNReal.rpow_le_rpow hH hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul,
    show (p / (p - 1))⁻¹ * p = p - 1 by field_simp [hp0.ne', hp1.ne']] at hrpow
  -- Multiply by `w(B)` and divide by `μ(B) ^ p`, then apply the `A_p` bound on `B`.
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
          rpow_eq_mul_rpow_sub_one _ hw.one_lt, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl hμ0) (.inl hfin)]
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

/-- **Weighted balls have finite measure:** for `w ∈ A_p` and a ball `B = B(x, r)` with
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
    refine ENNReal.div_pos ?_ hfin
    have h0 : ∀ᵐ z ∂μ.restrict (ball x r), 0 < w z ^ (-(p - 1)⁻¹) := by
      filter_upwards [ae_restrict_of_ae hw.ae_lt_top] with z hz
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_pos.2 (ENNReal.rpow_ne_top_of_nonneg hinv.le hz.ne)
    have hmk : AEMeasurable (fun z ↦ w z ^ (-(p - 1)⁻¹)) (μ.restrict (ball x r)) :=
      (hw.aemeasurable.restrict (s := ball x r)).pow_const (-(p - 1)⁻¹)
    rw [lintegral_congr_ae hmk.ae_eq_mk]
    refine ((lintegral_pos_iff_support hmk.measurable_mk).2 ?_).ne'
    have hsup : μ.restrict (ball x r) (Function.support (hmk.mk _)) =
        μ.restrict (ball x r) univ := by
      refine measure_congr ?_
      filter_upwards [h0, hmk.ae_eq_mk] with z hz hzeq
      simp [Function.mem_support, ← hzeq, hz.ne']
    rw [hsup, Measure.restrict_apply_univ]
    exact hpos.bot_lt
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
  have hmk : AEMeasurable w (μ.restrict (ball x r)) := hw.aemeasurable.restrict
  rw [withDensity_apply w measurableSet_ball, lintegral_congr_ae hmk.ae_eq_mk]
  refine (lintegral_pos_iff_support hmk.measurable_mk).2 ?_
  have hsup : μ.restrict (ball x r) (Function.support (hmk.mk w)) =
      μ.restrict (ball x r) univ := by
    refine measure_congr ?_
    filter_upwards [ae_restrict_of_ae hw.ae_pos, hmk.ae_eq_mk] with z hz hzeq
    simp [Function.mem_support, ← hzeq, hz.ne']
  rw [hsup, Measure.restrict_apply_univ]
  exact hpos.bot_lt

omit [OpensMeasurableSpace X] in
/-- Helper: on a locally finite open-positive doubling space, `D⁻¹ ≤ μ(B(x, r)) / μ(B(x, 2r))`. -/
private lemma inv_le_measure_ball_div_two_mul [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (x : X) {r : ℝ} (hr : 0 < r) :
    (0 : ℝ≥0∞) < D ∧ (D : ℝ≥0∞)⁻¹ ≤ μ (ball x r) / μ (ball x (2 * r)) := by
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  have hfin2 : μ (ball x (2 * r)) ≠ ∞ := hD.measure_ball_ne_top x (2 * r)
  have hpos2 : μ (ball x (2 * r)) ≠ 0 := (measure_ball_pos μ x h2r).ne'
  have hD_pos : (0 : ℝ≥0∞) < D := by
    by_contra hD0
    simp only [not_lt, nonpos_iff_eq_zero] at hD0
    have h2 := hD.measure_ball_two_mul_le x r
    rw [hD0, zero_mul, nonpos_iff_eq_zero] at h2
    exact hpos2 h2
  refine ⟨hD_pos, ?_⟩
  rw [ENNReal.le_div_iff_mul_le (.inl hpos2) (.inl hfin2),
    ENNReal.inv_mul_le_iff hD_pos.ne' ENNReal.coe_ne_top]
  exact hD.measure_ball_two_mul_le x r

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
  obtain ⟨hD_pos, hD_le⟩ := inv_le_measure_ball_div_two_mul hD x hr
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
  obtain ⟨hD_pos, hD_le⟩ := inv_le_measure_ball_div_two_mul hD x hr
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

end HolderAndDoubling

section WeakType

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ENorm F] {μ : Measure X} {D : ℝ≥0} {p : ℝ} {w : X → ℝ≥0∞}

omit [OpensMeasurableSpace X] in
/-- Helper: a ball with positive measure has positive radius. -/
private lemma radius_pos_of_measure_ball_pos {x : X} {r : ℝ} (h : 0 < μ (ball x r)) : 0 < r := by
  by_contra hle
  simp only [not_lt] at hle
  simp [ball_eq_empty.2 hle] at h

/-- Helper: transferring a lower bound `t ≤ ⨍_B ‖f‖ₑ` to `4B` for a doubling measure. -/
private lemma le_mul_setLAverage_four_mul [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    (f : X → F) {x : X} {r : ℝ} {t : ℝ≥0∞} (ht : t < ⨍⁻ z in ball x r, ‖f z‖ₑ ∂μ) :
    t ≤ (D : ℝ≥0∞) ^ 2 * ⨍⁻ z in ball x (4 * r), (ball x r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ := by
  have hpos_b : 0 < μ (ball x r) := measure_pos_of_lt_setLAverage ht
  have hr : 0 < r := radius_pos_of_measure_ball_pos hpos_b
  have hfin4 : μ (ball x (4 * r)) ≠ ∞ := hD.measure_ball_ne_top x (4 * r)
  have hdoub4 : μ (ball x (4 * r)) ≤ (D : ℝ≥0∞) ^ 2 * μ (ball x r) := by
    rw [show (4 : ℝ) * r = 2 ^ 2 * r by ring]
    exact_mod_cast hD.measure_ball_two_pow_mul_le x r 2
  have hpos4 : μ (ball x (4 * r)) ≠ 0 :=
    (hpos_b.trans_le (measure_mono (ball_subset_ball (by linarith)))).ne'
  have hinv : (μ (ball x r))⁻¹ ≤ (D : ℝ≥0∞) ^ 2 * (μ (ball x (4 * r)))⁻¹ := by
    rw [mul_comm, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hpos4) (.inl hfin4),
      ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff_le_mul (.inl hpos_b.ne')
        (.inl (ne_top_of_le_ne_top hfin4 (measure_mono (ball_subset_ball (by linarith)))))]
    exact hdoub4
  have h1 := ht.le
  rw [setLAverage_eq] at h1 ⊢
  rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.2 (ball_subset_ball (by linarith))]
  refine h1.trans ?_
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc]
  exact mul_le_mul_left hinv _

/-- Shared Vitali covering engine for weighted weak-type bounds: if every ball `B = B(y, r)`
where `t < ⨍_B ‖f‖ₑ` satisfies `s * ν(4B) ≤ K * ∫_B g` and `ν(4B) > 0`, then
`s * ν({M_u f > t}) ≤ K * ∫ g`. -/
private lemma mul_meas_ball_radius_le_of_ball_bound
    {ν : Measure X} {g : X → ℝ≥0∞} {f : X → F} {s t K : ℝ≥0∞} (hs0 : s ≠ 0) (R : ℝ)
    (hball : ∀ y r, t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ →
      s * ν (ball y (4 * r)) ≤ K * ∫⁻ z in ball y r, g z ∂μ)
    (hνpos : ∀ y r, 0 < μ (ball y r) → 0 < ν (ball y (4 * r))) :
    s * ν {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} ≤
      K * ∫⁻ x, g x ∂μ := by
  set B : X × ℝ → Set X := fun p ↦ ball p.1 p.2
  set T : Set (X × ℝ) := {p | p.2 ≤ R ∧ t < ⨍⁻ z in ball p.1 p.2, ‖f z‖ₑ ∂μ}
  have hne (p : X × ℝ) (hp : p ∈ T) : (B p).Nonempty :=
    nonempty_of_measure_ne_zero (measure_pos_of_lt_setLAverage hp.2).ne'
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B T
    (fun p ↦ p.2) (3 / 2) (by norm_num) (fun p hp ↦ (nonempty_ball.1 (hne p hp)).le) R
    (fun p hp ↦ hp.1) hne
  have hsub : {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} ⊆
      ⋃ b ∈ u, ball b.1 (4 * b.2) := by
    rintro x ⟨y, r, hr, hx, ht⟩
    obtain ⟨b, hb, ⟨z, hz₁, hz₂⟩, hδ⟩ := hcov (y, r) ⟨hr, ht⟩
    refine mem_biUnion hb (mem_ball.2 ?_)
    simp only [B, mem_ball] at hx hz₁ hz₂ hδ
    linarith [dist_triangle4 x y z b.1, dist_comm y z]
  have hsum : s * ∑' b : u, ν (ball b.val.1 (4 * b.val.2)) ≤ K * ∫⁻ x, g x ∂μ := by
    rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
    refine iSup_le fun S ↦ ?_
    rw [Finset.mul_sum]
    calc ∑ b ∈ S, s * ν (ball b.val.1 (4 * b.val.2))
        ≤ ∑ b ∈ S, K * ∫⁻ z in B b, g z ∂μ :=
          Finset.sum_le_sum fun b _ ↦ hball b.val.1 b.val.2 (huT b.property).2
      _ = K * ∫⁻ z in ⋃ b ∈ S, B b, g z ∂μ := by
          rw [← Finset.mul_sum, lintegral_biUnion_finset (t := fun b : u ↦ B b)
            (fun b _ c _ hbc ↦ hdisj b.property c.property (Subtype.coe_injective.ne hbc))
            (fun _ _ ↦ measurableSet_ball)]
      _ ≤ K * ∫⁻ x, g x ∂μ := by gcongr; exact Measure.restrict_le_self
  rcases eq_or_ne (K * ∫⁻ x, g x ∂μ) ∞ with htop | hfin
  · rw [htop]; exact le_top
  have hfin_sum : ∑' b : u, ν (ball b.val.1 (4 * b.val.2)) ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.mul_top hs0] at hsum; exact hfin (top_unique hsum)
  have hu_count : u.Countable := by
    have hc := Summable.countable_support_ennreal hfin_sum
    have hsupp : Function.support (fun b : u ↦ ν (ball b.val.1 (4 * b.val.2))) = univ := by
      ext ⟨b, hb⟩
      simpa [Function.mem_support] using
        (hνpos b.1 b.2 (measure_pos_of_lt_setLAverage (huT hb).2)).ne'
    rw [hsupp] at hc
    exact countable_coe_iff.1 (countable_univ_iff.1 hc)
  exact ((mul_le_mul_right ((measure_mono hsub).trans (measure_biUnion_le _ hu_count _)) s)).trans
    hsum

private lemma mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound
    {ν : Measure X} {g : X → ℝ≥0∞} {f : X → F} {s t K : ℝ≥0∞} (hs0 : s ≠ 0)
    (hball : ∀ y r, t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ →
      s * ν (ball y (4 * r)) ≤ K * ∫⁻ z in ball y r, g z ∂μ)
    (hνpos : ∀ y r, 0 < μ (ball y r) → 0 < ν (ball y (4 * r))) :
    s * ν {x | t < uncenteredMaximalFunction μ f x} ≤ K * ∫⁻ x, g x ∂μ := by
  have hU : {x | t < uncenteredMaximalFunction μ f x} =
      ⋃ n : ℕ, {x | ∃ y, ∃ r : ℝ, r ≤ n ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨y, r, hx, ht⟩ := lt_uncenteredMaximalFunction_iff.1 hx
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact mem_iUnion.2 ⟨n, y, r, hn, hx, ht⟩
    · obtain ⟨-, y, r, -, hx, ht⟩ := mem_iUnion.1 hx
      exact lt_uncenteredMaximalFunction_iff.2 ⟨y, r, hx, ht⟩
  have hmono : Monotone fun n : ℕ ↦
      {x | ∃ y, ∃ r : ℝ, r ≤ n ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} :=
    fun m n hmn x ⟨y, r, hr, hx, ht⟩ ↦ ⟨y, r, hr.trans (by exact_mod_cast hmn), hx, ht⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ mul_meas_ball_radius_le_of_ball_bound hs0 n hball hνpos

/-- **Weighted weak-type `(p, p)` inequality for `M_u`:** if `μ` is locally finite and doubling
with constant `D`, and `w ∈ A_p`, then for every `f` with `‖f‖ₑ` a.e. measurable and every
`t : ℝ≥0∞`,
`t ^ p * w({M_u f > t}) ≤ D ^ (2 * p) * [w]_{A_p} * ∫ ‖f‖ₑ ^ p * w dμ`. -/
theorem IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w)
    {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (t : ℝ≥0∞) :
    t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ (2 * p) * muckenhouptApConst μ p w * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [ENNReal.zero_rpow_of_pos hp0]
  refine mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound (μ := μ)
    (ENNReal.rpow_pos_of_nonneg ht0.bot_lt hp0.le).ne'
    (fun y r ht ↦ ?_) (fun y r hpos ↦ ?_)
  · have hr : 0 < r := radius_pos_of_measure_ball_pos (measure_pos_of_lt_setLAverage ht)
    have havg4 := le_mul_setLAverage_four_mul hD f ht
    have hAp4 := hw.measure_mul_rpow_setLAverage_le
      (f := (ball y r).indicator fun z ↦ ‖f z‖ₑ) (hf.indicator measurableSet_ball) y
      (mul_pos (by norm_num) hr) (hD.measure_ball_ne_top y (4 * r))
    have hrhs4 : ∫⁻ z in ball y (4 * r), ((ball y r).indicator (fun z ↦ ‖f z‖ₑ) z) ^ p * w z ∂μ =
        ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ := by
      have hfun : (fun z ↦ ((ball y r).indicator (fun z ↦ ‖f z‖ₑ) z) ^ p * w z) =
          (ball y r).indicator (fun z ↦ ‖f z‖ₑ ^ p * w z) := by
        ext z; by_cases hz : z ∈ ball y r <;> simp [hz, ENNReal.zero_rpow_of_pos hp0]
      rw [hfun, lintegral_indicator measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.2 (ball_subset_ball (by linarith))]
    rw [hrhs4] at hAp4
    have hpow := ENNReal.rpow_le_rpow havg4 hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      Nat.cast_ofNat] at hpow
    calc t ^ p * (μ.withDensity w) (ball y (4 * r))
        ≤ ((D : ℝ≥0∞) ^ (2 * p) *
            (⨍⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) ^ p) *
            (μ.withDensity w) (ball y (4 * r)) := by gcongr
      _ = (D : ℝ≥0∞) ^ (2 * p) * ((μ.withDensity w) (ball y (4 * r)) *
            (⨍⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) ^ p) := by ring
      _ ≤ (D : ℝ≥0∞) ^ (2 * p) *
            (muckenhouptApConst μ p w * ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ) := by gcongr
      _ = (D : ℝ≥0∞) ^ (2 * p) * muckenhouptApConst μ p w *
            ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ := by ring
  · have hr : 0 < r := radius_pos_of_measure_ball_pos hpos
    exact (hw.withDensity_ball_pos y hpos.ne').trans_le
      (measure_mono (ball_subset_ball (by linarith)))

/-- **Weighted weak-type `(1, 1)` inequality for `M_u` with `A₁` weights:** if `μ` is locally
finite and doubling with constant `D`, and `w ∈ A₁`, then for every `f` and every `t`,
`t * w({M_u f > t}) ≤ D ^ 2 * [w]_{A₁} * ∫ ‖f‖ₑ * w dμ`. -/
theorem IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptA1 μ w) (f : X → F) (t : ℝ≥0∞) :
    t * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ 2 * muckenhouptA1Const μ w * ∫⁻ x, ‖f x‖ₑ * w x ∂μ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  refine mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound (μ := μ) ht0
    (fun y r ht ↦ ?_) (fun y r hpos ↦ ?_)
  · have hr : 0 < r := radius_pos_of_measure_ball_pos (measure_pos_of_lt_setLAverage ht)
    have havg4 := le_mul_setLAverage_four_mul hD f ht
    have hA1 := hw.measure_mul_setLAverage_le ((ball y r).indicator fun z ↦ ‖f z‖ₑ) y
      (hD.measure_ball_ne_top y (4 * r))
    have hrhs4 : ∫⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z ∂μ =
        ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ := by
      have hfun : (fun z ↦ (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z) =
          (ball y r).indicator (fun z ↦ ‖f z‖ₑ * w z) := by
        ext z; by_cases hz : z ∈ ball y r <;> simp [hz]
      rw [hfun, lintegral_indicator measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.2 (ball_subset_ball (by linarith))]
    rw [hrhs4] at hA1
    calc t * (μ.withDensity w) (ball y (4 * r))
        ≤ ((D : ℝ≥0∞) ^ 2 * ⨍⁻ z in ball y (4 * r),
            (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) *
            (μ.withDensity w) (ball y (4 * r)) := by gcongr
      _ = (D : ℝ≥0∞) ^ 2 * ((μ.withDensity w) (ball y (4 * r)) *
            ⨍⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) := by ring
      _ ≤ (D : ℝ≥0∞) ^ 2 * (muckenhouptA1Const μ w * ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ) := by
          gcongr
      _ = (D : ℝ≥0∞) ^ 2 * muckenhouptA1Const μ w * ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ := by ring
  · have hr : 0 < r := radius_pos_of_measure_ball_pos hpos
    exact ((hw.isMuckenhouptAp one_lt_two).withDensity_ball_pos y hpos.ne').trans_le
      (measure_mono (ball_subset_ball (by linarith)))

/-- Helper: `a ^ p = ⨆ t < a, t ^ p` in `ℝ≥0∞` for `p > 0`. -/
private lemma rpow_eq_iSup_lt (a : ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) :
    a ^ p = ⨆ (t : ℝ≥0∞) (_ : t < a), t ^ p := by
  refine le_antisymm ?_ (iSup₂_le fun t ht ↦ ENNReal.rpow_le_rpow ht.le hp0.le)
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  have hlt : b ^ p⁻¹ < a := by
    have := ENNReal.rpow_lt_rpow hb (inv_pos.2 hp0)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one] at this
  have heq : (b ^ p⁻¹) ^ p = b := by
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  exact heq.ge.trans (le_iSup₂ (f := fun t (_ : t < a) ↦ t ^ p) (b ^ p⁻¹) hlt)

/-- Helper: `((w + ε) ^ (-(p - 1)⁻¹)) ^ p * w ≤ (w + ε) ^ (-(p - 1)⁻¹)` for `1 < p` and `ε ≠ 0`. -/
private lemma rpow_add_mul_le {p : ℝ} (hp : 1 < p) {a ε : ℝ≥0∞} (hε0 : ε ≠ 0) :
    ((a + ε) ^ (-(p - 1)⁻¹)) ^ p * a ≤ (a + ε) ^ (-(p - 1)⁻¹) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hneg : -(p - 1)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hp1)
  calc ((a + ε) ^ (-(p - 1)⁻¹)) ^ p * a
      ≤ ((a + ε) ^ (-(p - 1)⁻¹)) ^ p * (a + ε) := by gcongr; exact le_self_add
    _ = (a + ε) ^ (-(p - 1)⁻¹ * p) * (a + ε) ^ (1 : ℝ) := by
        rw [← ENNReal.rpow_mul, ENNReal.rpow_one]
    _ = (a + ε) ^ (-(p - 1)⁻¹) := by
        rcases eq_or_ne (a + ε) ∞ with htop | htop
        · have hpos_exp : (0 : ℝ) < (p - 1)⁻¹ * p := by positivity
          simp [htop, ENNReal.top_rpow_of_neg hneg, hpos_exp]
        · rw [← ENNReal.rpow_add _ _ (by simp [hε0]) htop]
          congr 1; field_simp [hp1.ne']; ring

/-- Perturbed single-ball step for `TauCeti.muckenhouptApConst_le_of_weakType`: testing weak
type `(p, p)` on `1_B * (w + ε)^{-(p - 1)⁻¹}` bounds the `ε`-regularized `A_p` product by `C`. -/
private lemma ball_add_le_of_weakType (hp : 1 < p) (hw : AEMeasurable w μ)
    {x : X} {r : ℝ} (hB0 : μ (ball x r) ≠ 0) (hBfin : μ (ball x r) ≠ ∞) {C ε : ℝ≥0∞}
    (hε0 : ε ≠ 0)
    (hweak : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ → ∀ t : ℝ≥0∞,
      t ^ p * (μ.withDensity w) {z | t < uncenteredMaximalFunction μ f z} ≤
        C * ∫⁻ z, f z ^ p * w z ∂μ) :
    (⨍⁻ z in ball x r, w z ∂μ) *
      (⨍⁻ z in ball x r, (w z + ε) ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) ≤ C := by
  have hp0 : 0 < p := one_pos.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  set B := ball x r
  set g : X → ℝ≥0∞ := fun z ↦ (w z + ε) ^ (-(p - 1)⁻¹)
  set f : X → ℝ≥0∞ := B.indicator g
  have hf : AEMeasurable f μ :=
    ((hw.add aemeasurable_const).pow_const _).indicator measurableSet_ball
  set a := ⨍⁻ z in B, g z ∂μ
  have ha_eq : ⨍⁻ z in B, f z ∂μ = a :=
    laverage_congr (ae_restrict_mem measurableSet_ball |>.mono fun z hz ↦ indicator_of_mem hz g)
  -- For every `t < a`, `B ⊆ {t < M_u f}`, so weak type gives `t ^ p * w(B) ≤ C * ∫_B g`.
  have hweak_t (t : ℝ≥0∞) (ht : t < a) :
      t ^ p * (μ.withDensity w) B ≤ C * ∫⁻ z in B, g z ∂μ := by
    have hsub : B ⊆ {y | t < uncenteredMaximalFunction μ f y} := fun y hy ↦ by
      refine ht.trans_le ?_
      rw [← ha_eq]
      simpa only [eNorm_eq_self] using setLAverage_le_uncenteredMaximalFunction μ f hy
    calc t ^ p * (μ.withDensity w) B
        ≤ t ^ p * (μ.withDensity w) {y | t < uncenteredMaximalFunction μ f y} := by gcongr
      _ ≤ C * ∫⁻ y, f y ^ p * w y ∂μ := hweak f hf t
      _ = C * ∫⁻ y in B, g y ^ p * w y ∂μ := by
          congr 1
          have hfun : (fun y ↦ f y ^ p * w y) = B.indicator (fun y ↦ g y ^ p * w y) := by
            ext y; by_cases hy : y ∈ B <;> simp [f, hy, ENNReal.zero_rpow_of_pos hp0]
          rw [hfun, lintegral_indicator measurableSet_ball]
      _ ≤ C * ∫⁻ y in B, g y ∂μ := by gcongr with y; exact rpow_add_mul_le hp hε0
  -- Take `iSup_{t < a}` to get `a ^ p * w(B) ≤ C * ∫_B g`, then cancel `μ(B) * a`.
  have hweak_a : a ^ p * (μ.withDensity w) B ≤ C * ∫⁻ z in B, g z ∂μ := by
    rw [rpow_eq_iSup_lt a hp0, ENNReal.iSup_mul]
    exact iSup_le fun t ↦ by rw [ENNReal.iSup_mul]; exact iSup_le fun ht ↦ hweak_t t ht
  rcases eq_or_ne a 0 with ha0 | ha0
  · simp [ha0, ENNReal.zero_rpow_of_pos hp1]
  have ha_ne_top : a ≠ ∞ := by
    have hε_pow : ε ^ (-(p - 1)⁻¹) ≠ ∞ := by
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos_of_nonneg hε0.bot_lt hinv.le).ne'
    refine ne_top_of_le_ne_top hε_pow ?_
    exact (laverage_mono_ae (.of_forall fun z ↦ rpow_neg_le_rpow_neg hinv.le le_add_self)).trans
      (laverage_const_le _)
  rw [withDensity_apply w measurableSet_ball, ← measure_mul_setLAverage _ hBfin,
    ← measure_mul_setLAverage _ hBfin, rpow_eq_mul_rpow_sub_one a hp] at hweak_a
  have h_lhs : (μ B * a) * ((⨍⁻ z in B, w z ∂μ) * a ^ (p - 1)) ≤ (μ B * a) * C := by
    calc (μ B * a) * ((⨍⁻ z in B, w z ∂μ) * a ^ (p - 1))
        = a * a ^ (p - 1) * (μ B * ⨍⁻ z in B, w z ∂μ) := by ring
      _ ≤ C * (μ B * a) := hweak_a
      _ = (μ B * a) * C := by ring
  exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero hB0 ha0)
    (ENNReal.mul_ne_top hBfin ha_ne_top)).1 h_lhs

/-- **Necessity of `A_p` for weak type `(p, p)`:** if `M_u` satisfies the weighted weak-type
`(p, p)` inequality with constant `C` for all a.e. measurable nonnegative functions, then
`[w]_{A_p} ≤ C`. -/
theorem muckenhouptApConst_le_of_weakType (hp : 1 < p) (hw : AEMeasurable w μ)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ ∞) {C : ℝ≥0∞}
    (hweak : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ → ∀ t : ℝ≥0∞,
      t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
        C * ∫⁻ x, f x ^ p * w x ∂μ) :
    muckenhouptApConst μ p w ≤ C := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hinv : 0 < (p - 1)⁻¹ := inv_pos.2 hp1
  refine muckenhouptApConst_le fun x r hr ↦ ?_
  set B := ball x r
  have hBfin : μ B ≠ ∞ := hfin x r hr
  rcases eq_or_ne (μ B) 0 with hB0 | hB0
  · have hres : μ.restrict B = 0 := by simp [hB0]
    simp [hres]
  -- Pass `ε = (n + 1)⁻¹ → 0` by monotone convergence.
  have hmono : Monotone fun n : ℕ ↦ fun z : X ↦ (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹) :=
    fun m n hmn z ↦ rpow_neg_le_rpow_neg hinv.le
      (add_le_add_right (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)) _)
  have hsup_pt (z : X) :
      (⨆ n : ℕ, (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹)) = w z ^ (-(p - 1)⁻¹) := by
    refine le_antisymm (iSup_le fun n ↦ rpow_neg_le_rpow_neg hinv.le le_self_add) ?_
    have hinv0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.inv_top] using
        (continuous_inv.tendsto (∞ : ℝ≥0∞)).comp
          (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1))
    have h1 : Tendsto (fun n : ℕ ↦ w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 (w z)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv0
    exact le_of_tendsto ((ENNReal.continuous_rpow_const.tendsto _).comp h1)
      (Eventually.of_forall fun n ↦ le_iSup
        (fun k : ℕ ↦ (w z + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹)) n)
  have havg_sup : ⨍⁻ z in B, w z ^ (-(p - 1)⁻¹) ∂μ =
      ⨆ n : ℕ, ⨍⁻ z in B, (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹) ∂μ := by
    simp only [setLAverage_eq]
    rw [← ENNReal.iSup_div]
    congr 1
    rw [show (fun z ↦ w z ^ (-(p - 1)⁻¹)) =
        fun z ↦ ⨆ n : ℕ, (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹) from
      funext fun z ↦ (hsup_pt z).symm]
    exact lintegral_iSup' (f := fun n z ↦ (w z + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (-(p - 1)⁻¹))
      (fun n ↦ (hw.restrict.add aemeasurable_const).pow_const _)
      (.of_forall fun z m n hmn ↦ hmono hmn z)
  rw [havg_sup, ENNReal.iSup_rpow_of_pos hp1, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ ball_add_le_of_weakType hp hw hB0 hBfin
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) hweak

end WeakType

end TauCeti
