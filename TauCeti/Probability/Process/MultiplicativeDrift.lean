/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Order.SuccPred.ENat
import TauCeti.Probability.Process.AdditiveDrift

/-!
# Multiplicative drift

Let `X` be a real process adapted to a filtration `ℱ` and let `T` be the first time that `X`
drops below `xmin > 0`. Multiplicative drift `δ` means `δ * X t ≤ X t - μ[X (t + 1) | ℱ t]`
almost everywhere on `{t < T}`.

## Main statements

* `MeasureTheory.IsStoppingTime.setIntegral_inter_lt_le_exp_mul`: for a stopping time `τ`, a
  process that is nonnegative up to `τ` and has multiplicative drift `δ` before `τ`, and an event
  `A ∈ ℱ 0`, the integral of `X t` over `A ∩ {t < τ}` is at most
  `exp (-δ * t) * ∫ ω in A, X 0 ω ∂μ`.
* `MeasureTheory.Adapted.multiplicativeDrift_tail`: under multiplicative drift with any real
  `δ`, `μ (A ∩ {t < T}) ≤ ofReal (exp (-δ * t) * (∫ ω in A, X 0 ω ∂μ) / xmin)` for each
  `t : ℕ` and each `A ∈ ℱ 0`.
* `MeasureTheory.Adapted.multiplicativeDrift_upper`: if moreover `δ > 0` and `xmin ≤ X 0`
  almost everywhere, then for each `A ∈ ℱ 0`,
  `∫⁻ ω in A, T ω ∂μ ≤ ofReal ((μ.real A + ∫ ω in A, log (X 0 ω / xmin) ∂μ) / δ)`.

The upper bound applies `MeasureTheory.IsStoppingTime.additiveDrift_upper` to the potential
`1 + log (y / xmin)` for `y ≥ xmin`, extended below `xmin` by the line `y / xmin`; this potential
has additive drift `δ` before `T`.

## References

* T. Kötzing and M. S. Krejca, *First-hitting times under additive drift*, arXiv:1805.09415v1
  (2018), Corollary 11, p. 11.
* J. Lengler, *Drift analysis*, arXiv:1712.00964v2 (2018), Theorem 18, p. 28.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {δ : ℝ} {A : Set Ω}

/-- One step of multiplicative drift: the integral of `X (Order.succ t)` over
`A ∩ {Order.succ t < τ}` is at most `1 - δ` times the integral of `X t` over `A ∩ {t < τ}`. -/
theorem IsStoppingTime.setIntegral_inter_lt_succ_le {ι : Type*} [LinearOrder ι] [SuccOrder ι]
    {ℱ : Filtration ι m} {τ : Ω → WithTop ι} {X : ι → Ω → ℝ} (hτ : IsStoppingTime ℱ τ) {t : ι}
    [SigmaFinite (μ.trim (ℱ.le t))]
    (ht : IntegrableOn (X t) (A ∩ {ω | (t : WithTop ι) < τ ω}) μ)
    (hs : Integrable (X (Order.succ t)) μ)
    (hnonneg : ∀ᵐ ω ∂μ, ((Order.succ t : ι) : WithTop ι) ≤ τ ω → 0 ≤ X (Order.succ t) ω)
    (hdrift : ∀ᵐ ω ∂μ, (t : WithTop ι) < τ ω →
      δ * X t ω ≤ X t ω - μ[X (Order.succ t) | ℱ t] ω)
    (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A ∩ {ω | ((Order.succ t : ι) : WithTop ι) < τ ω}, X (Order.succ t) ω ∂μ ≤
      (1 - δ) * ∫ ω in A ∩ {ω | (t : WithTop ι) < τ ω}, X t ω ∂μ := by
  have hS : MeasurableSet[ℱ t] (A ∩ {ω | (t : WithTop ι) < τ ω}) :=
    hA.inter (hτ.measurableSet_gt t)
  have hsub : A ∩ {ω | ((Order.succ t : ι) : WithTop ι) < τ ω} ⊆ A ∩ {ω | (t : WithTop ι) < τ ω} :=
    Set.inter_subset_inter_right A (Set.ofPred_subset_ofPred.mpr fun _ h ↦
      (WithTop.coe_le_coe.mpr (Order.le_succ t)).trans_lt h)
  calc ∫ ω in A ∩ {ω | ((Order.succ t : ι) : WithTop ι) < τ ω}, X (Order.succ t) ω ∂μ
      ≤ ∫ ω in A ∩ {ω | (t : WithTop ι) < τ ω}, X (Order.succ t) ω ∂μ := by
        refine setIntegral_mono_set hs.integrableOn ?_ (ae_of_all _ hsub)
        rw [Filter.EventuallyLE, ae_restrict_iff' (ℱ.le t _ hS)]
        filter_upwards [hnonneg] with ω hω hmem
        refine hω ?_
        have hlt : (t : WithTop ι) < τ ω := hmem.2
        cases h : τ ω with
        | top => exact le_top
        | coe i =>
          rw [h, WithTop.coe_lt_coe] at hlt
          exact WithTop.coe_le_coe.mpr (Order.succ_le_of_lt hlt)
    _ = ∫ ω in A ∩ {ω | (t : WithTop ι) < τ ω}, μ[X (Order.succ t) | ℱ t] ω ∂μ :=
        (setIntegral_condExp (ℱ.le t) hs hS).symm
    _ ≤ ∫ ω in A ∩ {ω | (t : WithTop ι) < τ ω}, (1 - δ) * X t ω ∂μ := by
        refine setIntegral_mono_on_ae integrable_condExp.integrableOn
          (ht.const_mul _) (ℱ.le t _ hS) ?_
        filter_upwards [hdrift] with ω hω hmem
        linarith [hω hmem.2]
    _ = (1 - δ) * ∫ ω in A ∩ {ω | (t : WithTop ι) < τ ω}, X t ω ∂μ := integral_const_mul _ _

variable {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℝ} {xmin : ℝ}

namespace IsStoppingTime

variable {τ : Ω → ℕ∞}

/-- **Multiplicative drift, integral form.** If `X` is nonnegative up to a stopping time `τ`
and `δ * X t ≤ X t - μ[X (t + 1) | ℱ t]` before `τ`, then for every `A ∈ ℱ 0` and every
`t : ℕ`, the integral of `X t` over `A ∩ {t < τ}` is at most
`exp (-δ * t) * ∫ ω in A, X 0 ω ∂μ`. -/
theorem setIntegral_inter_lt_le_exp_mul [SigmaFiniteFiltration μ ℱ] (hτ : IsStoppingTime ℱ τ)
    (hint : ∀ t, Integrable (X t) μ)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω → δ * X t ω ≤ X t ω - μ[X (t + 1) | ℱ t] ω)
    (hA : MeasurableSet[ℱ 0] A) (t : ℕ) :
    ∫ ω in A ∩ {ω | (t : ℕ∞) < τ ω}, X t ω ∂μ ≤ Real.exp (-δ * t) * ∫ ω in A, X 0 ω ∂μ := by
  have hpos (s : ℕ) : 0 ≤ ∫ ω in A ∩ {ω | (s : ℕ∞) < τ ω}, X s ω ∂μ := by
    refine setIntegral_nonneg_ae (ℱ.le s _ ((ℱ.mono (Nat.zero_le s) _ hA).inter
      (hτ.measurableSet_gt s))) ?_
    filter_upwards [hnonneg s] with ω hω hmem using hω hmem.2.le
  induction t with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    refine setIntegral_mono_set (hint 0).integrableOn ?_
      (ae_of_all _ Set.inter_subset_left)
    filter_upwards [ae_restrict_of_ae (hnonneg 0)] with ω hω using
      hω (by rw [Nat.cast_zero]; exact zero_le)
  | succ t ih =>
    calc ∫ ω in A ∩ {ω | ((t + 1 : ℕ) : ℕ∞) < τ ω}, X (t + 1) ω ∂μ
        ≤ (1 - δ) * ∫ ω in A ∩ {ω | (t : ℕ∞) < τ ω}, X t ω ∂μ :=
          -- The one-step lemma uses `WithTop ℕ`, which is `ℕ∞` (see `ENat.some_eq_natCast`).
          by simpa only [Order.succ_eq_add_one] using!
            hτ.setIntegral_inter_lt_succ_le (hint t).integrableOn (hint (t + 1))
              (hnonneg (t + 1)) (hdrift t) (ℱ.mono (Nat.zero_le t) _ hA)
      _ ≤ Real.exp (-δ) * (Real.exp (-δ * t) * ∫ ω in A, X 0 ω ∂μ) := by
          have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
          exact (mul_le_mul_of_nonneg_right h1 (hpos t)).trans
            (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
      _ = Real.exp (-δ * ((t + 1 : ℕ) : ℝ)) * ∫ ω in A, X 0 ω ∂μ := by
          rw [← mul_assoc, ← Real.exp_add]
          push_cast
          ring_nf

end IsStoppingTime

section Potential

/-- The potential `1 + log (y / xmin)` for `y ≥ xmin`, extended below `xmin` by the tangent line
`y / xmin`. -/
private noncomputable def potential (xmin y : ℝ) : ℝ :=
  1 + Real.log (max y xmin / xmin) + (min y xmin - xmin) / xmin

private theorem potential_of_le {y : ℝ} (hy : xmin ≤ y) :
    potential xmin y = 1 + Real.log (y / xmin) := by
  rw [potential, max_eq_left hy, min_eq_right hy, sub_self, zero_div, add_zero]

private theorem potential_of_lt (hxmin : 0 < xmin) {y : ℝ} (hy : y < xmin) :
    potential xmin y = y / xmin := by
  rw [potential, max_eq_right hy.le, min_eq_left hy.le, div_self hxmin.ne', Real.log_one, sub_div,
    div_self hxmin.ne']
  ring

private theorem potential_nonneg (hxmin : 0 < xmin) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ potential xmin y := by
  rcases le_or_gt xmin y with h | h
  · rw [potential_of_le h]
    linarith [Real.log_nonneg ((one_le_div hxmin).mpr h)]
  · rw [potential_of_lt hxmin h]
    exact div_nonneg hy hxmin.le

private theorem abs_potential_le (hxmin : 0 < xmin) (y : ℝ) : |potential xmin y| ≤ |y| / xmin := by
  rcases le_or_gt xmin y with h | h
  · have hy0 : 0 < y := hxmin.trans_le h
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hxmin)
    have hlog0 := Real.log_nonneg ((one_le_div hxmin).mpr h)
    rw [potential_of_le h, abs_of_pos hy0, abs_of_nonneg (by linarith)]
    linarith
  · rw [potential_of_lt hxmin h, abs_div, abs_of_pos hxmin]

/-- The potential lies below each of its tangent lines at points `x ≥ xmin`. -/
private theorem potential_le (hxmin : 0 < xmin) {x : ℝ} (hx : xmin ≤ x) (y : ℝ) :
    potential xmin y ≤ potential xmin x - 1 + x⁻¹ * y := by
  have hx0 : 0 < x := hxmin.trans_le hx
  rw [potential_of_le hx]
  rcases le_or_gt xmin y with hy | hy
  · have hy0 : 0 < y := hxmin.trans_le hy
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne', div_eq_inv_mul] at hlog
    rw [potential_of_le hy, Real.log_div hy0.ne' hxmin.ne', Real.log_div hx0.ne' hxmin.ne']
    linarith
  · have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hxmin)
    rw [inv_div] at hlog
    have h1 : xmin / x ≤ 1 := (div_le_one hx0).mpr hx
    have key : y / xmin ≤ 1 - xmin / x + x⁻¹ * y := by
      rw [div_le_iff₀ hxmin]
      have h2 : (1 - xmin / x + x⁻¹ * y) * xmin = xmin + (y - xmin) * (xmin / x) := by ring
      rw [h2]
      nlinarith [mul_le_mul_of_nonpos_left h1 (sub_nonpos.mpr hy.le)]
    rw [potential_of_lt hxmin hy]
    linarith

@[fun_prop]
private theorem measurable_potential : Measurable (potential xmin) := by
  unfold potential; fun_prop

private theorem integrable_potential_comp (hxmin : 0 < xmin) {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ potential xmin (f ω)) μ :=
  (hf.norm.div_const xmin).mono'
    (measurable_potential.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_potential_le hxmin (f ω))

/-- Under multiplicative drift `δ`, the potential has additive drift `δ` before the first time
that `X` drops below `xmin`. -/
private theorem condExp_potential_le [IsFiniteMeasure μ] {t : ℕ} (hX : Measurable[ℱ t] (X t))
    (hint : Integrable (X t) μ) (hint' : Integrable (X (t + 1)) μ) (hxmin : 0 < xmin)
    (hdrift : ∀ᵐ ω ∂μ, (t : ℕ∞) < Function.hittingAfter (X · ω) (Set.Iio xmin) 0 →
      δ * X t ω ≤ X t ω - μ[X (t + 1) | ℱ t] ω) :
    ∀ᵐ ω ∂μ, (t : ℕ∞) < Function.hittingAfter (X · ω) (Set.Iio xmin) 0 →
      μ[fun ω ↦ potential xmin (X (t + 1) ω) | ℱ t] ω ≤ potential xmin (X t ω) - δ := by
  set x : Ω → ℝ := fun ω ↦ max (X t ω) xmin
  have hxm : Measurable[ℱ t] x := hX.max measurable_const
  have hinvm : StronglyMeasurable[ℱ t] (fun ω ↦ (x ω)⁻¹) :=
    (by fun_prop : Measurable[ℱ t] _).stronglyMeasurable
  have hGm : StronglyMeasurable[ℱ t] (fun ω ↦ potential xmin (x ω) - 1) :=
    (by fun_prop : Measurable[ℱ t] _).stronglyMeasurable
  have hxi : Integrable x μ := hint.sup (integrable_const xmin)
  have hGi : Integrable (fun ω ↦ potential xmin (x ω) - 1) μ :=
    (integrable_potential_comp hxmin hxi).sub (integrable_const 1)
  have hprod : Integrable ((fun ω ↦ (x ω)⁻¹) * X (t + 1)) μ := by
    refine hint'.bdd_mul (c := xmin⁻¹) (hinvm.mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hxmin.trans_le (le_max_right _ _))]
    exact inv_anti₀ hxmin (le_max_right _ _)
  have hle := condExp_mono (m := ℱ t) (integrable_potential_comp hxmin hint')
    (hGi.add hprod)
    (ae_of_all _ fun ω ↦ potential_le hxmin (le_max_right (X t ω) xmin) (X (t + 1) ω))
  have hconst := condExp_of_stronglyMeasurable (ℱ.le t) hGm hGi
  filter_upwards [hle, condExp_add hGi hprod (ℱ t),
    condExp_mul_of_stronglyMeasurable_left hinvm hprod hint', hdrift]
    with ω hω hadd hpull hd hlt
  have hXt : xmin ≤ X t ω := not_lt.mp (Function.notMem_of_lt_hittingAfter t.zero_le hlt)
  have hx0 : 0 < X t ω := hxmin.trans_le hXt
  have hxω : x ω = X t ω := max_eq_left hXt
  simp only [hadd, Pi.add_apply, hconst, hpull, Pi.mul_apply, hxω] at hω
  have hstep : (X t ω)⁻¹ * μ[X (t + 1) | ℱ t] ω ≤ 1 - δ := by
    rw [inv_mul_le_iff₀ hx0]
    nlinarith [hd hlt]
  linarith

end Potential

namespace Adapted

/-- **Multiplicative drift, upper tail.** Let `T` be the first time that `X` drops below
`xmin > 0`. If `X` is nonnegative up to `T` and `δ * X t ≤ X t - μ[X (t + 1) | ℱ t]` before `T`,
then `μ (A ∩ {t < T}) ≤ ofReal (exp (-δ * t) * (∫ ω in A, X 0 ω ∂μ) / xmin)` for every `t : ℕ`
and every `A ∈ ℱ 0`. -/
theorem multiplicativeDrift_tail [SigmaFiniteFiltration μ ℱ] (hX : Adapted ℱ X)
    (hint : ∀ t, Integrable (X t) μ) (hxmin : 0 < xmin)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      (t : ℕ∞) ≤ Function.hittingAfter (X · ω) (Set.Iio xmin) 0 → 0 ≤ X t ω)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < Function.hittingAfter (X · ω) (Set.Iio xmin) 0 →
      δ * X t ω ≤ X t ω - μ[X (t + 1) | ℱ t] ω)
    (hA : MeasurableSet[ℱ 0] A) (t : ℕ) :
    μ (A ∩ {ω | (t : ℕ∞) < Function.hittingAfter (X · ω) (Set.Iio xmin) 0}) ≤
      ENNReal.ofReal (Real.exp (-δ * t) * (∫ ω in A, X 0 ω ∂μ) / xmin) := by
  have hT := hX.isStoppingTime_hittingAfter (s := Set.Iio xmin) (n := 0) measurableSet_Iio
  set S := A ∩ {ω | (t : ℕ∞) < Function.hittingAfter (X · ω) (Set.Iio xmin) 0}
  have hS : MeasurableSet S :=
    ℱ.le t _ ((ℱ.mono (Nat.zero_le t) _ hA).inter (hT.measurableSet_gt t))
  have hge : ∀ ω ∈ S, xmin ≤ X t ω := fun ω hω ↦
    not_lt.mp (Function.notMem_of_lt_hittingAfter t.zero_le hω.2)
  have hfin : μ S ≠ ∞ := ne_top_of_le_ne_top ((hint t).measure_ge_lt_top hxmin).ne
    (measure_mono fun ω hω ↦ hge ω hω)
  rw [← ofReal_measureReal hfin]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hxmin).mpr ?_)
  rw [mul_comm]
  exact (setIntegral_ge_of_const_le_real hS hfin hge (hint t).integrableOn).trans
    (hT.setIntegral_inter_lt_le_exp_mul hint hnonneg hdrift hA t)

/-- **Multiplicative drift, upper bound.** Let `T` be the first time that `X` drops below
`xmin > 0`. If `X 0 ≥ xmin`, `X` is nonnegative up to `T` and
`δ * X t ≤ X t - μ[X (t + 1) | ℱ t]` before `T` with `δ > 0`, then for every `A ∈ ℱ 0`,
`∫⁻ ω in A, T ω ∂μ ≤ ofReal ((μ.real A + ∫ ω in A, log (X 0 ω / xmin) ∂μ) / δ)`. -/
theorem multiplicativeDrift_upper (hX : Adapted ℱ X) (hint : ∀ t, Integrable (X t) μ)
    (hxmin : 0 < xmin) (hδ : 0 < δ) (hstart : ∀ᵐ ω ∂μ, xmin ≤ X 0 ω)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      (t : ℕ∞) ≤ Function.hittingAfter (X · ω) (Set.Iio xmin) 0 → 0 ≤ X t ω)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < Function.hittingAfter (X · ω) (Set.Iio xmin) 0 →
      δ * X t ω ≤ X t ω - μ[X (t + 1) | ℱ t] ω)
    (hA : MeasurableSet[ℱ 0] A) :
    ∫⁻ ω in A, ENat.toENNReal (Function.hittingAfter (X · ω) (Set.Iio xmin) 0) ∂μ ≤
      ENNReal.ofReal ((μ.real A + ∫ ω in A, Real.log (X 0 ω / xmin) ∂μ) / δ) := by
  -- The start condition and the integrability of `X 0` make the measure finite.
  have : IsFiniteMeasure μ :=
    ⟨(measure_mono_ae (s := Set.univ) (hstart.mono fun _ h _ ↦ h)).trans_lt
      ((hint 0).measure_ge_lt_top hxmin)⟩
  have hG (t : ℕ) := integrable_potential_comp hxmin (hint t)
  have hlog : Integrable (fun ω ↦ Real.log (X 0 ω / xmin)) μ :=
    ((hG 0).sub (integrable_const 1)).congr (hstart.mono fun ω h ↦ by
      simp only [Pi.sub_apply, potential_of_le h, add_sub_cancel_left])
  have hT := hX.isStoppingTime_hittingAfter (s := Set.Iio xmin) (n := 0) measurableSet_Iio
  refine (hT.additiveDrift_upper (X := fun t ω ↦ potential xmin (X t ω)) hG hδ
    (fun t ↦ (hnonneg t).mono fun ω h hle ↦ potential_nonneg hxmin (h hle))
    (fun t ↦ condExp_potential_le (hX t) (hint t) (hint (t + 1)) hxmin (hdrift t)) hA).trans_eq ?_
  rw [setIntegral_congr_ae (ℱ.le 0 _ hA) (hstart.mono fun ω h _ ↦ potential_of_le h),
    integral_add (integrable_const 1) hlog.integrableOn, setIntegral_const, smul_eq_mul, mul_one]

/-- The deterministic process `8, 4, 2, 1, 1/2, ...` has multiplicative drift `1/2`, so with
`xmin = 1` the mean of its hitting time is at most `(1 + log 8) / (1/2)`. -/
example [IsProbabilityMeasure μ] :
    ∫⁻ ω in Set.univ, ENat.toENNReal
        (Function.hittingAfter (fun t ↦ (8 : ℝ) * (1 / 2) ^ t) (Set.Iio 1) 0) ∂μ ≤
      ENNReal.ofReal ((μ.real Set.univ + ∫ _ in Set.univ, Real.log (8 / 1) ∂μ) / (1 / 2)) := by
  simpa only [pow_zero, mul_one] using Adapted.multiplicativeDrift_upper (ℱ := ℱ)
    (X := fun t _ ↦ (8 : ℝ) * (1 / 2) ^ t) (fun _ ↦ measurable_const)
    (fun _ ↦ integrable_const _) one_pos (by norm_num) (ae_of_all _ fun _ ↦ by norm_num)
    (fun _ ↦ ae_of_all _ fun _ _ ↦ by positivity)
    (fun t ↦ ae_of_all _ fun _ _ ↦ by
      simp only [condExp_const (ℱ.le t)]
      exact le_of_eq (by ring))
    MeasurableSet.univ

/-- For the same process, the tail bound at `t = 3` is `exp (-3/2) * 8`. -/
example [IsProbabilityMeasure μ] :
    μ (Set.univ ∩ {_ω | ((3 : ℕ) : ℕ∞) <
        Function.hittingAfter (fun t ↦ (8 : ℝ) * (1 / 2) ^ t) (Set.Iio 1) 0}) ≤
      ENNReal.ofReal (Real.exp (-(1 / 2) * (3 : ℕ)) * (∫ _ in Set.univ, (8 : ℝ) ∂μ) / 1) := by
  simpa only [pow_zero, mul_one] using Adapted.multiplicativeDrift_tail (ℱ := ℱ)
    (X := fun t _ ↦ (8 : ℝ) * (1 / 2) ^ t) (fun _ ↦ measurable_const)
    (fun _ ↦ integrable_const _) one_pos
    (fun _ ↦ ae_of_all _ fun _ _ ↦ by positivity)
    (fun t ↦ ae_of_all _ fun _ _ ↦ by
      simp only [condExp_const (ℱ.le t)]
      exact le_of_eq (by ring))
    MeasurableSet.univ 3

end Adapted

end MeasureTheory
