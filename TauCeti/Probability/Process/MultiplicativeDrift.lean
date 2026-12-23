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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.SuccPred.ENat
import TauCeti.Probability.Process.VariableDrift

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

The upper bound specializes `MeasureTheory.Adapted.variableDrift_upper` to `h x = δ * x`.
Integrating the reciprocal drift from `xmin` to `y ≥ xmin` gives `log (y / xmin) / δ`.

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
  refine (hX.variableDrift_upper (h := fun x ↦ δ * x) hint hxmin Set.ordConnected_univ
    (Set.mem_univ _) ((monotone_mul_left_of_nonneg hδ.le).monotoneOn _) (mul_pos hδ hxmin)
    hstart hnonneg (fun _ ↦ ae_of_all _ fun _ _ ↦ Set.mem_univ _) hdrift hA).trans_eq ?_
  have hlog : ∀ᵐ ω ∂μ, (∫ z in xmin..X 0 ω, (δ * z)⁻¹) = δ⁻¹ * Real.log (X 0 ω / xmin) := by
    filter_upwards [hstart] with ω hx
    simp only [mul_inv, intervalIntegral.integral_const_mul, integral_inv_of_pos hxmin
      (hxmin.trans_le hx)]
  rw [setIntegral_congr_ae (ℱ.le 0 _ hA) (hlog.mono fun _ h _ ↦ h), integral_const_mul,
    div_mul_cancel_right₀ hxmin.ne', ← mul_add, inv_mul_eq_div]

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
