/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Dynamics.BirkhoffSum.Basic

/-!
# Companion lemmas for the maximal ergodic operator

Complements `Mathlib.Dynamics.BirkhoffSum.Maximal` with a weak-type inequality for
`birkhoffAverageSup T (‖f ·‖)` over a measure-preserving endomorphism of an arbitrary measure space,
and with the almost-everywhere finiteness of this function when `fun y ↦ ‖f y‖` is integrable.

## Main results

* `MeasureTheory.MeasurePreserving.ofReal_mul_measure_lt_birkhoffAverageSup_norm_le` — the weak-type
  inequality. Mathlib's `mul_measureReal_lt_birkhoffAverageSup_le_norm` is the case of a finite
  measure.
* `MeasureTheory.MeasurePreserving.ae_birkhoffAverageSup_norm_lt_top` — almost-everywhere
  finiteness of `birkhoffAverageSup T (‖f ·‖)` when `fun y ↦ ‖f y‖` is integrable.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.MeasurePreserving

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddGroup E] {μ : Measure Ω} {T : Ω → Ω}

/-- **Weak-type inequality for the maximal ergodic operator**, on an arbitrary measure space: for a
measure-preserving `T` and an observable `f` whose pointwise norm is integrable, the set where some
Birkhoff average of `‖f‖` exceeds `a > 0` has measure at most `a⁻¹ ∫ ‖f‖`. For `a ≤ 0` the
inequality is trivial. -/
theorem ofReal_mul_measure_lt_birkhoffAverageSup_norm_le (hT : MeasurePreserving T μ μ) {f : Ω → E}
    (hf : Integrable (fun y ↦ ‖f y‖) μ) (a : ℝ) :
    ENNReal.ofReal a * μ {x | a < birkhoffAverageSup T (fun y ↦ ‖f y‖) x} ≤
      ENNReal.ofReal (∫ y, ‖f y‖ ∂μ) := by
  rcases le_or_gt a 0 with ha | ha
  · simp [ENNReal.ofReal_of_nonpos ha]
  let g : Ω → ℝ := fun y ↦ ‖f y‖
  let B : ℕ → Set Ω := fun k ↦ {x | a < birkhoffAverage ℝ T g k x}
  have hset : {x | (a : EReal) < birkhoffAverageSup T g x} = ⋃ k, B k := by
    ext x
    simp [B, birkhoffAverageSup, lt_iSup_iff]
  rw [hset, measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  -- This generalizes the localization in the original SharedVisits indicator proofs
  -- measure_maximalMissSet_inter_le and measure_maximalMissSet_le_of_measurable.
  -- The set `S` where one of the first averages exceeds `a` has finite measure, so that the
  -- maximal ergodic theorem applies to the integrable function `g - a 1_S`.
  let S : Set Ω := Set.accumulate B n
  have hfin (k : ℕ) : μ (B k) < ∞ := (integrable_birkhoffAverage hT hf).measure_gt_lt_top ha
  have hS : NullMeasurableSet S μ :=
    .biUnion (to_countable _) fun k _ ↦ nullMeasurableSet_lt aemeasurable_const
      (integrable_birkhoffAverage hT hf).aemeasurable
  have hSfin : μ S ≠ ∞ := (measure_biUnion_lt_top (finite_Iic n) fun k _ ↦ hfin k).ne
  have hind : Integrable (S.indicator fun _ ↦ a) μ :=
    (integrableOn_const hSfin).integrable_indicator₀ hS
  let P : Set Ω := {x | 0 < birkhoffSumSup T (g - S.indicator fun _ ↦ a) x}
  have hSP : S ⊆ P := by
    intro x hx
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hx
    have hsum : 0 < birkhoffSum T (g - fun _ ↦ a) k x :=
      (lt_birkhoffAverage_iff_lt_birkhoffSum ha.le).1 hk
    refine (EReal.coe_pos.2 (hsum.trans_le ?_)).trans_le (le_iSup (fun k ↦
      ((birkhoffSum T (g - S.indicator fun _ ↦ a) k x : ℝ) : EReal)) k)
    refine TauCeti.birkhoffSum_mono (fun y ↦ ?_) k x
    exact sub_le_sub_left (indicator_le_self' (fun _ _ ↦ ha.le) y) _
  have hmax : 0 ≤ ∫ x in P, (g - S.indicator fun _ ↦ a) x ∂μ :=
    setIntegral_birkhoffSumSup_nonneg μ hT (hf.sub hind)
  have hSP' : NullMeasurableSet S (μ.restrict P) := hS.mono Measure.restrict_le_self
  have hPS : ∫ x in P, S.indicator (fun _ ↦ a) x ∂μ = a * μ.real S := by
    rw [integral_indicator₀ hSP', Measure.restrict_restrict₀ hSP',
      inter_eq_self_of_subset_left hSP, setIntegral_const, smul_eq_mul, mul_comm]
  simp only [Pi.sub_apply] at hmax
  rw [integral_sub hf.integrableOn hind.integrableOn, hPS, sub_nonneg] at hmax
  rw [← ofReal_measureReal hSfin, ← ENNReal.ofReal_mul ha.le]
  exact ENNReal.ofReal_le_ofReal (hmax.trans
    (setIntegral_le_integral hf (ae_of_all _ fun x ↦ norm_nonneg _)))

/-- For a measure-preserving endomorphism of a measure space and an observable whose pointwise norm
is integrable, the maximal ergodic function `birkhoffAverageSup T (‖f ·‖)` is almost everywhere
finite. -/
theorem ae_birkhoffAverageSup_norm_lt_top (hT : MeasurePreserving T μ μ) {f : Ω → E}
    (hf : Integrable (fun y ↦ ‖f y‖) μ) :
    ∀ᵐ x ∂μ, birkhoffAverageSup T (fun y ↦ ‖f y‖) x < ⊤ := by
  rw [ae_iff]
  have hlim := ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top
    (.inr (ENNReal.ofReal_ne_top (r := ∫ y, ‖f y‖ ∂μ)))
  rw [ENNReal.div_top] at hlim
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ENNReal.le_div_iff_mul_le (by simp [hn.ne']) (by simp), mul_comm, ← ENNReal.ofReal_natCast]
  refine le_trans ?_ (hT.ofReal_mul_measure_lt_birkhoffAverageSup_norm_le hf n)
  gcongr with x
  intro hx
  rw [top_le_iff.1 (not_lt.1 hx)]
  exact EReal.coe_lt_top (n : ℝ)

end MeasureTheory.MeasurePreserving
