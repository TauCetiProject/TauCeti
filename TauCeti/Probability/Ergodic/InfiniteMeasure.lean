/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import TauCeti.Dynamics.BirkhoffSum.Limsup
import TauCeti.Dynamics.BirkhoffSum.Maximal
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Birkhoff averages over an arbitrary measure

Let `T` preserve a measure `μ`, finite or not, and let `f` be integrable. Outside a countable union
of invariant sets of finite measure the Birkhoff averages of `‖f‖` tend to `0`
(`MeasureTheory.MeasurePreserving.exists_monotone_invariant_tendsto_birkhoffAverage_norm`). So
Birkhoff's theorem on finite measure spaces controls the averages almost everywhere.

As a consequence, for integrable `f ≥ 0` the upper limit of the Birkhoff averages of `f` has
integral at most `∫ f`
(`MeasureTheory.MeasurePreserving.lintegral_toENNReal_limsup_birkhoffAverage_le`). Equality holds
when the measure is σ-finite on the invariant σ-algebra, by Birkhoff's theorem
(`MeasureTheory.MeasurePreserving.lintegral_toENNReal_limsup_birkhoffAverage_eq`). For an infinite
measure it may be strict: for the translation by one on `ℤ` with the counting measure the averages
tend to `0`.

The invariant sets are those where the upper limit of the averages of `‖f‖` exceeds a positive
level. They have finite measure by the weak-type maximal inequality
`MeasureTheory.MeasurePreserving.ofReal_mul_measure_lt_birkhoffAverageSup_norm_le`.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {f : Ω → ℝ}

/-- Suppose `T` preserves `μ` and `μ` is σ-finite on the invariant σ-algebra. For integrable,
almost everywhere nonnegative `f`, the upper limit of its Birkhoff averages has the same integral
as `f`. -/
theorem lintegral_toENNReal_limsup_birkhoffAverage_eq
    [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))]
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) :
    ∫⁻ x, (limsup (fun n ↦ ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop).toENNReal ∂μ =
      ENNReal.ofReal (∫ x, f x ∂μ) := by
  have hae : ∀ᵐ x ∂μ, (limsup (fun n ↦ ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop).toENNReal =
      ENNReal.ofReal (μ[f | MeasurableSpace.invariants T] x) := by
    filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf] with x hx
    rw [(EReal.tendsto_coe.2 hx).limsup_eq, EReal.real_coe_toENNReal]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal integrable_condExp
    (condExp_nonneg hf₀), integral_condExp (MeasurableSpace.invariants_le T)]

/-- **Exhaustion by invariant sets of finite measure.** Let `T` preserve an arbitrary measure and
let `‖f‖` be integrable. There are invariant null-measurable sets `E 0 ⊆ E 1 ⊆ ⋯` of finite measure
such that the Birkhoff averages of `‖f‖` tend to `0` at every point outside their union. -/
theorem exists_monotone_invariant_tendsto_birkhoffAverage_norm {F : Type*}
    [SeminormedAddGroup F] {f : Ω → F} (hT : MeasurePreserving T μ μ)
    (hf : Integrable (fun y ↦ ‖f y‖) μ) :
    ∃ E : ℕ → Set Ω, Monotone E ∧
      (∀ k, NullMeasurableSet (E k) μ ∧ μ (E k) < ∞ ∧ T ⁻¹' E k = E k) ∧
      ∀ x ∉ ⋃ k, E k, Tendsto (fun n ↦ birkhoffAverage ℝ T (fun y ↦ ‖f y‖) n x) atTop (𝓝 0) := by
  let L : Ω → EReal := fun x ↦
    limsup (fun n ↦ ((birkhoffAverage ℝ T (fun y ↦ ‖f y‖) n x : ℝ) : EReal)) atTop
  have hL : AEMeasurable L μ :=
    .limsup fun n ↦ (integrable_birkhoffAverage hT hf).aemeasurable.coe_real_ereal
  refine ⟨fun k ↦ {x | (((k : ℝ) + 1)⁻¹ : ℝ) < L x},
    fun j k hjk x hx ↦ (EReal.coe_le_coe_iff.2 (by gcongr)).trans_lt hx,
    fun k ↦ ⟨nullMeasurableSet_lt aemeasurable_const hL, ?_, ?_⟩, fun x hx ↦ ?_⟩
  · have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hsup (x : Ω) : L x ≤ birkhoffAverageSup T (fun y ↦ ‖f y‖) x := limsup_le_iSup
    refine (measure_mono fun x hx ↦ lt_of_lt_of_le hx (hsup x)).trans_lt
      (ENNReal.lt_top_of_mul_ne_top_right
        ((hT.ofReal_mul_measure_lt_birkhoffAverageSup_norm_le hf _).trans_lt
          ENNReal.ofReal_lt_top).ne (ENNReal.ofReal_pos.2 hpos).ne')
  · ext x
    simp only [L, mem_preimage, mem_ofPred_eq,
      TauCeti.limsup_birkhoffAverage_apply_eq_limsup_birkhoffAverage]
  · have hx : L x ≤ 0 := by
      refine le_of_not_gt fun h ↦ hx ?_
      obtain ⟨c, hc₀, hc⟩ := EReal.exists_between_coe_real h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (EReal.coe_pos.1 hc₀)
      exact mem_iUnion.2 ⟨k, (EReal.coe_lt_coe_iff.2 (by simpa using hk)).trans hc⟩
    refine EReal.tendsto_coe.1 (tendsto_of_le_liminf_of_limsup_le ?_ hx)
    refine le_liminf_of_le (by isBoundedDefault) (.of_forall fun n ↦ EReal.coe_nonneg.2 ?_)
    simp only [birkhoffAverage, birkhoffSum]
    positivity

/-- For a map that preserves an arbitrary measure, the integral of the upper limit of the Birkhoff
averages of an integrable function `f ≥ 0` is at most the integral of `f`. -/
theorem lintegral_toENNReal_limsup_birkhoffAverage_le (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) :
    ∫⁻ x, (limsup (fun n ↦ ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop).toENNReal ∂μ ≤
      ENNReal.ofReal (∫ x, f x ∂μ) := by
  let L : Ω → EReal := fun x ↦ limsup (fun n ↦ ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop
  obtain ⟨E, hmono, hE, h₀⟩ := hT.exists_monotone_invariant_tendsto_birkhoffAverage_norm hf.norm
  -- On each set `E k`, Birkhoff's theorem applies.
  have hle (k : ℕ) : ∫⁻ x in E k, (L x).toENNReal ∂μ ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
    obtain ⟨hEm, hfin, hpre⟩ := hE k
    have : IsFiniteMeasure (μ.restrict (E k)) := isFiniteMeasure_restrict.2 hfin.ne
    have hinv : MeasurePreserving T (μ.restrict (E k)) (μ.restrict (E k)) := by
      simpa only [hpre] using hT.restrict_preimage₀ hEm
    rw [hinv.lintegral_toENNReal_limsup_birkhoffAverage_eq hf.integrableOn (ae_restrict_of_ae hf₀)]
    exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral hf hf₀)
  have hsupp : (Function.support fun x ↦ (L x).toENNReal) ⊆ ⋃ k, E k := by
    refine fun x hx ↦ by_contra fun hxE ↦ hx (EReal.toENNReal_of_nonpos ?_)
    refine le_of_le_of_eq (limsup_le_limsup (.of_forall fun n ↦ EReal.coe_le_coe_iff.2 ?_))
      (EReal.tendsto_coe.2 (h₀ x hxE)).limsup_eq
    simp only [birkhoffAverage, birkhoffSum]
    gcongr
    exact Real.le_norm_self _
  rw [← setLIntegral_eq_of_support_subset hsupp,
    setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le hle

end MeasureTheory.MeasurePreserving
