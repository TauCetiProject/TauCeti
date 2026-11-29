/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-!
# Strict positivity and boundedness of conditional expectations

For a nonnegative integrable real random variable, its conditional expectation is
strictly positive almost everywhere on the event where the variable is strictly positive.
This applies to terminal densities, including conditioning at a bounded stopping time.

An almost everywhere bound `‖f‖ ≤ R` passes to the conditional expectation `μ[f | m]` also when
the target is not complete (`MeasureTheory.ae_norm_condExp_le_of_ae_norm_le`), because the `L¹`
conditional expectation into an incomplete space is `0`
(`MeasureTheory.condExpL1_eq_zero_of_not_completeSpace`).

The conditional expectation `μ[f | m]` of an essentially bounded function is integrable against
every finite measure `ρ` on `m` with `ρ ≪ μ.trim hm`
(`MeasureTheory.Measure.AbsolutelyContinuous.integrable_condExp_of_ae_norm_le`); in particular so
is the conditional expectation of the indicator of any set
(`MeasureTheory.Measure.AbsolutelyContinuous.integrable_condExp_indicator`). These statements use
Mathlib's convention that `μ[f | m]` is `0` when `f` is not `μ`-integrable or `μ.trim hm` is not
σ-finite, and then they hold trivially.
-/

public section

open Filter Set

namespace MeasureTheory

/-- The conditional expectation of a nonnegative integrable real random variable
is strictly positive almost everywhere on the event where the variable is strictly positive. -/
theorem Integrable.ae_pos_imp_condExp_pos {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf₀ : 0 ≤ᵐ[μ] f) : ∀ᵐ ω ∂μ, 0 < f ω → 0 < μ[f | m] ω := by
  let A := {ω | μ[f | m] ω = 0}
  have hA : MeasurableSet[m] A :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hint : ∫ ω in A, f ω ∂μ = 0 := by
    rw [← setIntegral_condExp hm hf hA]
    exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ hω
  have hz : f =ᵐ[μ.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf₀) hf.integrableOn).mp hint
  filter_upwards [ae_imp_of_ae_restrict hz, condExp_nonneg (m := m) hf₀] with ω hzero hnonneg hpos
  exact lt_of_le_of_ne hnonneg fun heq ↦ hpos.ne' (hzero heq.symm)

/-- The conditional expectation of an integrable strictly positive real random variable
is strictly positive almost everywhere. -/
theorem Integrable.condExp_pos {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hpos : ∀ᵐ ω ∂μ, 0 < f ω) : ∀ᵐ ω ∂μ, 0 < μ[f | m] ω :=
  hpos.mp (hf.ae_pos_imp_condExp_pos hm (hpos.mono fun _ h ↦ h.le))

/-- In an incomplete space the `L¹` conditional expectation `condExpL1` is `0`: either `L¹` is
incomplete, in which case `condExpL1` is `0` by definition, or `L¹` is complete, and then every
integrable function vanishes almost everywhere, since a nonzero element of a complete `L¹` forces
the target to be complete. -/
theorem condExpL1_eq_zero_of_not_completeSpace {S E : Type*} {m m0 : MeasurableSpace S}
    {μ : Measure[m0] S} {hm : m ≤ m0} [SigmaFinite (μ.trim hm)] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : ¬CompleteSpace E) (f : S → E) : condExpL1 hm μ f = 0 := by
  by_cases hL : CompleteSpace (Lp E 1 μ)
  swap
  · simp only [condExpL1, setToFun, hL, ↓reduceDIte]
  by_cases hfi : Integrable f μ
  swap
  · exact condExpL1_undef hfi
  by_cases hf0 : f =ᵐ[μ] 0
  · rw [condExpL1_congr_ae hm hf0, condExpL1_zero]
  have : Nontrivial (Lp E 1 μ) := by
    refine nontrivial_of_ne (hfi.toL1 f) 0 fun h => hf0 ?_
    rw [Lp.ext_iff] at h
    exact (hfi.coeFn_toL1.symm.trans h).trans (Lp.coeFn_zero E 1 μ)
  exact absurd (completeSpace_of_completeSpace_Lp E 1 μ) hE

/-- If `‖f‖` is bounded almost everywhere by `R`, then so is the norm of its conditional
expectation. Unlike Mathlib's `MeasureTheory.ae_bdd_norm_condExp_of_ae_bdd_norm`, the target
need not be complete: for an incomplete target, `μ[f | m]` is either `0`, `f` itself, or almost
everywhere equal to `condExpL1 hm μ f = 0`. -/
theorem ae_norm_condExp_le_of_ae_norm_le {S E : Type*} {m m0 : MeasurableSpace S}
    {μ : Measure[m0] S} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : S → E} {R : ℝ}
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ R) : ∀ᵐ x ∂μ, ‖μ[f | m] x‖ ≤ R := by
  by_cases hE : CompleteSpace E
  · exact ae_bdd_norm_condExp_of_ae_bdd_norm hf
  -- The zero function satisfies the bound, since `R` is `μ`-almost everywhere nonnegative.
  have h0 : ∀ᵐ x ∂μ, ‖(0 : S → E) x‖ ≤ R :=
    hf.mono fun x hx => by simpa using (norm_nonneg _).trans hx
  by_cases hm : m ≤ m0
  swap
  · rwa [condExp_of_not_le hm]
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap
  · rwa [condExp_of_not_sigmaFinite hm hσ]
  by_cases hfi : Integrable f μ
  swap
  · rwa [condExp_of_not_integrable hfi]
  by_cases hfm : StronglyMeasurable[m] f
  · rwa [condExp_of_stronglyMeasurable hm hfm hfi]
  rw [condExp_of_sigmaFinite hm, ite_eq_left hfi, ite_eq_right hfm]
  have hmk := (aestronglyMeasurable_condExpL1 (hm := hm) (μ := μ) (f := f)).ae_eq_mk
  have hz : condExpL1 hm μ f =ᵐ[μ] 0 := by
    rw [condExpL1_eq_zero_of_not_completeSpace hE f]
    exact Lp.coeFn_zero E 1 μ
  filter_upwards [hmk, hz, h0] with x hx hz hx0
  rwa [← hx, hz]

/-- If `ρ` is a finite measure on `m` with `ρ ≪ μ.trim hm`, the conditional expectation
`μ[f | m]` of a function bounded `μ`-almost everywhere is `ρ`-integrable. This uses Mathlib's
convention that `μ[f | m]` is `0` when `f` is not `μ`-integrable or `μ.trim hm` is not σ-finite;
the statement is then trivial. -/
theorem Measure.AbsolutelyContinuous.integrable_condExp_of_ae_norm_le {S E : Type*}
    {m m0 : MeasurableSpace S} {μ : Measure[m0] S} {hm : m ≤ m0} {ρ : Measure[m] S}
    [IsFiniteMeasure ρ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hac : ρ ≪ μ.trim hm) {f : S → E} {R : ℝ} (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ R) :
    Integrable (μ[f | m]) ρ := by
  have hg : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have hR : (fun x => ‖μ[f | m] x‖) ≤ᵐ[μ.trim hm] fun _ => R :=
    StronglyMeasurable.ae_le_trim_of_stronglyMeasurable hm hg.norm stronglyMeasurable_const
      (ae_norm_condExp_le_of_ae_norm_le hf)
  exact Integrable.of_bound hg.aestronglyMeasurable R (hac.ae_le hR)

/-- If `ρ` is a finite measure on `m` with `ρ ≪ μ.trim hm`, the conditional expectation
`μ[𝟙_A | m]` of the indicator of any set `A` is `ρ`-integrable. This uses Mathlib's convention
that `μ[𝟙_A | m]` is `0` when `𝟙_A` is not `μ`-integrable (for instance, when `A` has infinite
measure) or `μ.trim hm` is not σ-finite; the statement is then trivial. -/
theorem Measure.AbsolutelyContinuous.integrable_condExp_indicator {S : Type*}
    {m m0 : MeasurableSpace S} {μ : Measure[m0] S} {hm : m ≤ m0} {ρ : Measure[m] S}
    [IsFiniteMeasure ρ] (hac : ρ ≪ μ.trim hm) (A : Set S) :
    Integrable (μ[A.indicator (1 : S → ℝ) | m]) ρ :=
  hac.integrable_condExp_of_ae_norm_le (R := 1) (ae_of_all _ fun x => by
    by_cases hx : x ∈ A <;> simp [hx])

end MeasureTheory
