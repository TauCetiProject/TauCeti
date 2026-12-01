/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Basic
public import Mathlib.MeasureTheory.Group.Action

/-!
# Weak mixing under time rescaling

Let `ℝ` act measurably on `X`, preserving a measure `μ`, and let `c ≠ 0`. Running the action at
speed `c`, `t ↦ (ct) +ᵥ x`, does not change weak mixing
(`MeasureTheory.Measure.isWeaklyMixing_iff_tendsto_average_mul`): for all measurable `A`, `B`,
the Cesàro means of `|μ(((ct) +ᵥ ·)⁻¹' A ∩ B) − μ(A)μ(B)|` tend to `0` exactly when the action is
weakly mixing. As a statement about actions: the action `AddAction.compHom X (AddMonoidHom.mulLeft
c)` obtained by rescaling time is weakly mixing exactly when the original one is
(`MeasureTheory.Measure.isWeaklyMixing_compHom_mulLeft_iff`).

For `c > 0` the substitution `s = ct` turns the average over `[0, T]` into the average over
`[0, cT]`. For `c < 0` it turns it into an average over negative times, and invariance of `μ`
exchanges the roles of `A` and `B`: `μ(((−s) +ᵥ ·)⁻¹' A ∩ B) = μ((s +ᵥ ·)⁻¹' B ∩ A)`.
-/

public section

open Filter MeasureTheory Set Topology

namespace MeasureTheory.Measure

/-- Rescaling time by `c > 0` preserves Cesàro limits `0`. -/
private theorem tendsto_average_comp_mul {h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (H : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, h t) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, h (c * t)) atTop (𝓝 0) := by
  refine (H.comp (tendsto_id.const_mul_atTop hc)).congr fun T => ?_
  simp only [Function.comp_apply, id, intervalIntegral.integral_comp_mul_left (f := h) hc.ne',
    mul_zero, smul_eq_mul, mul_inv]
  ring

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd ℝ X] {μ : Measure X}
  [VAddInvariantMeasure ℝ X μ]

/-- Invariance of `μ` turns the residual of `(A, B)` at time `−s` into that of `(B, A)` at
time `s`. -/
private theorem measureReal_preimage_neg_vadd_inter (s : ℝ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real ((fun x => -s +ᵥ x) ⁻¹' A ∩ B) = μ.real ((fun x => s +ᵥ x) ⁻¹' B ∩ A) := by
  have hm : MeasurableSet ((fun x => -s +ᵥ x) ⁻¹' A ∩ B) :=
    (hA.preimage (measurable_const_vadd _)).inter hB
  rw [← (measurePreserving_vadd s μ).measureReal_preimage hm.nullMeasurableSet, preimage_inter,
    inter_comm]
  congr 2
  ext x
  simp [vadd_vadd]

/-- The residual of `(A, B)` at time `−s` is that of `(B, A)` at time `s`. -/
private theorem residual_neg (s : ℝ) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    |μ.real ((fun x => -s +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B| =
      |μ.real ((fun x => s +ᵥ x) ⁻¹' B ∩ A) - μ.real B * μ.real A| := by
  rw [measureReal_preimage_neg_vadd_inter s hA hB, mul_comm]

/-- Weak mixing gives the rescaled averages for every `c ≠ 0`. -/
private theorem IsWeaklyMixing.tendsto_average_mul (h : IsWeaklyMixing μ) {c : ℝ} (hc : c ≠ 0)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        |μ.real ((fun x => (c * t) +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B|) atTop (𝓝 0) := by
  rcases hc.lt_or_gt with hc | hc
  · have := tendsto_average_comp_mul (neg_pos.2 hc) (isWeaklyMixing_def.1 h B A hB hA)
    refine this.congr fun T => ?_
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← residual_neg _ hA hB, neg_mul, neg_neg]
  · exact tendsto_average_comp_mul hc (isWeaklyMixing_def.1 h A B hA hB)

/-- **Weak mixing under time rescaling.** For a measurable action of `ℝ` preserving `μ` and
`c ≠ 0`, the action is weakly mixing exactly when, for all measurable sets `A` and `B`, the time
averages `T⁻¹ ∫₀ᵀ |μ(((ct) +ᵥ ·)⁻¹' A ∩ B) − μ(A)μ(B)| dt` of the action run at speed `c` tend
to `0`. -/
theorem isWeaklyMixing_iff_tendsto_average_mul {c : ℝ} (hc : c ≠ 0) :
    IsWeaklyMixing μ ↔ ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        |μ.real ((fun x => (c * t) +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B|) atTop (𝓝 0) := by
  refine ⟨fun h A B hA hB => h.tendsto_average_mul hc hA hB, fun h => ?_⟩
  refine isWeaklyMixing_def.2 fun A B hA hB => ?_
  -- the averages at speed `|c|` tend to `0`
  have habs : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
      |μ.real ((fun x => (|c| * t) +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B|) atTop (𝓝 0) := by
    rcases hc.lt_or_gt with hc' | hc'
    · refine (h B A hB hA).congr fun T => ?_
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [abs_of_neg hc', ← residual_neg _ hA hB, neg_mul]
    · simpa only [abs_of_pos hc'] using h A B hA hB
  have := tendsto_average_comp_mul (inv_pos.2 (abs_pos.2 hc)) habs
  refine this.congr fun T => ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [mul_inv_cancel_left₀ (abs_ne_zero.2 hc)]

/-- **Weak mixing under time rescaling**, for actions: for `c ≠ 0`, the action
`t +ᵥ x = (ct) +ᵥ x` obtained by rescaling time (`AddAction.compHom X (AddMonoidHom.mulLeft c)`)
is weakly mixing exactly when the original action is. -/
theorem isWeaklyMixing_compHom_mulLeft_iff {c : ℝ} (hc : c ≠ 0) :
    @IsWeaklyMixing X _ (AddAction.compHom X (AddMonoidHom.mulLeft c)) μ ↔ IsWeaklyMixing μ :=
  (@isWeaklyMixing_def X _ (AddAction.compHom X (AddMonoidHom.mulLeft c)) μ).trans
    (isWeaklyMixing_iff_tendsto_average_mul hc).symm

end MeasureTheory.Measure
