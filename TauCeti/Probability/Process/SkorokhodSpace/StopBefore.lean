/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Topology.Order.LeftRightLim

/-!
# Càdlàg paths stopped strictly before a time

The path `x` stopped strictly before `τ ∈ [0, ∞]` is `x` on `[0, τ)`, and is frozen at the left
limit `x (τ-)` from `τ` on. It forgets the jump of `x` at `τ`, while the path
`TauCeti.Cadlag.stop t x` stopped at a finite time `t`, which is frozen at `x t`, keeps it. For
`τ = t` the two agree exactly when `x` does not jump at `t`. For `τ = 0` the left limit is `x 0`, so
that the stopped path is constant. For finite `t` the path is `TauCeti.Cadlag.freeze t x`, which is
bundled with its continuity at `t`; here `τ` may be infinite, as the time at which a path first does
something may be.

As a function of `τ` and `x` the stopped path is Borel. If a random path `X` is adapted to a
filtration, then the process `(t, ω) ↦ stopBefore t (X ω)`, with values in the Skorokhod space, is
predictable: its value at time `t` only depends on `X 0` and on the path strictly before `t`. This
makes every Borel function of the time and of the stopped path a predictable integrand, for instance
in the compensation formula for the jumps of `X`.

## Main definitions

* `TauCeti.Cadlag.stopBefore τ x`: the path `x` stopped strictly before `τ`.

## Main results

* `TauCeti.Cadlag.stopBefore_coe`: comparison with `TauCeti.Cadlag.freeze` for finite times.
* `TauCeti.Cadlag.stopBefore_congr`: the stopped path only depends on `x 0` and on `x` on `[0, τ)`.
* `TauCeti.Cadlag.leftLim_stopBefore`: the left limits of the stopped path.
* `TauCeti.Cadlag.stopBefore_stopBefore`: stopping strictly before two times.
* `TauCeti.Cadlag.stopBefore_coe_eq_stop_iff`: comparison with the path stopped at a time.
* `TauCeti.Cadlag.measurable_stopBefore₂`: joint measurability in the time and the path.
* `MeasureTheory.Adapted.measurable_stopBefore_predictable`: the path of an adapted process strictly
  before the current time is predictable.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*}

section Path

variable [TopologicalSpace E] {τ : ℝ≥0∞} {s t : ℝ≥0}

/-- The path `x` on `[0, τ)`, frozen at `x (τ-)` from `τ` on, is càdlàg. -/
private theorem isCadlag_stopBefore (τ : ℝ≥0∞) (x : Cadlag E) :
    IsCadlag fun s : ℝ≥0 ↦ if (s : ℝ≥0∞) < τ then x s else leftLim x τ.toNNReal := by
  cases τ with
  | top => simpa using x.isCadlag
  | coe t =>
    convert (concat t x (const (leftLim x t))).isCadlag using 2 with s
    simp [concat_apply]

/-- The path `x` **stopped strictly before** `τ`: it is `x` on `[0, τ)`, and frozen at the left
limit `x (τ-)` from `τ` on. For `τ = ∞` it is `x`, and for `τ = 0` it is constant at `x 0`. -/
noncomputable def stopBefore (τ : ℝ≥0∞) (x : Cadlag E) : Cadlag E :=
  ⟨fun s ↦ if (s : ℝ≥0∞) < τ then x s else leftLim x τ.toNNReal, isCadlag_stopBefore τ x⟩

/-- The values of the path stopped strictly before `τ`: `x s` for `s < τ`, and `x (τ-)` from `τ`
on. -/
theorem stopBefore_apply (τ : ℝ≥0∞) (x : Cadlag E) (s : ℝ≥0) :
    stopBefore τ x s = if (s : ℝ≥0∞) < τ then x s else leftLim x τ.toNNReal :=
  (rfl)

/-- For a finite time `t`, the path stopped strictly before `t` is the path `freeze t x`. -/
theorem stopBefore_coe (t : ℝ≥0) (x : Cadlag E) : stopBefore t x = freeze t x := by
  ext s
  simp [stopBefore_apply, concat_apply]

/-- Stopping strictly before `τ` does not change the initial value, also for `τ = 0`. -/
@[simp]
theorem stopBefore_apply_zero (τ : ℝ≥0∞) (x : Cadlag E) : stopBefore τ x 0 = x 0 := by
  rcases eq_zero_or_pos τ with rfl | hτ
  · simp [stopBefore_apply, leftLim_eq_of_isBot (f := x) isBot_zero]
  · simp [stopBefore_apply, hτ]

/-- Before `τ`, the path stopped strictly before `τ` is the path itself. -/
@[simp]
theorem stopBefore_apply_of_lt (x : Cadlag E) (h : (s : ℝ≥0∞) < τ) : stopBefore τ x s = x s := by
  rw [stopBefore_apply, ite_eq_left h]

/-- From `τ` on, the path stopped strictly before `τ` is frozen at the left limit `x (τ-)`. -/
@[simp]
theorem stopBefore_apply_of_le (x : Cadlag E) (h : τ ≤ s) :
    stopBefore τ x s = leftLim x τ.toNNReal := by
  rw [stopBefore_apply, ite_eq_right h.not_gt]

/-- Stopping strictly before the time `∞` does nothing. -/
@[simp]
theorem stopBefore_top (x : Cadlag E) : stopBefore ∞ x = x := by
  ext s
  simp

/-- Stopped strictly before the time `0`, a path is constant at its initial value. -/
@[simp]
theorem stopBefore_zero (x : Cadlag E) : stopBefore 0 x = const (x 0) := by
  ext s
  simp [leftLim_eq_of_isBot (f := x) isBot_zero]

/-- Stopping a constant path strictly before a time leaves it unchanged. -/
@[simp]
theorem stopBefore_const [T2Space E] (τ : ℝ≥0∞) (e : E) : stopBefore τ (const e) = const e := by
  ext s
  simp [stopBefore_apply, continuousWithinAt_const.leftLim_eq]

/-- The path stopped strictly before `τ` only depends on the initial value of the path and on its
values on `[0, τ)`. So for `τ > 0` it does not depend on the value at `τ`. -/
theorem stopBefore_congr {x y : Cadlag E} (h0 : x 0 = y 0)
    (h : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → x s = y s) : stopBefore τ x = stopBefore τ y := by
  ext s
  rcases lt_or_ge (s : ℝ≥0∞) τ with hs | hs
  · simp [hs, h s hs]
  lift τ to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hs
  simp only [stopBefore_apply_of_le _ hs, ENNReal.toNNReal_coe]
  rcases eq_zero_or_pos τ with rfl | hτ
  · simpa only [leftLim_eq_of_isBot isBot_zero] using h0
  · have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
    exact leftLim_congr_of_lt (x.isCadlag.tendsto_nhdsLT τ) fun u hu ↦
      h u (ENNReal.coe_lt_coe.2 hu)

/-- The left limits of the path stopped strictly before `τ` are those of the path up to `τ`, and
`x (τ-)` after. In particular the stopped path does not jump at `τ`. -/
@[simp]
theorem leftLim_stopBefore [T2Space E] (τ : ℝ≥0∞) (x : Cadlag E) (s : ℝ≥0) :
    leftLim (stopBefore τ x) s = leftLim x (min (s : ℝ≥0∞) τ).toNNReal := by
  rcases le_or_gt (s : ℝ≥0∞) τ with hs | hs
  · rw [min_eq_left hs, ENNReal.toNNReal_coe]
    rcases eq_zero_or_pos s with rfl | hs0
    · simp only [leftLim_eq_of_isBot isBot_zero, stopBefore_apply_zero]
    · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
      exact leftLim_congr_of_lt ((stopBefore τ x).isCadlag.tendsto_nhdsLT s) fun u hu ↦
        stopBefore_apply_of_lt x ((ENNReal.coe_lt_coe.2 hu).trans_le hs)
  · -- The stopped path is constant near the times `s > τ`.
    have hev : (stopBefore τ x : ℝ≥0 → E) =ᶠ[𝓝 s] fun _ ↦ leftLim x τ.toNNReal := by
      filter_upwards [(ENNReal.continuous_coe.isOpen_preimage _ isOpen_Ioi).mem_nhds hs] with u hu
      exact stopBefore_apply_of_le x (mem_Ioi.1 hu).le
    rw [min_eq_right hs.le, (continuousAt_const.congr hev.symm).continuousWithinAt.leftLim_eq,
      stopBefore_apply_of_le x hs.le]

/-- The left limits of the path stopped strictly before a finite time `t`. As a `simp` lemma it has
priority over `leftLim_stopBefore`, whose right side has a coercion to `[0, ∞]` in this case. -/
@[simp high]
theorem leftLim_stopBefore_coe [T2Space E] (t : ℝ≥0) (x : Cadlag E) (s : ℝ≥0) :
    leftLim (stopBefore t x) s = leftLim x (min s t) := by
  rw [leftLim_stopBefore, ← ENNReal.coe_min, ENNReal.toNNReal_coe]

/-- Stopping strictly before two times is stopping strictly before the earlier one. -/
@[simp]
theorem stopBefore_stopBefore [T2Space E] (σ τ : ℝ≥0∞) (x : Cadlag E) :
    stopBefore σ (stopBefore τ x) = stopBefore (min σ τ) x := by
  ext s
  rcases lt_or_ge (s : ℝ≥0∞) σ with hσ | hσ
  · rcases lt_or_ge (s : ℝ≥0∞) τ with hτ | hτ
    · simp [hσ, hτ]
    · simp [hσ, hτ, min_eq_right (hτ.trans hσ.le)]
  · have h := ne_top_of_le_ne_top ENNReal.coe_ne_top hσ
    simp [hσ, min_le_of_left_le hσ, ENNReal.coe_toNNReal h]

/-- Stopping strictly before a finite time `t` agrees with stopping at `t` exactly when the path
does not jump at `t`. -/
theorem stopBefore_coe_eq_stop_iff {x : Cadlag E} :
    stopBefore t x = stop t x ↔ leftLim x t = x t := by
  refine ⟨fun h ↦ by simpa using congr($h t), fun h ↦ ?_⟩
  ext s
  rcases lt_or_ge s t with hs | hs
  · simp [hs, hs.le]
  · simp [hs, h]

end Path

section Measurable

variable [PseudoEMetricSpace E] [SecondCountableTopology E]

/-- **Stopping strictly before a time is Borel**, jointly in the time and the path. -/
theorem measurable_stopBefore₂ : Measurable fun p : ℝ≥0∞ × Cadlag E ↦ stopBefore p.1 p.2 := by
  borelize E
  refine measurable_iff_eval.2 fun s ↦ ?_
  simp only [stopBefore_apply]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((measurable_eval s).comp measurable_snd)
    (measurable_leftLim₂.comp (measurable_snd.prodMk measurable_fst.ennreal_toNNReal))

/-- Stopping strictly before a fixed time is Borel. -/
@[fun_prop]
theorem measurable_stopBefore (τ : ℝ≥0∞) : Measurable (stopBefore (E := E) τ) :=
  measurable_stopBefore₂.comp measurable_prodMk_left

/-- **The path strictly before the current time is predictable.** If `X` is a random càdlàg path
adapted to a filtration `𝓕`, then `(t, ω) ↦ stopBefore t (X ω)` is measurable from the predictable
σ-algebra of `𝓕` to the Skorokhod space. So every Borel function of the time and of the path
stopped strictly before it is a predictable process. -/
theorem _root_.MeasureTheory.Adapted.measurable_stopBefore_predictable [MeasurableSpace E]
    [BorelSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {X : Ω → Cadlag E}
    (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ stopBefore (p.1 : ℝ≥0∞) (X p.2) := by
  refine (@measurable_iff_eval _ _ _ _ _ _ 𝓕.predictable _).2 fun s ↦ ?_
  have hleft : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ leftLim (X p.2) p.1 := by
    simpa only [uncurry_def, leftLimProcess_of_not_covBy fun _ ↦ not_covBy_of_denselyOrdered] using
      (hX.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
        fun ω ↦ (X ω).isCadlag).measurable
  intro B hB
  have hset : (fun p : ℝ≥0 × Ω ↦ stopBefore (p.1 : ℝ≥0∞) (X p.2) s) ⁻¹' B =
      Ioi s ×ˢ ((fun ω ↦ X ω s) ⁻¹' B) ∪
        ((Ioi s ×ˢ univ)ᶜ ∩ (fun p : ℝ≥0 × Ω ↦ leftLim (X p.2) p.1) ⁻¹' B) := by
    ext ⟨t, ω⟩
    rcases lt_or_ge s t with h | h
    · simp [h]
    · simp [h, h.not_gt]
  rw [hset]
  exact (measurableSet_predictable_Ioi_prod (hX s hB)).union
    ((measurableSet_predictable_Ioi_prod .univ).compl.inter (hleft hB))

end Measurable

end TauCeti.Cadlag
