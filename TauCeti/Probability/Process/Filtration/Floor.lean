/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
public import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.Process.Predictable.StrictPast

/-!
# Discrete filtrations run at constant speed

A filtration `𝒢` indexed by `ℕ`, run at speed `c`, is the filtration `t ↦ 𝒢 ⌊c t⌋` indexed by
`ℝ≥0`. A path `t ↦ S ⌊c t⌋`, with `c > 0`, takes its `j`-th step, from `S j` to `S (j + 1)`, at time
`(j + 1) / c`. For a stopping time `τ` of the filtration run at speed `c` and a constant `δ`,
whether this step is taken during `(τ, τ + δ]` is known at the discrete time `j`
(`MeasureTheory.IsStoppingTime.measurableSet_mem_Ico_floor_mul`). So the increment of the path over
`[τ, τ + δ]` is a sum of steps multiplied by factors known before them, as needed to bound it in
Aldous's tightness criterion.
-/

public section

open Set
open scoped NNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Let `τ` be a stopping time for the filtration `t ↦ 𝒢 ⌊c t⌋`, the discrete filtration `𝒢` run at
speed `c`. The event `⌊c τ⌋ ≤ j < ⌊c (τ + δ)⌋` belongs to `𝒢 j`. If `c > 0`, this is the event that
`(j + 1) / c` is in `(τ, τ + δ]`; if `c = 0`, it is empty. -/
theorem IsStoppingTime.measurableSet_mem_Ico_floor_mul {𝒢 : Filtration ℕ mΩ} {c δ : ℝ≥0}
    {τ : Ω → ℝ≥0} {hmono : Monotone fun t : ℝ≥0 ↦ ⌊c * t⌋₊}
    (hτ : IsStoppingTime (𝒢.comp hmono) fun ω ↦ (τ ω : WithTop ℝ≥0)) (j : ℕ) :
    MeasurableSet[𝒢 j] {ω | j ∈ Finset.Ico ⌊c * τ ω⌋₊ ⌊c * (τ ω + δ)⌋₊} := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  -- The discrete filtration stays below `𝒢 j` strictly before the time `(j + 1) / c`.
  have hlt {a : ℝ≥0} (ha : c * a ≤ j + 1) : MeasurableSet[𝒢 j] {ω | τ ω < a} := by
    have hle : (𝒢.comp hmono).leftMeasurableSpace (fun _ ↦ (a : WithTop ℝ≥0)) ≤ 𝒢 j := by
      simp only [Filtration.leftMeasurableSpace_le_iff, Filtration.comp_apply,
        Filtration.measurableSet_comp_iff, WithTop.coe_lt_coe]
      refine ⟨𝒢.mono (by simp), fun t A hA ↦ ?_⟩
      rcases lt_or_ge t a with ht | ht
      · have hfloor : ⌊c * t⌋₊ ≤ j := Nat.lt_succ_iff.1 <| (Nat.floor_lt' j.succ_ne_zero).2 <| by
          simpa using ((mul_lt_mul_iff_right₀ hc).2 ht).trans_le ha
        simpa [ht] using 𝒢.mono hfloor _ hA
      · simp [ht.not_gt]
    simpa only [WithTop.coe_lt_coe] using
      hle _ (hτ.measurableSet_leftMeasurableSpace_lt fun _ ↦ (a : WithTop ℝ≥0))
  have hset : {ω | j ∈ Finset.Ico ⌊c * τ ω⌋₊ ⌊c * (τ ω + δ)⌋₊} =
      {ω | τ ω < (j + 1) / c} \ {ω | τ ω < (j + 1) / c - δ} := by
    ext ω
    have h1 : ⌊c * τ ω⌋₊ ≤ j ↔ τ ω < (j + 1) / c := by
      rw [← Nat.lt_succ_iff, Nat.floor_lt' j.succ_ne_zero, lt_div_iff₀' hc, Nat.cast_succ]
    have h2 : j < ⌊c * (τ ω + δ)⌋₊ ↔ ¬ τ ω < (j + 1) / c - δ := by
      rw [← Nat.succ_le_iff, Nat.le_floor_iff' j.succ_ne_zero, not_lt, tsub_le_iff_right,
        div_le_iff₀' hc, Nat.cast_succ]
    simp only [mem_ofPred_eq, Finset.mem_Ico, Set.mem_sdiff, h1, h2]
  rw [hset]
  have hle : c * ((j + 1) / c) ≤ j + 1 := (mul_div_cancel₀ _ hc.ne').le
  exact (hlt hle).diff (hlt ((mul_right_mono tsub_le_self).trans hle))

end MeasureTheory
