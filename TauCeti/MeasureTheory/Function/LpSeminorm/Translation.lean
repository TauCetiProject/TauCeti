/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# `Lᵖ` seminorms and `MemLp` under translation

For a left-invariant measure on a group with measurable multiplication, precomposing with left
translation preserves `eLpNorm` (`MeasureTheory.eLpNorm_mul_left_eq_self`, and additively
`MeasureTheory.eLpNorm_add_left_eq_self`).

On the real line, a function in `Lᵖ` on `[a, b]` translated by `c` is in `Lᵖ` on `[a - c, b - c]`
(`MeasureTheory.MemLp.comp_add_left_restrict_Icc`), the `MemLp` counterpart of
`IntervalIntegrable.comp_add_left`. Likewise a function in `Lᵖ` on `[a, ∞)` translated by `c` is
in `Lᵖ` on `[a - c, ∞)` (`MeasureTheory.MemLp.comp_add_left_restrict_Ici`), so for `c ≥ 0` its
tail `f(c + ·)` is again in `Lᵖ` on `[a, ∞)`
(`MeasureTheory.MemLp.comp_add_left_restrict_Ici_of_nonneg`).
-/

public section

open MeasureTheory Set

namespace MeasureTheory.MemLp

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {f : ℝ → ε} {p : ENNReal}
  {a b : ℝ}

/-- A function in `Lᵖ` on `[a, b]`, translated by `c`, is in `Lᵖ` on `[a - c, b - c]`. -/
theorem comp_add_left_restrict_Icc (hf : MemLp f p (volume.restrict (Icc a b))) (c : ℝ) :
    MemLp (fun x ↦ f (c + x)) p (volume.restrict (Icc (a - c) (b - c))) := by
  have h := (measurePreserving_add_left volume c).restrict_preimage
    (measurableSet_Icc : MeasurableSet (Icc a b))
  rw [preimage_const_add_Icc] at h
  exact hf.comp_measurePreserving h

/-- A function in `Lᵖ` on `[a, ∞)`, translated by `c`, is in `Lᵖ` on `[a - c, ∞)`. -/
theorem comp_add_left_restrict_Ici (hf : MemLp f p (volume.restrict (Ici a))) (c : ℝ) :
    MemLp (fun x ↦ f (c + x)) p (volume.restrict (Ici (a - c))) := by
  have h := (measurePreserving_add_left volume c).restrict_preimage
    (measurableSet_Ici : MeasurableSet (Ici a))
  rw [preimage_const_add_Ici] at h
  exact hf.comp_measurePreserving h

/-- If `f` is in `Lᵖ` on `[a, ∞)` and `c ≥ 0`, then so is its tail `f(c + ·)`. -/
theorem comp_add_left_restrict_Ici_of_nonneg (hf : MemLp f p (volume.restrict (Ici a)))
    {c : ℝ} (hc : 0 ≤ c) : MemLp (fun x ↦ f (c + x)) p (volume.restrict (Ici a)) :=
  (hf.comp_add_left_restrict_Ici c).mono_measure
    (Measure.restrict_mono (Ici_subset_Ici.2 (sub_le_self a hc)) le_rfl)

end MeasureTheory.MemLp

namespace MeasureTheory

/-- Left-translation invariance of `eLpNorm` for a left-invariant measure. -/
@[to_additive /-- Left-translation invariance of `eLpNorm` for a left-addition-invariant
measure. -/]
theorem eLpNorm_mul_left_eq_self {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure G} [μ.IsMulLeftInvariant]
    (h : G → E) (p : ENNReal) (g : G) :
    eLpNorm (fun y ↦ h (g * y)) p μ = eLpNorm h p μ := by
  simpa only [Function.comp_def, map_mul_left_eq_self μ g] using
    ((measurableEmbedding_mulLeft g).eLpNorm_map_measure (μ := μ) (g := h) (p := p)).symm

end MeasureTheory
