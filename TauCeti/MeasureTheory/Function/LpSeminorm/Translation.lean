/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Algebra.Group.Pointwise.Set.Pow

/-!
# `Lᵖ` seminorms and `MemLp` under translation

For a left-invariant measure on a group with measurable multiplication, precomposing with left
translation preserves `eLpNorm` (`MeasureTheory.eLpNorm_mul_left_eq_self`, and additively
`MeasureTheory.eLpNorm_add_left_eq_self`). Consequently, for `1 ≤ p`, `δ`-almost periods in `Lᵖ`
on a set `A` extend to `j • δ`-almost periods on `A ^ j` (or `j • A`)
(`MeasureTheory.eLpNorm_comp_inv_mul_sub_le_of_mem_pow`,
`MeasureTheory.eLpNorm_comp_neg_add_sub_le_of_mem_nsmul`).

On the real line, a function in `Lᵖ` on `[a, b]` translated by `c` is in `Lᵖ` on `[a - c, b - c]`
(`MeasureTheory.MemLp.comp_add_left_restrict_Icc`), the `MemLp` counterpart of
`IntervalIntegrable.comp_add_left`. Likewise a function in `Lᵖ` on `[a, ∞)` translated by `c` is
in `Lᵖ` on `[a - c, ∞)` (`MeasureTheory.MemLp.comp_add_left_restrict_Ici`), so for `c ≥ 0` its
tail `f(c + ·)` is again in `Lᵖ` on `[a, ∞)`
(`MeasureTheory.MemLp.comp_add_left_restrict_Ici_of_nonneg`).
-/

public section

open MeasureTheory Set
open scoped Pointwise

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

/-- Iterated `Lᵖ` almost periods: for a left-invariant measure `μ`, if `1 ≤ p` and every `x ∈ A`
satisfies `‖fun y ↦ h (x⁻¹ * y) - h y‖_p ≤ δ`, then every `x ∈ A ^ j` satisfies
`‖fun y ↦ h (x⁻¹ * y) - h y‖_p ≤ j • δ`. -/
@[to_additive
/-- Iterated `Lᵖ` almost periods (additive): for a left-addition-invariant measure `μ`, if `1 ≤ p`
and every `x ∈ A` satisfies `‖fun y ↦ h (-x + y) - h y‖_p ≤ δ`, then every `x ∈ j • A` satisfies
`‖fun y ↦ h (-x + y) - h y‖_p ≤ j • δ`. -/]
theorem eLpNorm_comp_inv_mul_sub_le_of_mem_pow {G E : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [SeminormedAddGroup E] [ContinuousAdd E] {μ : Measure G}
    [μ.IsMulLeftInvariant] {p : ENNReal} (hp : 1 ≤ p) {h : G → E} {A : Set G} {δ : ENNReal}
    (hA : ∀ x ∈ A, eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ δ)
    (j : ℕ) {x : G} (hx : x ∈ A ^ j) :
    eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ j • δ :=
  Set.comp_inv_mul_sub_le_of_mem_pow (ν := fun f : G → E ↦ eLpNorm f p μ)
    (by simp) (fun _ _ ↦ eLpNorm_add_le hp) (fun f g ↦ eLpNorm_mul_left_eq_self f p g) hA j hx

end MeasureTheory
