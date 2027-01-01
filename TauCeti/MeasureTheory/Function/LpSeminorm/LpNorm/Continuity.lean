/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Continuity of `Lᵖ` norms along a family of functions

Let `f t` be a family of `Lᵖ` functions, `1 ≤ p`, indexed by a topological space and controlled by
a family `w t` in a pseudometric space: `lpNorm (f t - f t') p μ ≤ L * dist (w t) (w t')` on a set
`s`. If `w` is continuous on `s`, then so is `t ↦ lpNorm (f t) p μ`
(`MeasureTheory.continuousOn_lpNorm_of_lpNorm_sub_le`). This is how the sup norm of a quantity
built linearly from a continuous path in a Sobolev space, such as the gradient or the vorticity
of a velocity field, is seen to be continuous in time.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {α F : Type*} {m : MeasurableSpace α} [NormedAddCommGroup F] {p : ℝ≥0∞}
  {μ : Measure α}

/-- **The `Lᵖ` norm of a family controlled by a continuous family is continuous.** For `1 ≤ p`,
if `f t ∈ Lᵖ(μ)` and `lpNorm (f t - f t') p μ ≤ L * dist (w t) (w t')` for `t, t' ∈ s`, and `w` is
continuous on `s`, then `t ↦ lpNorm (f t) p μ` is continuous on `s`. -/
theorem continuousOn_lpNorm_of_lpNorm_sub_le {T Z : Type*} [TopologicalSpace T]
    [PseudoMetricSpace Z] {f : T → α → F} {w : T → Z} {s : Set T} {L : ℝ} (hp : 1 ≤ p)
    (hw : ContinuousOn w s) (hf : ∀ t ∈ s, MemLp (f t) p μ)
    (h : ∀ t ∈ s, ∀ t' ∈ s, lpNorm (f t - f t') p μ ≤ L * dist (w t) (w t')) :
    ContinuousOn (fun t ↦ lpNorm (f t) p μ) s := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun t' ↦ L * dist (w t') (w t)) (.of_forall fun _ ↦ dist_nonneg)
    (eventually_nhdsWithin_of_forall fun t' ht' ↦ ?_) ?_
  · rw [Real.dist_eq, abs_sub_le_iff]
    constructor
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := f t') (hf t ht) hp, h t' ht' t ht]
    · rw [dist_comm (w t')]
      linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := f t) (hf t' ht') hp, h t ht t' ht']
  · simpa using ((hw t ht).dist (tendsto_const_nhds (x := w t))).const_mul L

end MeasureTheory
