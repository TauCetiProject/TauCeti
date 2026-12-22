/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Limiting directions of a set in a proper space

Let `s` be a set in a proper real normed space `E` and let `y` approach `x` through points of `s`
other than `x`. The unit vectors `‖y - x‖⁻¹ • (y - x)` pointing from `x` to `y` lie on the unit
sphere, which is compact, so along a finer filter they converge to a unit vector `d`; such a
limiting direction is tangent to `s` at `x`. This is the compactness step behind second-order
sufficient conditions for a minimum on `s`: a sequence of points of `s` violating the claimed
growth of a function is studied along a limiting direction, which lies in the tangent cone, where
the hypotheses of the condition apply.

Mathlib's `tangentConeAt_nonempty_of_properSpace` uses the same argument to show that the tangent
cone at an accumulation point is nontrivial; the statement here keeps track of the filter along
which the directions converge.

## Main statements

* `TauCeti.exists_mem_posTangentConeAt_tendsto_inv_norm_smul_sub`: every nontrivial filter
  converging to `x` through `s \ {x}` has a finer nontrivial filter along which the directions
  `‖y - x‖⁻¹ • (y - x)` converge to a unit vector of the tangent cone `posTangentConeAt s x`.
-/

public section

open Filter Metric Set
open scoped Topology NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Limiting directions are tangent.** In a proper real normed space, let `l` be a nontrivial
filter that converges to `x` through points of `s` other than `x`. Then there are a unit vector
`d` in the tangent cone `posTangentConeAt s x` and a nontrivial filter `l'` finer than `l` along
which the directions `‖y - x‖⁻¹ • (y - x)` tend to `d`. -/
theorem exists_mem_posTangentConeAt_tendsto_inv_norm_smul_sub [ProperSpace E] {s : Set E}
    {x : E} {l : Filter E} [l.NeBot] (hl : l ≤ 𝓝[s \ {x}] x) :
    ∃ d ∈ posTangentConeAt s x, ‖d‖ = 1 ∧ ∃ l' ≤ l, l'.NeBot ∧
      Tendsto (fun y ↦ ‖y - x‖⁻¹ • (y - x)) l' (𝓝 d) := by
  set u : E → E := fun y ↦ ‖y - x‖⁻¹ • (y - x)
  have hs : ∀ᶠ y in l, y ∈ s \ {x} := hl self_mem_nhdsWithin
  -- The directions lie on the unit sphere, which is compact.
  have hsph : map u l ≤ 𝓟 (sphere 0 1) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [hs] with y hy
    have hy' : y - x ≠ 0 := sub_ne_zero.2 hy.2
    simp [u, norm_smul, hy']
  obtain ⟨d, hd, hcl⟩ := (isCompact_sphere (0 : E) 1).exists_clusterPt hsph
  have hne : (comap u (𝓝 d) ⊓ l).NeBot := neBot_inf_comap_iff_map'.2 hcl
  have hu : Tendsto u (comap u (𝓝 d) ⊓ l) (𝓝 d) := tendsto_comap.mono_left inf_le_left
  refine ⟨d, ?_, by simpa using hd, _, inf_le_right, hne, hu⟩
  -- The direction `d` is the limit of `‖y - x‖⁻¹ • (y - x)` with `y - x → 0` and `y ∈ s`.
  have hlx : l ≤ 𝓝 x := hl.trans nhdsWithin_le_nhds
  refine mem_tangentConeAt_of_seq (comap u (𝓝 d) ⊓ l) (fun y ↦ ‖y - x‖₊⁻¹) (fun y ↦ y - x) ?_
    ((hs.mono fun y hy ↦ by simpa using hy.1).filter_mono inf_le_right) ?_
  · simpa using (tendsto_id.mono_left (inf_le_right.trans hlx)).sub_const x
  · refine hu.congr fun y ↦ ?_
    simp [u, NNReal.smul_def]

end TauCeti
