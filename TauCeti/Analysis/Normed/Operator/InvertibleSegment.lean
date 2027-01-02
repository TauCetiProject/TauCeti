/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Segments of invertible operators

Invariants of Fredholm operators, such as the sign of a determinant line, are compared along
segments `t ↦ L₀ + t • (L - L₀)`, `0 ≤ t ≤ 1`, all of whose operators are invertible. This file
provides such segments.

## Main results

* `ContinuousLinearMap.IsInvertible.eventually_forall_isInvertible_add_smul_sub`: near an invertible
  operator `L₀` on a Banach space, the segments from `L₀` consist of invertible operators.
* `ContinuousLinearMap.bijective_add_smul_sub_iff_of_conj`: isomorphisms which conjugate the two end
  points preserve bijectivity along the segment.
-/

public section

open scoped Topology

namespace ContinuousLinearMap

/-- Near an invertible operator `L₀` on a Banach space, the segments from `L₀` consist of invertible
operators. -/
theorem IsInvertible.eventually_forall_isInvertible_add_smul_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L₀ : E →L[ℝ] F} (h₀ : L₀.IsInvertible) :
    ∀ᶠ L in 𝓝 L₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, (L₀ + t • (L - L₀)).IsInvertible := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (isOpen_setOfPred_isInvertible.mem_nhds h₀)
  filter_upwards [Metric.ball_mem_nhds L₀ hε] with L hL t ht
  exact h ((convex_ball L₀ ε).add_smul_sub_mem (Metric.mem_ball_self hε) hL ht)

/-- If isomorphisms `e` and `e'` conjugate `T` to `S` and `T₁` to `S₁`, then `S + c (S₁ - S)` is
bijective if and only if `T + c (T₁ - T)` is. -/
theorem bijective_add_smul_sub_iff_of_conj {𝕜 E F E' F' : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (e : E ≃L[𝕜] E') (e' : F ≃L[𝕜] F') {T T₁ : E →L[𝕜] F} {S S₁ : E' →L[𝕜] F'}
    (h : ∀ u, S (e u) = e' (T u)) (h₁ : ∀ u, S₁ (e u) = e' (T₁ u)) (c : 𝕜) :
    Function.Bijective ⇑(S + c • (S₁ - S)) ↔ Function.Bijective ⇑(T + c • (T₁ - T)) := by
  have hc : ⇑(S + c • (S₁ - S)) ∘ e = e' ∘ ⇑(T + c • (T₁ - T)) := by
    ext u
    simp [h, h₁]
  rw [← Function.Bijective.of_comp_iff _ e.bijective, hc,
    Function.Bijective.of_comp_iff' e'.bijective]

end ContinuousLinearMap
