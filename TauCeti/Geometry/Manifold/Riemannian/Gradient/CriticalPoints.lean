/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# Gradients at critical points

At every critical point the negative gradient vanishes
(`TauCeti.neg_mgradient_eq_zero_of_mem_criticalPoints`). In particular the gradient vanishes
at an interior local maximum (`IsLocalMax.mgradient_eq_zero`).
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (TangentSpace I : M → Type _)]
  {f : M → ℝ} {x : M}

/-- The negative gradient of a function vanishes at each critical point. -/
theorem TauCeti.neg_mgradient_eq_zero_of_mem_criticalPoints {p : M}
    (hp : p ∈ criticalPoints I f) : (-mgradient I f) p = 0 := by
  rwa [Pi.neg_apply, neg_eq_zero, mgradient_eq_zero_iff, ← mem_criticalPoints]

/-- The Riemannian gradient vanishes at an interior local maximum. -/
theorem IsLocalMax.mgradient_eq_zero (h : IsLocalMax f x) (hx : I.IsInteriorPoint x) :
    mgradient I f x = 0 :=
  mgradient_eq_zero_iff.2 (TauCeti.mem_criticalPoints.1 (h.mem_criticalPoints hx))
