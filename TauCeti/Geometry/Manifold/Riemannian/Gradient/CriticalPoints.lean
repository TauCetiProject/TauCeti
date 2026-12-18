/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# Gradients at interior local maxima

The gradient of a scalar function vanishes at an interior local maximum.
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (TangentSpace I : M → Type _)]
  {f : M → ℝ} {x : M}

/-- The Riemannian gradient vanishes at an interior local maximum. -/
theorem IsLocalMax.mgradient_eq_zero (h : IsLocalMax f x) (hx : I.IsInteriorPoint x) :
    mgradient I f x = 0 :=
  mgradient_eq_zero_iff.2 (TauCeti.mem_criticalPoints.1 (h.mem_criticalPoints hx))
