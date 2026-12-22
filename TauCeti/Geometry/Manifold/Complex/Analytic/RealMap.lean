/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Holomorphic maps as bundled real smooth maps

A holomorphic map between complex manifolds is smooth as a map between the underlying real
manifolds (`MDifferentiable.contMDiff_real`). This file bundles it as an element of
`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E'), M'⟯`, so that it can be composed with real smooth maps.

## Main definitions

* `TauCeti.realContMDiffMap`: a holomorphic map as a bundled smooth map between the underlying real
  manifolds.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') 1 M']

/-- A holomorphic map between complex manifolds, as a smooth map between the underlying real
manifolds. -/
def realContMDiffMap (f : M → M')
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E'), M'⟯ :=
  ⟨f, hf.contMDiff_real⟩

@[simp]
theorem coe_realContMDiffMap (f : M → M')
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) : ⇑(realContMDiffMap f hf) = f :=
  (rfl)

end TauCeti
