/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Stein.ProperEmbedding
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# The Riemann sphere has no holomorphic immersion into a Stein manifold

This specializes the compact positive-dimensional obstruction to `OnePoint ℂ`.
-/

public section

open Function
open scoped ContDiff Manifold

namespace TauCeti

variable {F H' Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℂ F H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsSteinManifold J Y]

/-- The Riemann sphere `OnePoint ℂ` admits no map with everywhere injective complex differential
into any Stein manifold `Y` (and in particular no proper holomorphic embedding into `Fin N → ℂ`). -/
theorem not_forall_injective_mfderiv_onePoint (f : OnePoint ℂ → Y) :
    ¬ ∀ x, Injective (mfderiv 𝓘(ℂ) J f x) :=
  let : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) :=
    IsManifold.of_ne_zero 1 (m := ω) (by simp) inferInstance
  not_forall_injective_mfderiv_of_compactSpace (I := 𝓘(ℂ)) f

end TauCeti
