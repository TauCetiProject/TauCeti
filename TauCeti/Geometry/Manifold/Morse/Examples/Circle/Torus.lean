/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Basic
public import TauCeti.Geometry.Manifold.Morse.Examples.Circle.Basic

/-!
# The separated sum of two cosines on the torus

On the torus `T² = S¹ × S¹`, with `S¹ = ℝ ⧸ 2πℤ`, the separated sum
`circleCos ∘ Prod.fst + circleCos ∘ Prod.snd` of two cosines is the standard Morse function. Its
critical points are the pairs of critical points of the cosine
(`TauCeti.criticalPointsCompFstAddCompSndEquiv`), so there are finitely many of them.

As in `TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Basic`, the charts of `T²` are read on the
normed space `ℝ × ℝ` (`TauCeti.chartedSpaceProd` and `TauCeti.isManifold_chartedSpaceProd`, local
instances).

## Main results

* `TauCeti.fintypeCriticalPointsCircleCosCompFstAddCircleCosCompSnd`: the separated sum of two
  cosines on the torus has finitely many critical points.
-/

public section

open scoped Manifold Real

namespace TauCeti

local instance morseExamplesCircleTorusTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-- The separated sum of two cosines on the torus has finitely many critical points: they are the
pairs of critical points of the cosine. -/
noncomputable instance fintypeCriticalPointsCircleCosCompFstAddCircleCosCompSnd :
    Fintype (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)) :=
  Fintype.ofEquiv _ (criticalPointsCompFstAddCompSndEquiv circleCos circleCos
    (contMDiff_circleCos.mdifferentiable one_ne_zero)
    (contMDiff_circleCos.mdifferentiable one_ne_zero)).symm

end TauCeti
