/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import Mathlib.Tactic.TypeStar

/-!
# Negation and smooth pullback of almost complex structures

Pullback by a smooth diffeomorphism commutes with negation of a smooth almost complex structure
(`Diffeomorph.pullback_neg`).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Negating a smooth almost complex structure commutes with pullback. -/
@[simp]
theorem _root_.Diffeomorph.pullback_neg (h : M ≃ₘ⟮I, I'⟯ N)
    (J : SmoothAlmostComplexStructure I' N) : pullback h (-J) = -pullback h J := by
  ext x v
  simp only [pullback_apply, neg_apply, map_neg]

end TauCeti.SmoothAlmostComplexStructure
