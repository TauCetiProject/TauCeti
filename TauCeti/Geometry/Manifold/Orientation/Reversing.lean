/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
import Mathlib.Tactic.TypeStar

/-!
# Inverses of orientation-reversing diffeomorphisms

`IsOrientationReversingAt.diffeomorph_symm` transfers pointwise orientation reversal to the
inverse of a diffeomorphism of nonzero regularity.
-/

public section

open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [FiniteDimensional ℝ E']
  {ι : Type*} [Fintype ι]

/-- The inverse of a `C^n` diffeomorphism `e` with `n ≠ 0` reverses orientations at `y` when
`e` reverses them at `e.symm y`. -/
theorem IsOrientationReversingAt.diffeomorph_symm [IsManifold I 1 M] [IsManifold I' 1 M']
    {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation I' M' ι} {n : WithTop ℕ∞}
    {e : M ≃ₘ^n⟮I, I'⟯ M'} {y : M'} (h : IsOrientationReversingAt o o' e (e.symm y))
    (hn : n ≠ 0) : IsOrientationReversingAt o' o e.symm y := by
  have hp := (isOrientationPreservingAt_neg_right o o' e (e.symm y)).mpr h
  exact (isOrientationPreservingAt_neg_left o' o e.symm y).mp (hp.diffeomorph_symm hn)

end TauCeti.Manifold.Orientation
