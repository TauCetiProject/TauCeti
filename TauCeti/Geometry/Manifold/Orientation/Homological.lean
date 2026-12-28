/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.Geometry.Manifold.Orientation.Cover.Character
import TauCeti.Geometry.Manifold.Orientation.Cover.TangentCharacter

/-!
# Smooth and homological orientability

A connected smooth manifold is orientable, in the sense of having an atlas-compatible orientation of
its tangent spaces, exactly when it has a homological orientation, that is, a coherent choice of
generators of its local homology groups (`TauCeti.orientable_iff_nonempty_homologicalOrientation`).
Both conditions say that a character of the fundamental group is trivial, the one recording how the
orientation of the tangent space, respectively of the local homology, changes along a loop, and the
two characters agree.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3.
-/

public section

open Module
open scoped Manifold ContDiff

namespace TauCeti

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] [ConnectedSpace M] {n : ℕ}

/-- **Smooth and homological orientability agree** on a connected manifold. -/
theorem orientable_iff_nonempty_homologicalOrientation (hn : finrank ℝ E = n) :
    Orientable 𝓘(ℝ, E) M ↔ Nonempty (HomologicalOrientation M E n) := by
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (X := M)
  rw [Manifold.OrientationCover.orientable_iff_tangentOrientationCharacter_eq_one x,
    nonempty_homologicalOrientation_iff hn x,
    Manifold.OrientationCover.orientationCharacter_eq_orientationCharacter_tangentSpace]

end TauCeti
