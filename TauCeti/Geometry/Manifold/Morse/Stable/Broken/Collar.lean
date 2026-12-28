/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace
import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Corner.Chart

/-!
# The collar of the boundary of the trajectory spaces

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a pseudo-gradient
adapted to `f` satisfying the Morse–Smale condition. Record the broken trajectories from `p` to
`r`, for critical points `p` and `r`, on countably many levels `c i` that avoid the critical values
and are dense between them, and let `L(p, r)` be the space of these records
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`), with its boundary `∂L(p, r)` of
records that are not unbroken
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`).

This file proves that the boundary is collared, in every index difference
(`IsAdaptedPseudoGradient.IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`): there is an
open embedding `∂L(p, r) × [0, 1) → L(p, r)` which is the inclusion at depth `0`. This is the
collar hypothesis of the existence theorem for representing chain systems of fundamental classes
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`). Near a trajectory
broken at `k` critical points, `L(p, r)` is a corner of codimension `k`, whose faces are the broken
trajectories, so the compact boundary has a local collar at each of its points
(`IsAdaptedPseudoGradient.IsMorseSmale.isLocallyCollared_morseBrokenTrajectorySpaceBoundary`), and
M. Brown's collaring theorem (`TauCeti.IsLocallyCollared.isCollared`) assembles these into a collar.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isCollared_morseBrokenTrajectorySpaceBoundary`: the boundary of a trajectory space is collared.
* `isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one`: in index difference at most one,
  the boundary is empty and collared, for any family of levels.

## References

* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) 75 (1962),
  331–341 (the collaring theorem).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}

/-- **The boundary of a trajectory space is collared**, in every index difference. Let `X` satisfy
the Morse–Smale condition, and record the broken trajectories on countably many levels `c i` that
avoid the critical values and are dense between them. Then the boundary of the trajectory space
`L(p, r)`, its trajectories that break, has a collar: an open embedding
`∂L(p, r) × [0, 1) → L(p, r)` which is the inclusion at depth `0`. This is the collar hypothesis of
`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`. -/
theorem isCollared_morseBrokenTrajectorySpaceBoundary [Countable ι] (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (p r : criticalPoints 𝓘(ℝ, E) f) :
    IsCollared (Subtype.val : hX.morseBrokenTrajectorySpaceBoundary c p r →
      hX.morseBrokenTrajectorySpace c p r) := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc p r
  have : CompactSpace (hX.morseBrokenTrajectorySpaceBoundary c p r) :=
    isCompact_iff_compactSpace.1
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense p r).isCompact
  exact (h.isLocallyCollared_morseBrokenTrajectorySpaceBoundary hf hc hdense).isCollared
    Subtype.val_injective

/-- **The boundary of a trajectory space of index difference at most one is collared.** For
critical points `p` and `r` with `ind p ≤ ind r + 1`, no trajectory from `p` to `r` is broken, so
the boundary of `L(p, r)` is empty and its inclusion is collared by the empty map. Unlike
`isCollared_morseBrokenTrajectorySpaceBoundary`, this needs no hypothesis on the levels. -/
theorem isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ} {p r : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f r + 1) :
    IsCollared (Subtype.val : hX.morseBrokenTrajectorySpaceBoundary c p r →
      hX.morseBrokenTrajectorySpace c p r) := by
  have : IsEmpty (hX.morseBrokenTrajectorySpaceBoundary c p r) := by
    rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf hind]
    infer_instance
  exact isCollared_of_isEmpty _

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
