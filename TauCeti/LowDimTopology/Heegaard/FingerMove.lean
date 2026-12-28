/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.RelativeGrading
public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility
public import TauCeti.LowDimTopology.Heegaard.Swap.Basic
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Finger moves of a Heegaard diagram

An isotopy of the attaching curves of a pointed Heegaard diagram, in general position and away from
the basepoints, creates and cancels pairs of intersection points. The local model of a creation is
the *finger move*: a small finger of an `α`-arc is pushed through a region `R` and across one of the
`β`-arcs on the boundary of `R`, meeting it in two new points. This file performs the finger move
from an `α`-arc having `R` to its left across a `β`-arc having `R` to its right, on the incidence
data `TauCeti.HeegaardRegionSystem` (`TauCeti.HeegaardRegionSystem.fingerMove`),
and shows that it changes neither the periodic domains nor their Maslov indices, so that it
preserves weak admissibility, and weak and strong admissibility at every old generator.

**The data of the move.** A finger path (`TauCeti.HeegaardRegionSystem.FingerPath`) names the
`α`-arc starting at a point `a` from which the finger leaves, into the region `R` to its left, and
the `β`-arc starting at a point `b` which it crosses, having `R` to its right. The finger runs
through `R` from the `α`-arc to the `β`-arc and cuts `R` into two pieces: the piece containing the
corner of `R` at `a` and the corner of `R` at `b`, bounded by the first part of each of the two
arcs and by a path of the boundary of `R` from the corner at `b` back to the corner at `a`, and the
rest of `R`. The path is recorded by the sets of old arcs whose sides on `R` it contains, one set
for each of the four sides `α`-left, `α`-right, `β`-left and `β`-right. The first parts of the two
arcs of the finger are recorded by `a` and `b` in the `α`-left and the `β`-right set. For these
data to describe a cut of `R` (`TauCeti.HeegaardRegionSystem.IsFingerPath`), the sides in the four
sets must be sides of `R`, and the relabelled sides must still meet consistently at every old
crossing: at every corner of `R` at an old crossing, the two sides bounding the corner lie in the
same piece. When the `β`-arc follows the `α`-arc at a corner of `R`, the cut-off piece is the
corner bigon between them and the path is empty (`TauCeti.HeegaardRegionSystem.FingerPath.corner`):
this is the finger move at a corner, which is a finger path at every positive crossing
(`TauCeti.HeegaardRegionSystem.isFingerPath_corner`). Finger moves across the `β`-arcs of
consecutive regions are the steps of winding an `α`-curve along a curve on the surface, as in the
construction of admissible diagrams. This file constructs only the steps across a `β`-arc having
the region of the finger to its right; across a `β`-arc having it to its left, the two new points
follow each other in the opposite order along the `β`-curve, and that move is
`TauCeti.HeegaardRegionSystem.leftFingerMove`, in `TauCeti.LowDimTopology.Heegaard.FingerMove.Left`.

**The new diagram.** The finger crosses the `β`-arc in the new points `Sum.inr 0` and then
`Sum.inr 1`, which follow `a` along its `α`-curve and `b` along its `β`-curve. The cut-off
piece of `R` is the new region `Sum.inr 0`; the label `Sum.inl R` now stands for the rest of `R`.
The tip of the finger beyond the `β`-arc is the bigon `Sum.inr 1` with corners `Sum.inr 0` and
`Sum.inr 1`, cut out of the region `R'` to the left of the `β`-arc, and the inside of the finger
belongs to the region `S` to the right of the `α`-arc. At a crossing of the other local
orientation the corner move is that of the exchanged diagram `H.swap`, a finger of the `β`-arc
across the `α`-arc: every crossing is positive in `H` or in `H.swap`
(`TauCeti.HeegaardRegionSystem.isPositiveCrossing_or_swap`).

The old generators are generators of the new diagram
(`TauCeti.HeegaardRegionSystem.fingerMoveGenerator`). A domain `D` of the old diagram is
transported (`TauCeti.HeegaardRegionSystem.fingerMoveDomain`) to the domain with the same
multiplicities on the old regions, `D(R)` on the cut-off piece and `D(R') + D(S) - D(R)` on the tip.
The boundary of the transported domain is the old boundary, cut along the new arcs, so:

* a domain of the new diagram connects two old generators exactly when it is the transport of its
  restriction to the old regions and that restriction connects them in the old diagram
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMove_iff`);
* the periodic domains of the two diagrams correspond under transport
  (`TauCeti.HeegaardRegionSystem.mem_periodicDomains_fingerMove_iff`,
  `TauCeti.HeegaardRegionSystem.fingerMovePeriodicDomainsEquiv`);
* the two pieces of `R` have Euler characteristics adding up to `χ(R) + 1`, and the tip is a disc
  (`TauCeti.HeegaardRegionSystem.fingerMoveEuler`). Then a transported domain has the Maslov index
  of the original one (`TauCeti.HeegaardRegionSystem.maslovIndex_fingerMove_fingerMoveDomain`):
  the cut and the tip add `D(R') + D(S)` to the Euler characteristic term of the Euler measure, and
  the two new points take it away again in point measure. So the periodic Maslov indices at old
  generators are unchanged (`TauCeti.HeegaardRegionSystem.periodicMaslovIndices_fingerMove`).

So the relative grading of two old generators, computed from a domain of the new diagram between
them, which is a transported domain with the same multiplicities at the basepoints, is unchanged
modulo the periodic Maslov indices (`TauCeti.HeegaardRegionSystem.coe_relativeGrading_fingerMove`),
and is unchanged as a rational number when the periodic domains have Maslov index zero at the
source (`TauCeti.HeegaardRegionSystem.relativeGrading_fingerMove`), by the transport lemma
`TauCeti.HeegaardRegionSystem.coe_relativeGrading_eq_of_forall_isDomainBetween`. Only the
normalization of the domains from a generator to itself in the old diagram is assumed. These two
results follow
`TauCeti.HeegaardRegionSystem.coe_relativeGrading_stabilize` and
`TauCeti.HeegaardRegionSystem.relativeGrading_stabilize` for stabilization.

Every periodic domain of the new diagram restricts to one of the old diagram, with the same
coefficients on the old regions, so weak admissibility, and weak and strong admissibility at an
old generator (via `TauCeti.HeegaardRegionSystem.fingerMoveGenerator`), all pass to the new
diagram
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMove`,
`TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.fingerMove`,
`TauCeti.HeegaardRegionSystem.StronglyAdmissible.fingerMove`). The argument does not run
backwards: the coefficient `P(R') + P(S) - P(R)` of a transported periodic domain on the tip can
be negative while its old coefficients are not.

## Main definitions

* `TauCeti.HeegaardRegionSystem.IsPositiveCrossing`: the crossing at `p` has the local orientation
  in which the outgoing `α`- and `β`-arcs bound a common corner on the left of the `α`-arc.
* `TauCeti.HeegaardRegionSystem.FingerPath`: the arcs of a finger move and the cut it makes.
* `TauCeti.HeegaardRegionSystem.IsFingerPath`: these data describe a cut of the region of the
  finger.
* `TauCeti.HeegaardRegionSystem.fingerMove`: the finger move along a finger path.
* `TauCeti.HeegaardRegionSystem.fingerMoveGenerator`: an old generator in the new diagram.
* `TauCeti.HeegaardRegionSystem.fingerMoveDomain`: the transport of domains.
* `TauCeti.HeegaardRegionSystem.fingerMoveEuler`: the Euler characteristics of the new regions.
* `TauCeti.HeegaardRegionSystem.fingerMovePeriodicDomainsEquiv`: the periodic domains of the two
  diagrams are identified by transport.

## Main results

* `TauCeti.HeegaardRegionSystem.isFingerPath_corner`: the finger move at a positive crossing.
* `TauCeti.HeegaardRegionSystem.sameAlphaComponent_fingerMove_inl_iff` and
  `TauCeti.HeegaardRegionSystem.exists_sameAlphaComponent_fingerMove_inl`: the components of `Σ - α`
  are unchanged.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMove_iff`: domains between old generators.
* `TauCeti.HeegaardRegionSystem.mem_periodicDomains_fingerMove_iff`: periodic domains.
* `TauCeti.HeegaardRegionSystem.maslovIndex_fingerMove_fingerMoveDomain` and
  `TauCeti.HeegaardRegionSystem.periodicMaslovIndices_fingerMove`: Maslov indices are unchanged.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMove`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.fingerMove` and
  `TauCeti.HeegaardRegionSystem.StronglyAdmissible.fingerMove`: admissibility is preserved.
* `TauCeti.HeegaardRegionSystem.coe_relativeGrading_fingerMove` and
  `TauCeti.HeegaardRegionSystem.relativeGrading_fingerMove`: the relative grading of old
  generators is unchanged.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains),
  §4.2 (admissibility), §5 (winding a curve to make a diagram admissible) and §7.3 (isotopy
  invariance).
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), [arXiv:math/0502404](https://arxiv.org/abs/math/0502404), §4 (the Maslov index
  `μ(D) = e(D) + n_x(D) + n_y(D)`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open Function

section Construction

/-- The crossing at `p` has the first of the two local orientations allowed by
`TauCeti.HeegaardRegionSystem.IsCrossingCompatible`: the region to the left of the `α`-arc
starting at `p` is the region to the right of the `β`-arc starting at `p`, and the other three
corners are placed accordingly. For the orientation of the surface in which the left of an
oriented curve is its counterclockwise side, the oriented `β`-curve crosses the oriented
`α`-curve from right to left, so the local intersection number of `α` with `β` at `p` is `+1`. -/
def IsPositiveCrossing (p : Point) : Prop :=
  H.alphaLeft (H.alphaNext.symm p) = H.betaLeft p ∧
    H.alphaRight (H.alphaNext.symm p) = H.betaLeft (H.betaNext.symm p) ∧
      H.alphaLeft p = H.betaRight p ∧ H.alphaRight p = H.betaRight (H.betaNext.symm p)

theorem isPositiveCrossing_iff {p : Point} :
    H.IsPositiveCrossing p ↔
      H.alphaLeft (H.alphaNext.symm p) = H.betaLeft p ∧
        H.alphaRight (H.alphaNext.symm p) = H.betaLeft (H.betaNext.symm p) ∧
          H.alphaLeft p = H.betaRight p ∧ H.alphaRight p = H.betaRight (H.betaNext.symm p) :=
  Iff.rfl

/-- Every crossing is positive either in the diagram or in the diagram with the roles of the
`α`- and `β`-curves exchanged. -/
theorem isPositiveCrossing_or_swap (p : Point) :
    H.IsPositiveCrossing p ∨ H.swap.IsPositiveCrossing p := by
  rcases isCrossingCompatible_iff.1 (H.crossingCompatible p) with h | ⟨h₁, h₂, h₃, h₄⟩
  · exact Or.inl h
  · refine Or.inr ?_
    rw [isPositiveCrossing_iff, swap_alphaLeft, swap_alphaRight, swap_betaLeft, swap_betaRight,
      swap_alphaNext, swap_betaNext]
    exact ⟨h₃.symm, h₁.symm, h₄.symm, h₂.symm⟩

/-- The data of a finger move: the finger leaves the `α`-arc starting at `alphaStart` into the
region `R` to its left and crosses the `β`-arc starting at `betaStart`, cutting `R` into two pieces.
The four sets record the piece containing the corners of `R` at `alphaStart` and at `betaStart`: the
old arcs whose left, respectively right, side lies in it. The first parts of the two arcs of the
finger, up to the finger, are recorded by `alphaStart` in `alphaLeftCut` and `betaStart` in
`betaRightCut`. Whether these data describe such a cut is
`TauCeti.HeegaardRegionSystem.IsFingerPath`. -/
@[ext]
structure FingerPath (Point : Type u) where
  /-- The starting point of the `α`-arc from which the finger leaves. -/
  alphaStart : Point
  /-- The starting point of the `β`-arc across which the finger is pushed. -/
  betaStart : Point
  /-- The `α`-arcs, by their starting points, whose left side lies in the cut-off piece. -/
  alphaLeftCut : Finset Point
  /-- The `α`-arcs, by their starting points, whose right side lies in the cut-off piece. -/
  alphaRightCut : Finset Point
  /-- The `β`-arcs, by their starting points, whose left side lies in the cut-off piece. -/
  betaLeftCut : Finset Point
  /-- The `β`-arcs, by their starting points, whose right side lies in the cut-off piece. -/
  betaRightCut : Finset Point

/-- The finger path through the corner at `p`: the finger leaves the `α`-arc starting at `p` and
crosses the `β`-arc starting at `p`, so the cut-off piece is the corner bigon between these two
arcs, bounded by their first parts only. -/
@[expose, simps]
def FingerPath.corner (p : Point) : FingerPath Point :=
  ⟨p, p, {p}, ∅, ∅, {p}⟩

variable [DecidableEq Point] (P : FingerPath Point)

/-- The successor along the `α`-curves after the finger move along `P`: the two new points
`Sum.inr 0` and then `Sum.inr 1` follow the start of the `α`-arc of the finger. -/
def fingerMoveAlphaNext : Equiv.Perm (Point ⊕ Fin 2) :=
  Equiv.Perm.sumCongr H.alphaNext 1 * Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 1) *
    Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 0)

/-- The successor along the `β`-curves after the finger move along `P`: the two new points
`Sum.inr 0` and then `Sum.inr 1` follow the start of the `β`-arc of the finger. -/
def fingerMoveBetaNext : Equiv.Perm (Point ⊕ Fin 2) :=
  Equiv.Perm.sumCongr H.betaNext 1 * Equiv.swap (Sum.inl P.betaStart) (Sum.inr 1) *
    Equiv.swap (Sum.inl P.betaStart) (Sum.inr 0)

/-- The successor along the `α`-curves after the finger move splices the two new points into the
old successor after the start of the `α`-arc of the finger. -/
theorem fingerMoveAlphaNext_def :
    H.fingerMoveAlphaNext P =
      Equiv.Perm.sumCongr H.alphaNext 1 * Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 1) *
        Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 0) :=
  (rfl)

/-- The successor along the `β`-curves after the finger move splices the two new points into the
old successor after the start of the `β`-arc of the finger. -/
theorem fingerMoveBetaNext_def :
    H.fingerMoveBetaNext P =
      Equiv.Perm.sumCongr H.betaNext 1 * Equiv.swap (Sum.inl P.betaStart) (Sum.inr 1) *
        Equiv.swap (Sum.inl P.betaStart) (Sum.inr 0) :=
  (rfl)

/-- The region to the left of each `α`-arc after the finger move along `P`: the cut-off piece
`Sum.inr 0` for the old arcs of `P.alphaLeftCut`, the old region for the other old arcs, the region
beyond the `β`-arc around the tip, and the rest of the region of the finger on the way back. -/
def fingerMoveAlphaLeft : Point ⊕ Fin 2 → Region ⊕ Fin 2 :=
  Sum.elim (fun q => if q ∈ P.alphaLeftCut then Sum.inr 0 else Sum.inl (H.alphaLeft q))
    ![Sum.inl (H.betaLeft P.betaStart), Sum.inl (H.alphaLeft P.alphaStart)]

/-- The region to the right of each `α`-arc after the finger move along `P`: the cut-off piece
`Sum.inr 0` for the old arcs of `P.alphaRightCut`, the old region for the other old arcs, the tip
around the tip, and the inside of the finger on the way back. -/
def fingerMoveAlphaRight : Point ⊕ Fin 2 → Region ⊕ Fin 2 :=
  Sum.elim (fun q => if q ∈ P.alphaRightCut then Sum.inr 0 else Sum.inl (H.alphaRight q))
    ![Sum.inr 1, Sum.inl (H.alphaRight P.alphaStart)]

/-- The region to the left of each `β`-arc after the finger move along `P`: the cut-off piece
`Sum.inr 0` for the old arcs of `P.betaLeftCut`, the old region for the other old arcs, the tip
between the two new points, and the region beyond the `β`-arc after them. -/
def fingerMoveBetaLeft : Point ⊕ Fin 2 → Region ⊕ Fin 2 :=
  Sum.elim (fun q => if q ∈ P.betaLeftCut then Sum.inr 0 else Sum.inl (H.betaLeft q))
    ![Sum.inr 1, Sum.inl (H.betaLeft P.betaStart)]

/-- The region to the right of each `β`-arc after the finger move along `P`: the cut-off piece
`Sum.inr 0` for the old arcs of `P.betaRightCut`, the old region for the other old arcs, the inside
of the finger between the two new points, and the rest of the region of the finger after them. -/
def fingerMoveBetaRight : Point ⊕ Fin 2 → Region ⊕ Fin 2 :=
  Sum.elim (fun q => if q ∈ P.betaRightCut then Sum.inr 0 else Sum.inl (H.betaRight q))
    ![Sum.inl (H.alphaRight P.alphaStart), Sum.inl (H.betaRight P.betaStart)]

@[simp]
theorem fingerMoveAlphaLeft_inl (q : Point) :
    H.fingerMoveAlphaLeft P (Sum.inl q) =
      if q ∈ P.alphaLeftCut then Sum.inr 0 else Sum.inl (H.alphaLeft q) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaLeft_inr_zero :
    H.fingerMoveAlphaLeft P (Sum.inr 0) = Sum.inl (H.betaLeft P.betaStart) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaLeft_inr_one :
    H.fingerMoveAlphaLeft P (Sum.inr 1) = Sum.inl (H.alphaLeft P.alphaStart) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaRight_inl (q : Point) :
    H.fingerMoveAlphaRight P (Sum.inl q) =
      if q ∈ P.alphaRightCut then Sum.inr 0 else Sum.inl (H.alphaRight q) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaRight_inr_zero : H.fingerMoveAlphaRight P (Sum.inr 0) = Sum.inr 1 :=
  (rfl)

@[simp]
theorem fingerMoveAlphaRight_inr_one :
    H.fingerMoveAlphaRight P (Sum.inr 1) = Sum.inl (H.alphaRight P.alphaStart) :=
  (rfl)

@[simp]
theorem fingerMoveBetaLeft_inl (q : Point) :
    H.fingerMoveBetaLeft P (Sum.inl q) =
      if q ∈ P.betaLeftCut then Sum.inr 0 else Sum.inl (H.betaLeft q) :=
  (rfl)

@[simp]
theorem fingerMoveBetaLeft_inr_zero : H.fingerMoveBetaLeft P (Sum.inr 0) = Sum.inr 1 :=
  (rfl)

@[simp]
theorem fingerMoveBetaLeft_inr_one :
    H.fingerMoveBetaLeft P (Sum.inr 1) = Sum.inl (H.betaLeft P.betaStart) :=
  (rfl)

@[simp]
theorem fingerMoveBetaRight_inl (q : Point) :
    H.fingerMoveBetaRight P (Sum.inl q) =
      if q ∈ P.betaRightCut then Sum.inr 0 else Sum.inl (H.betaRight q) :=
  (rfl)

@[simp]
theorem fingerMoveBetaRight_inr_zero :
    H.fingerMoveBetaRight P (Sum.inr 0) = Sum.inl (H.alphaRight P.alphaStart) :=
  (rfl)

@[simp]
theorem fingerMoveBetaRight_inr_one :
    H.fingerMoveBetaRight P (Sum.inr 1) = Sum.inl (H.betaRight P.betaStart) :=
  (rfl)

/-- No arc of the new diagram has the tip of the finger on its left. -/
@[simp]
theorem fingerMoveAlphaLeft_ne_inr_one (y : Point ⊕ Fin 2) :
    H.fingerMoveAlphaLeft P y ≠ Sum.inr 1 := by
  rcases y with q | k
  · by_cases hq : q ∈ P.alphaLeftCut <;> simp [hq]
  · fin_cases k <;> simp

/-- The only arc of the new diagram having the tip of the finger on its right is the arc around
the tip. -/
@[simp]
theorem fingerMoveAlphaRight_eq_inr_one_iff (y : Point ⊕ Fin 2) :
    H.fingerMoveAlphaRight P y = Sum.inr 1 ↔ y = Sum.inr 0 := by
  rcases y with q | k
  · by_cases hq : q ∈ P.alphaRightCut <;> simp [hq]
  · fin_cases k <;> simp

/-- Along its `α`-curve, the start of the `α`-arc of the finger is followed by the first new
point. -/
@[simp]
theorem fingerMoveAlphaNext_inl_alphaStart :
    H.fingerMoveAlphaNext P (Sum.inl P.alphaStart) = Sum.inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_self H.alphaNext P.alphaStart

/-- Along its `α`-curve, the first new point is followed by the second one. -/
@[simp]
theorem fingerMoveAlphaNext_inr_zero : H.fingerMoveAlphaNext P (Sum.inr 0) = Sum.inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_zero H.alphaNext P.alphaStart

/-- Along its `α`-curve, the second new point is followed by the old successor of the start of the
`α`-arc of the finger. -/
@[simp]
theorem fingerMoveAlphaNext_inr_one :
    H.fingerMoveAlphaNext P (Sum.inr 1) = Sum.inl (H.alphaNext P.alphaStart) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_one H.alphaNext P.alphaStart

/-- Along its `α`-curve, any other old point is followed by its old successor. -/
@[simp]
theorem fingerMoveAlphaNext_inl_of_ne {q : Point} (hq : q ≠ P.alphaStart) :
    H.fingerMoveAlphaNext P (Sum.inl q) = Sum.inl (H.alphaNext q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_of_ne H.alphaNext P.alphaStart hq

/-- Along its `β`-curve, the start of the `β`-arc of the finger is followed by the first new
point. -/
@[simp]
theorem fingerMoveBetaNext_inl_betaStart :
    H.fingerMoveBetaNext P (Sum.inl P.betaStart) = Sum.inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_self H.betaNext P.betaStart

/-- Along its `β`-curve, the first new point is followed by the second one. -/
@[simp]
theorem fingerMoveBetaNext_inr_zero : H.fingerMoveBetaNext P (Sum.inr 0) = Sum.inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_zero H.betaNext P.betaStart

/-- Along its `β`-curve, the second new point is followed by the old successor of the start of the
`β`-arc of the finger. -/
@[simp]
theorem fingerMoveBetaNext_inr_one :
    H.fingerMoveBetaNext P (Sum.inr 1) = Sum.inl (H.betaNext P.betaStart) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_one H.betaNext P.betaStart

/-- Along its `β`-curve, any other old point is followed by its old successor. -/
@[simp]
theorem fingerMoveBetaNext_inl_of_ne {q : Point} (hq : q ≠ P.betaStart) :
    H.fingerMoveBetaNext P (Sum.inl q) = Sum.inl (H.betaNext q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_of_ne H.betaNext P.betaStart hq

/-- The predecessor of the first new point along its `α`-curve is the start of the `α`-arc of the
finger. -/
@[simp]
theorem fingerMoveAlphaNext_symm_inr_zero :
    (H.fingerMoveAlphaNext P).symm (Sum.inr 0) = Sum.inl P.alphaStart :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_zero H.alphaNext P.alphaStart

/-- The predecessor of the second new point along its `α`-curve is the first one. -/
@[simp]
theorem fingerMoveAlphaNext_symm_inr_one :
    (H.fingerMoveAlphaNext P).symm (Sum.inr 1) = Sum.inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_one H.alphaNext P.alphaStart

/-- The predecessor along its `α`-curve of the old successor of the start of the `α`-arc of the
finger is the second new point. -/
@[simp]
theorem fingerMoveAlphaNext_symm_inl_alphaNext_alphaStart :
    (H.fingerMoveAlphaNext P).symm (Sum.inl (H.alphaNext P.alphaStart)) = Sum.inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_apply_self H.alphaNext P.alphaStart

/-- Along its `α`-curve, any other old point has its old predecessor. -/
@[simp]
theorem fingerMoveAlphaNext_symm_inl_of_ne {q : Point} (hq : q ≠ H.alphaNext P.alphaStart) :
    (H.fingerMoveAlphaNext P).symm (Sum.inl q) = Sum.inl (H.alphaNext.symm q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_of_ne H.alphaNext P.alphaStart hq

/-- The predecessor of the first new point along its `β`-curve is the start of the `β`-arc of the
finger. -/
@[simp]
theorem fingerMoveBetaNext_symm_inr_zero :
    (H.fingerMoveBetaNext P).symm (Sum.inr 0) = Sum.inl P.betaStart :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_zero H.betaNext P.betaStart

/-- The predecessor of the second new point along its `β`-curve is the first one. -/
@[simp]
theorem fingerMoveBetaNext_symm_inr_one :
    (H.fingerMoveBetaNext P).symm (Sum.inr 1) = Sum.inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_one H.betaNext P.betaStart

/-- The predecessor along its `β`-curve of the old successor of the start of the `β`-arc of the
finger is the second new point. -/
@[simp]
theorem fingerMoveBetaNext_symm_inl_betaNext_betaStart :
    (H.fingerMoveBetaNext P).symm (Sum.inl (H.betaNext P.betaStart)) = Sum.inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_apply_self H.betaNext P.betaStart

/-- Along its `β`-curve, any other old point has its old predecessor. -/
@[simp]
theorem fingerMoveBetaNext_symm_inl_of_ne {q : Point} (hq : q ≠ H.betaNext P.betaStart) :
    (H.fingerMoveBetaNext P).symm (Sum.inl q) = Sum.inl (H.betaNext.symm q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_of_ne H.betaNext P.betaStart hq

/-- A labelling `f` of the new points that agrees with a labelling `g` of the old points on the
old points other than the start of the `α`-arc of the finger, and gives the second new point the
label of that start, reads at the new predecessor along the `α`-curves of an old point the label
of its old predecessor. -/
theorem apply_fingerMoveAlphaNext_symm_inl {X : Type*} {f : Point ⊕ Fin 2 → X} {g : Point → X}
    (h₁ : f (Sum.inr 1) = g P.alphaStart) (hne : ∀ r, r ≠ P.alphaStart → f (Sum.inl r) = g r)
    (q : Point) : f ((H.fingerMoveAlphaNext P).symm (Sum.inl q)) = g (H.alphaNext.symm q) := by
  rw [fingerMoveAlphaNext_def]
  exact Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.alphaNext P.alphaStart
    h₁ hne q

/-- A labelling `f` of the new points that agrees with a labelling `g` of the old points on the
old points other than the start of the `β`-arc of the finger, and gives the second new point the
label of that start, reads at the new predecessor along the `β`-curves of an old point the label
of its old predecessor. -/
theorem apply_fingerMoveBetaNext_symm_inl {X : Type*} {f : Point ⊕ Fin 2 → X} {g : Point → X}
    (h₁ : f (Sum.inr 1) = g P.betaStart) (hne : ∀ r, r ≠ P.betaStart → f (Sum.inl r) = g r)
    (q : Point) : f ((H.fingerMoveBetaNext P).symm (Sum.inl q)) = g (H.betaNext.symm q) := by
  rw [fingerMoveBetaNext_def]
  exact Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.betaNext P.betaStart
    h₁ hne q

/-- **A finger path.** The data `P` describe a cut of the region `R` to the left of the `α`-arc
starting at `P.alphaStart`, along a finger from that arc to the `β`-arc starting at `P.betaStart`:

* `R` is also the region to the right of that `β`-arc;
* the first parts of the two arcs of the finger lie in the cut-off piece on the side of `R`, and
  not on their other sides;
* the other recorded sides are sides of `R`;
* after the relabelling of the recorded sides by the cut-off piece, the regions still meet
  consistently at every old crossing: at every corner of `R` at an old crossing, the `α`-side and
  the `β`-side bounding the corner lie in the same piece.

The last condition is read on the labels of the new diagram, so that the first and the last parts
of the arcs of the finger are told apart. -/
structure IsFingerPath : Prop where
  alphaLeft_alphaStart_eq_betaRight_betaStart : H.alphaLeft P.alphaStart = H.betaRight P.betaStart
  alphaStart_mem_alphaLeftCut : P.alphaStart ∈ P.alphaLeftCut
  alphaStart_notMem_alphaRightCut : P.alphaStart ∉ P.alphaRightCut
  betaStart_notMem_betaLeftCut : P.betaStart ∉ P.betaLeftCut
  betaStart_mem_betaRightCut : P.betaStart ∈ P.betaRightCut
  alphaLeft_eq_of_mem_alphaLeftCut {q : Point} :
    q ∈ P.alphaLeftCut → H.alphaLeft q = H.alphaLeft P.alphaStart
  alphaRight_eq_of_mem_alphaRightCut {q : Point} :
    q ∈ P.alphaRightCut → H.alphaRight q = H.alphaLeft P.alphaStart
  betaLeft_eq_of_mem_betaLeftCut {q : Point} :
    q ∈ P.betaLeftCut → H.betaLeft q = H.alphaLeft P.alphaStart
  betaRight_eq_of_mem_betaRightCut {q : Point} :
    q ∈ P.betaRightCut → H.betaRight q = H.alphaLeft P.alphaStart
  crossingCompatible (q : Point) :
    IsCrossingCompatible (H.fingerMoveAlphaNext P) (H.fingerMoveAlphaLeft P)
      (H.fingerMoveAlphaRight P) (H.fingerMoveBetaNext P) (H.fingerMoveBetaLeft P)
      (H.fingerMoveBetaRight P) (Sum.inl q) (Sum.inl q)

variable {P} (hP : H.IsFingerPath P)

/-- The regions meet consistently at the two new points: the corners there are the cut-off
piece, the inside of the finger, the region beyond the `β`-arc and the tip at the first one, and the
region beyond the `β`-arc, the tip, the rest of the region of the finger and the inside of the
finger at the second one. -/
private theorem isCrossingCompatible_fingerMove_inr (hP : H.IsFingerPath P) (k : Fin 2) :
    IsCrossingCompatible (H.fingerMoveAlphaNext P) (H.fingerMoveAlphaLeft P)
      (H.fingerMoveAlphaRight P) (H.fingerMoveBetaNext P) (H.fingerMoveBetaLeft P)
      (H.fingerMoveBetaRight P) (Sum.inr k) (Sum.inr k) := by
  rw [isCrossingCompatible_iff]
  fin_cases k
  · right
    simp [hP.alphaStart_mem_alphaLeftCut, hP.alphaStart_notMem_alphaRightCut,
      hP.betaStart_notMem_betaLeftCut, hP.betaStart_mem_betaRightCut]
  · left
    simp [hP.alphaLeft_alphaStart_eq_betaRight_betaStart]

/-- Every region of the new diagram meets an arc: an old region other than that of the finger at
the arc it met before, whose side is not recorded, the rest of the region of the finger at the
second part of the `α`-arc of the finger, the cut-off piece at its first part and the tip at the
arc around the tip. -/
private theorem exists_fingerMove_label_eq (hP : H.IsFingerPath P) (r : Region ⊕ Fin 2) :
    ∃ x : Point ⊕ Fin 2, H.fingerMoveAlphaLeft P x = r ∨ H.fingerMoveAlphaRight P x = r ∨
      H.fingerMoveBetaLeft P x = r ∨ H.fingerMoveBetaRight P x = r := by
  rcases r with r | k
  · by_cases hr : r = H.alphaLeft P.alphaStart
    · exact ⟨Sum.inr 1, Or.inl (by simp [hr])⟩
    rcases H.regionCovered r with ⟨q, hq⟩ | ⟨hE, -⟩
    · refine ⟨Sum.inl q, ?_⟩
      rcases hq with h | h | h | h
      · have hm : q ∉ P.alphaLeftCut := fun hm =>
          hr (h.symm.trans (hP.alphaLeft_eq_of_mem_alphaLeftCut hm))
        simp [hm, h]
      · have hm : q ∉ P.alphaRightCut := fun hm =>
          hr (h.symm.trans (hP.alphaRight_eq_of_mem_alphaRightCut hm))
        simp [hm, h]
      · have hm : q ∉ P.betaLeftCut := fun hm =>
          hr (h.symm.trans (hP.betaLeft_eq_of_mem_betaLeftCut hm))
        simp [hm, h]
      · have hm : q ∉ P.betaRightCut := fun hm =>
          hr (h.symm.trans (hP.betaRight_eq_of_mem_betaRightCut hm))
        simp [hm, h]
    · exact (hE.false P.alphaStart).elim
  · fin_cases k
    · exact ⟨Sum.inl P.alphaStart, Or.inl (by simp [hP.alphaStart_mem_alphaLeftCut])⟩
    · exact ⟨Sum.inr 0, Or.inr (Or.inl rfl)⟩

/-- **The finger move along a finger path.** Push a finger of the `α`-arc starting at
`P.alphaStart` through the region `R` to its left and across the `β`-arc starting at
`P.betaStart`. The finger crosses the `β`-arc in two new points, the first `Sum.inr 0` and then
`Sum.inr 1` along both curves, which follow the starts of the two arcs. It cuts `R` into the piece
`Sum.inr 0` recorded by `P` and the rest, which keeps the label `Sum.inl R`, and beyond the
`β`-arc its tip is the bigon `Sum.inr 1` with corners `Sum.inr 0` and `Sum.inr 1`. The finger is
an isotopy of the `α`-curve supported near the finger, away from the basepoints. -/
def fingerMove : HeegaardRegionSystem n (Point ⊕ Fin 2) (Region ⊕ Fin 2) Basepoint where
  pointFintype := letI := H.pointFintype; inferInstance
  alpha := Sum.elim H.alpha fun _ => H.alpha P.alphaStart
  beta := Sum.elim H.beta fun _ => H.beta P.betaStart
  alphaNext := H.fingerMoveAlphaNext P
  alphaNext_isCycleOn :=
    Equiv.Perm.isCycleOn_sumCongr_one_mul_swap_mul_swap_fiber H.alphaNext_isCycleOn P.alphaStart
  betaNext := H.fingerMoveBetaNext P
  betaNext_isCycleOn :=
    Equiv.Perm.isCycleOn_sumCongr_one_mul_swap_mul_swap_fiber H.betaNext_isCycleOn P.betaStart
  alphaLeft := H.fingerMoveAlphaLeft P
  alphaRight := H.fingerMoveAlphaRight P
  betaLeft := H.fingerMoveBetaLeft P
  betaRight := H.fingerMoveBetaRight P
  regionNonempty := ⟨Sum.inr 0⟩
  crossingCompatible
    | Sum.inl q => hP.crossingCompatible q
    | Sum.inr k => H.isCrossingCompatible_fingerMove_inr hP k
  regionCovered r := Or.inl (H.exists_fingerMove_label_eq hP r)
  basepoint := Sum.inl ∘ H.basepoint

/-- The new points lie on the `α`-curve of the start of the `α`-arc of the finger. -/
@[simp]
theorem fingerMove_alpha :
    (H.fingerMove hP).alpha = Sum.elim H.alpha fun _ => H.alpha P.alphaStart :=
  (rfl)

/-- The new points lie on the `β`-curve of the start of the `β`-arc of the finger. -/
@[simp]
theorem fingerMove_beta :
    (H.fingerMove hP).beta = Sum.elim H.beta fun _ => H.beta P.betaStart :=
  (rfl)

@[simp]
theorem fingerMove_alphaNext : (H.fingerMove hP).alphaNext = H.fingerMoveAlphaNext P :=
  (rfl)

@[simp]
theorem fingerMove_betaNext : (H.fingerMove hP).betaNext = H.fingerMoveBetaNext P :=
  (rfl)

@[simp]
theorem fingerMove_alphaLeft : (H.fingerMove hP).alphaLeft = H.fingerMoveAlphaLeft P :=
  (rfl)

@[simp]
theorem fingerMove_alphaRight : (H.fingerMove hP).alphaRight = H.fingerMoveAlphaRight P :=
  (rfl)

@[simp]
theorem fingerMove_betaLeft : (H.fingerMove hP).betaLeft = H.fingerMoveBetaLeft P :=
  (rfl)

@[simp]
theorem fingerMove_betaRight : (H.fingerMove hP).betaRight = H.fingerMoveBetaRight P :=
  (rfl)

/-- The basepoints stay in their regions. -/
@[simp]
theorem fingerMove_basepoint : (H.fingerMove hP).basepoint = Sum.inl ∘ H.basepoint :=
  (rfl)

section AlphaComponent

/-! ### Components of `Σ - α` -/

variable {H}

/-- The piece cut off by a finger lies in the component of `Σ - α` of the rest of its region: they
are joined around the tip, through the region beyond the `β`-arc. -/
theorem sameAlphaComponent_fingerMove_inr_zero :
    (H.fingerMove hP).SameAlphaComponent (Sum.inr 0) (Sum.inl (H.alphaLeft P.alphaStart)) := by
  have h₁ := (H.fingerMove hP).sameAlphaComponent_betaLeft_betaRight (Sum.inl P.betaStart)
  have h₂ := (H.fingerMove hP).sameAlphaComponent_betaLeft_betaRight (Sum.inr 1)
  simp only [fingerMove_betaLeft, fingerMove_betaRight, fingerMoveBetaLeft_inl,
    fingerMoveBetaRight_inl, hP.betaStart_notMem_betaLeftCut, hP.betaStart_mem_betaRightCut,
    fingerMoveBetaLeft_inr_one, fingerMoveBetaRight_inr_one, ite_true, ite_false] at h₁ h₂
  rw [hP.alphaLeft_alphaStart_eq_betaRight_betaStart]
  exact h₁.symm.trans h₂

/-- The tip of a finger lies in the component of `Σ - α` of the region behind the `α`-arc of the
finger. -/
theorem sameAlphaComponent_fingerMove_inr_one :
    (H.fingerMove hP).SameAlphaComponent (Sum.inr 1) (Sum.inl (H.alphaRight P.alphaStart)) := by
  simpa using (H.fingerMove hP).sameAlphaComponent_betaLeft_betaRight (Sum.inr 0)

/-- Regions of a common component of `Σ - α` stay so after a finger move. -/
theorem SameAlphaComponent.fingerMove {r r' : Region} (h : H.SameAlphaComponent r r') :
    (H.fingerMove hP).SameAlphaComponent (Sum.inl r) (Sum.inl r') := by
  refine h.map fun p => ?_
  have hl : (H.fingerMove hP).SameAlphaComponent (Sum.inl (H.betaLeft p))
      ((H.fingerMove hP).betaLeft (Sum.inl p)) := by
    rw [fingerMove_betaLeft, fingerMoveBetaLeft_inl]
    split_ifs with hp
    · rw [hP.betaLeft_eq_of_mem_betaLeftCut hp]
      exact (sameAlphaComponent_fingerMove_inr_zero hP).symm
    · rfl
  have hr : (H.fingerMove hP).SameAlphaComponent (Sum.inl (H.betaRight p))
      ((H.fingerMove hP).betaRight (Sum.inl p)) := by
    rw [fingerMove_betaRight, fingerMoveBetaRight_inl]
    split_ifs with hp
    · rw [hP.betaRight_eq_of_mem_betaRightCut hp]
      exact (sameAlphaComponent_fingerMove_inr_zero hP).symm
    · rfl
  exact (hl.trans ((H.fingerMove hP).sameAlphaComponent_betaLeft_betaRight _)).trans hr.symm

/-- **A finger move does not change the components of `Σ - α`**: two old regions lie in a common one
after the move exactly when they did before. -/
@[simp]
theorem sameAlphaComponent_fingerMove_inl_iff {r r' : Region} :
    (H.fingerMove hP).SameAlphaComponent (Sum.inl r) (Sum.inl r') ↔ H.SameAlphaComponent r r' := by
  refine ⟨fun h => ?_, fun h => h.fingerMove hP⟩
  refine h.map (H' := H)
    (f := Sum.elim id ![H.alphaLeft P.alphaStart, H.alphaRight P.alphaStart]) ?_
  rintro (q | k)
  · have hl : Sum.elim id ![H.alphaLeft P.alphaStart, H.alphaRight P.alphaStart]
        ((H.fingerMove hP).betaLeft (Sum.inl q)) = H.betaLeft q := by
      rw [fingerMove_betaLeft, fingerMoveBetaLeft_inl]
      split_ifs with hq
      exacts [(hP.betaLeft_eq_of_mem_betaLeftCut hq).symm, rfl]
    have hr : Sum.elim id ![H.alphaLeft P.alphaStart, H.alphaRight P.alphaStart]
        ((H.fingerMove hP).betaRight (Sum.inl q)) = H.betaRight q := by
      rw [fingerMove_betaRight, fingerMoveBetaRight_inl]
      split_ifs with hq
      exacts [(hP.betaRight_eq_of_mem_betaRightCut hq).symm, rfl]
    rw [hl, hr]
    exact H.sameAlphaComponent_betaLeft_betaRight q
  · fin_cases k
    · simp [SameAlphaComponent.refl]
    · simpa using H.sameAlphaComponent_betaLeft_betaRight P.betaStart

/-- After a finger move every region lies in the component of `Σ - α` of an old region. -/
theorem exists_sameAlphaComponent_fingerMove_inl (r : Region ⊕ Fin 2) :
    ∃ r₀, (H.fingerMove hP).SameAlphaComponent r (Sum.inl r₀) := by
  rcases r with r | k
  · exact ⟨r, .refl _⟩
  · fin_cases k
    exacts [⟨_, sameAlphaComponent_fingerMove_inr_zero hP⟩,
      ⟨_, sameAlphaComponent_fingerMove_inr_one hP⟩]

/-- If every component of `Σ - α` contains a basepoint, then so does every one after a finger
move. -/
theorem exists_sameAlphaComponent_fingerMove_basepoint
    (h : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)) (r : Region ⊕ Fin 2) :
    ∃ z, (H.fingerMove hP).SameAlphaComponent r ((H.fingerMove hP).basepoint z) := by
  obtain ⟨r₀, hr⟩ := exists_sameAlphaComponent_fingerMove_inl hP r
  obtain ⟨z, hz⟩ := h r₀
  exact ⟨z, hr.trans (by simpa using hz)⟩

end AlphaComponent

/-- The boundary of a `1`-chain on the `α`-arcs of the new diagram that is constant on the three
arcs into which the finger cuts the old `α`-arc of the finger is the old boundary, with no
coefficient at the new points. -/
theorem alphaArcBoundary_fingerMove_sumElim (c : Point → ℤ) :
    (H.fingerMove hP).alphaArcBoundary (Sum.elim c fun _ => c P.alphaStart) =
      Sum.elim (H.alphaArcBoundary c) 0 := by
  ext (q | k)
  · simp only [alphaArcBoundary_apply, Sum.elim_inl]
    exact congrArg (· - c q)
      (H.apply_fingerMoveAlphaNext_symm_inl P (f := Sum.elim c fun _ => c P.alphaStart) (g := c)
        (by simp) (fun r _ => by simp) q)
  · fin_cases k <;> simp

/-- The boundary of a `1`-chain on the `β`-arcs of the new diagram that is constant on the three
arcs into which the finger cuts the old `β`-arc of the finger is the old boundary, with no
coefficient at the new points. -/
theorem betaArcBoundary_fingerMove_sumElim (c : Point → ℤ) :
    (H.fingerMove hP).betaArcBoundary (Sum.elim c fun _ => c P.betaStart) =
      Sum.elim (H.betaArcBoundary c) 0 := by
  ext (q | k)
  · simp only [betaArcBoundary_apply, Sum.elim_inl]
    exact congrArg (· - c q)
      (H.apply_fingerMoveBetaNext_symm_inl P (f := Sum.elim c fun _ => c P.betaStart) (g := c)
        (by simp) (fun r _ => by simp) q)
  · fin_cases k <;> simp

end Construction

section Corner

variable [DecidableEq Point] {p : Point}

/-! The labellings of the corner finger move, read at the predecessor of an old point, give the
labels of the old predecessor. -/

private theorem fingerMoveAlphaLeft_corner_symm_inl (q : Point) :
    H.fingerMoveAlphaLeft (.corner p) ((H.fingerMoveAlphaNext (.corner p)).symm (Sum.inl q)) =
      Sum.inl (H.alphaLeft (H.alphaNext.symm q)) :=
  H.apply_fingerMoveAlphaNext_symm_inl (.corner p) (g := Sum.inl ∘ H.alphaLeft) (by simp)
    (fun r hr => by simpa using hr) q

private theorem fingerMoveAlphaRight_corner_symm_inl (q : Point) :
    H.fingerMoveAlphaRight (.corner p) ((H.fingerMoveAlphaNext (.corner p)).symm (Sum.inl q)) =
      Sum.inl (H.alphaRight (H.alphaNext.symm q)) :=
  H.apply_fingerMoveAlphaNext_symm_inl (.corner p) (g := Sum.inl ∘ H.alphaRight) (by simp)
    (fun r _ => by simp) q

private theorem fingerMoveBetaLeft_corner_symm_inl (q : Point) :
    H.fingerMoveBetaLeft (.corner p) ((H.fingerMoveBetaNext (.corner p)).symm (Sum.inl q)) =
      Sum.inl (H.betaLeft (H.betaNext.symm q)) :=
  H.apply_fingerMoveBetaNext_symm_inl (.corner p) (g := Sum.inl ∘ H.betaLeft) (by simp)
    (fun r _ => by simp) q

private theorem fingerMoveBetaRight_corner_symm_inl (q : Point) :
    H.fingerMoveBetaRight (.corner p) ((H.fingerMoveBetaNext (.corner p)).symm (Sum.inl q)) =
      Sum.inl (H.betaRight (H.betaNext.symm q)) :=
  H.apply_fingerMoveBetaNext_symm_inl (.corner p) (g := Sum.inl ∘ H.betaRight) (by simp)
    (fun r hr => by simpa using hr) q

/-- **The finger move at a corner.** At a positive crossing `p`, the finger leaving the `α`-arc
starting at `p` through the corner between the two outgoing arcs and across the `β`-arc starting at
`p` is a finger path: it cuts the corner bigon with corners `p` and `Sum.inr 0` out of the corner
region. -/
theorem isFingerPath_corner (hp : H.IsPositiveCrossing p) : H.IsFingerPath (.corner p) where
  alphaLeft_alphaStart_eq_betaRight_betaStart := hp.2.2.1
  alphaStart_mem_alphaLeftCut := Finset.mem_singleton_self p
  alphaStart_notMem_alphaRightCut := Finset.notMem_empty p
  betaStart_notMem_betaLeftCut := Finset.notMem_empty p
  betaStart_mem_betaRightCut := Finset.mem_singleton_self p
  alphaLeft_eq_of_mem_alphaLeftCut hq := by
    rw [FingerPath.corner_alphaLeftCut, Finset.mem_singleton] at hq
    rw [hq, FingerPath.corner_alphaStart]
  alphaRight_eq_of_mem_alphaRightCut hq := absurd hq (Finset.notMem_empty _)
  betaLeft_eq_of_mem_betaLeftCut hq := absurd hq (Finset.notMem_empty _)
  betaRight_eq_of_mem_betaRightCut hq := by
    rw [FingerPath.corner_betaRightCut, Finset.mem_singleton] at hq
    rw [hq, FingerPath.corner_alphaStart, hp.2.2.1]
  crossingCompatible q := by
    rw [isCrossingCompatible_iff, H.fingerMoveAlphaLeft_corner_symm_inl,
      H.fingerMoveAlphaRight_corner_symm_inl, H.fingerMoveBetaLeft_corner_symm_inl,
      H.fingerMoveBetaRight_corner_symm_inl]
    by_cases hq : q = p
    · subst hq
      obtain ⟨h₁, h₂, -, h₄⟩ := hp
      left
      simp [h₁, h₂, h₄]
    · rcases isCrossingCompatible_iff.1 (H.crossingCompatible q) with h | h
      · left
        simpa [hq] using h
      · right
        simpa [hq] using h

end Corner

section Generator

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.IsFingerPath P)

/-- A generator of the original diagram is a generator of the diagram after the finger move,
using neither of the new points. -/
def fingerMoveGenerator (x : H.Generator) : (H.fingerMove hP).Generator :=
  ⟨x.1, fun i => ⟨Sum.inl (x.2 i), (x.2 i).property⟩⟩

@[simp]
theorem fingerMoveGenerator_fst (x : H.Generator) : (H.fingerMoveGenerator hP x).1 = x.1 :=
  (rfl)

/-- The intersection point of `H.fingerMoveGenerator hP x` on the `α`-curve `i` is that of
`x`. -/
@[simp]
theorem fingerMoveGenerator_val (x : H.Generator) (i : Fin n) :
    ((H.fingerMoveGenerator hP x).2 i : Point ⊕ Fin 2) = Sum.inl (x.2 i : Point) :=
  (rfl)

theorem fingerMoveGenerator_injective : Injective (H.fingerMoveGenerator hP) := by
  intro x y h
  refine H.point_injective (funext fun i => ?_)
  have hi := congrArg (fun g : (H.fingerMove hP).Generator => (g.2 i : Point ⊕ Fin 2)) h
  simpa using hi

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem fingerMoveGenerator_inj {x y : H.Generator} :
    H.fingerMoveGenerator hP x = H.fingerMoveGenerator hP y ↔ x = y :=
  (H.fingerMoveGenerator_injective hP).eq_iff

/-- The `0`-chain of an old generator in the new diagram is its old `0`-chain, vanishing at the
new points. -/
@[simp]
theorem generatorChain_fingerMoveGenerator (x : H.Generator) :
    (H.fingerMove hP).generatorChain (H.fingerMoveGenerator hP x) =
      Sum.elim (H.generatorChain x) 0 := by
  ext (q | k) <;> simp [HeegaardIntersectionSystem.generatorChain_apply, fingerMoveGenerator]

/-- The points of an old generator in the new diagram are its old points. -/
theorem point_fingerMoveGenerator (x : H.Generator) :
    (H.fingerMove hP).point (H.fingerMoveGenerator hP x) = Sum.inl ∘ H.point x := by
  ext i
  simp

end Generator

section Domain

variable (P : FingerPath Point)

/-- **The transport of domains along the finger move.** A domain `D` of the original diagram
becomes the domain with the same multiplicities on the old regions, the multiplicity `D(R)` of the
region `R = H.alphaLeft P.alphaStart` of the finger on the piece cut off from it, and
`D(R') + D(S) - D(R)` on the tip, where `R' = H.betaLeft P.betaStart` is the region beyond the
`β`-arc and `S = H.alphaRight P.alphaStart` the region inside the finger. These are the
multiplicities for which the boundary is unchanged: crossing the `α`-curve or the `β`-curve into or
out of the new regions changes the multiplicity as crossing the old arcs did. -/
def fingerMoveDomain : (Region → ℤ) →+ (Region ⊕ Fin 2 → ℤ) where
  toFun D := Sum.elim D
    ![D (H.alphaLeft P.alphaStart),
      D (H.betaLeft P.betaStart) + D (H.alphaRight P.alphaStart) - D (H.alphaLeft P.alphaStart)]
  map_zero' := by
    ext (r | k)
    · rfl
    · fin_cases k <;> simp
  map_add' D E := by
    ext (r | k)
    · rfl
    · fin_cases k
      · simp
      · simp
        ring

@[simp]
theorem fingerMoveDomain_inl (D : Region → ℤ) (r : Region) :
    H.fingerMoveDomain P D (Sum.inl r) = D r :=
  (rfl)

@[simp]
theorem fingerMoveDomain_inr_zero (D : Region → ℤ) :
    H.fingerMoveDomain P D (Sum.inr 0) = D (H.alphaLeft P.alphaStart) :=
  (rfl)

@[simp]
theorem fingerMoveDomain_inr_one (D : Region → ℤ) :
    H.fingerMoveDomain P D (Sum.inr 1) =
      D (H.betaLeft P.betaStart) + D (H.alphaRight P.alphaStart) - D (H.alphaLeft P.alphaStart) :=
  (rfl)

/-- The tip of the finger carries the multiplicity of the region beyond the `β`-arc, lowered by the
coefficient of the `α`-arc of the finger in the boundary: crossing into the tip from beyond the
`β`-arc is crossing the `α`-arc from its left to its right. -/
theorem fingerMoveDomain_inr_one_eq_sub_alphaBoundary (D : Region → ℤ) :
    H.fingerMoveDomain P D (Sum.inr 1) =
      D (H.betaLeft P.betaStart) - H.alphaBoundary D P.alphaStart := by
  rw [fingerMoveDomain_inr_one, alphaBoundary_apply]
  ring

/-- Restricting a transported domain to the old regions recovers it. -/
@[simp]
theorem fingerMoveDomain_comp_inl (D : Region → ℤ) : H.fingerMoveDomain P D ∘ Sum.inl = D :=
  (rfl)

theorem fingerMoveDomain_injective : Injective (H.fingerMoveDomain P) :=
  fun D E h => by simpa using congrArg (· ∘ Sum.inl) h

variable [DecidableEq Point] {P} (hP : H.IsFingerPath P)

/-! A transported domain has the old multiplicity on the side of every old arc: the recorded sides
are sides of the region of the finger, whose multiplicity the cut-off piece carries. -/

private theorem fingerMoveDomain_fingerMoveAlphaLeft_inl (hP : H.IsFingerPath P) (D : Region → ℤ)
    (q : Point) :
    H.fingerMoveDomain P D (H.fingerMoveAlphaLeft P (Sum.inl q)) = D (H.alphaLeft q) := by
  rw [fingerMoveAlphaLeft_inl]
  split_ifs with h
  · rw [fingerMoveDomain_inr_zero, hP.alphaLeft_eq_of_mem_alphaLeftCut h]
  · rfl

private theorem fingerMoveDomain_fingerMoveAlphaRight_inl (hP : H.IsFingerPath P) (D : Region → ℤ)
    (q : Point) :
    H.fingerMoveDomain P D (H.fingerMoveAlphaRight P (Sum.inl q)) = D (H.alphaRight q) := by
  rw [fingerMoveAlphaRight_inl]
  split_ifs with h
  · rw [fingerMoveDomain_inr_zero, hP.alphaRight_eq_of_mem_alphaRightCut h]
  · rfl

private theorem fingerMoveDomain_fingerMoveBetaLeft_inl (hP : H.IsFingerPath P) (D : Region → ℤ)
    (q : Point) :
    H.fingerMoveDomain P D (H.fingerMoveBetaLeft P (Sum.inl q)) = D (H.betaLeft q) := by
  rw [fingerMoveBetaLeft_inl]
  split_ifs with h
  · rw [fingerMoveDomain_inr_zero, hP.betaLeft_eq_of_mem_betaLeftCut h]
  · rfl

private theorem fingerMoveDomain_fingerMoveBetaRight_inl (hP : H.IsFingerPath P) (D : Region → ℤ)
    (q : Point) :
    H.fingerMoveDomain P D (H.fingerMoveBetaRight P (Sum.inl q)) = D (H.betaRight q) := by
  rw [fingerMoveBetaRight_inl]
  split_ifs with h
  · rw [fingerMoveDomain_inr_zero, hP.betaRight_eq_of_mem_betaRightCut h]
  · rfl

/-- The `α`-part of the boundary of a transported domain is the old one, with the coefficient of
the old `α`-arc of the finger on each of the three arcs into which the finger cuts it. -/
theorem alphaBoundary_fingerMove_fingerMoveDomain (D : Region → ℤ) :
    (H.fingerMove hP).alphaBoundary (H.fingerMoveDomain P D) =
      Sum.elim (H.alphaBoundary D) fun _ => H.alphaBoundary D P.alphaStart := by
  ext (q | k)
  · simp only [alphaBoundary_apply, fingerMove_alphaLeft, fingerMove_alphaRight, Sum.elim_inl,
      H.fingerMoveDomain_fingerMoveAlphaLeft_inl hP, H.fingerMoveDomain_fingerMoveAlphaRight_inl hP]
  · fin_cases k
    · simp
      ring
    · simp

/-- The `β`-part of the boundary of a transported domain is the old one, with the coefficient of
the old `β`-arc of the finger on each of the three arcs into which the finger cuts it. -/
theorem betaBoundary_fingerMove_fingerMoveDomain (D : Region → ℤ) :
    (H.fingerMove hP).betaBoundary (H.fingerMoveDomain P D) =
      Sum.elim (H.betaBoundary D) fun _ => H.betaBoundary D P.betaStart := by
  have h := hP.alphaLeft_alphaStart_eq_betaRight_betaStart
  ext (q | k)
  · simp only [betaBoundary_apply, fingerMove_betaLeft, fingerMove_betaRight, Sum.elim_inl,
      H.fingerMoveDomain_fingerMoveBetaLeft_inl hP, H.fingerMoveDomain_fingerMoveBetaRight_inl hP]
  · fin_cases k
    · simp [h]
      ring
    · simp

/-- A domain of the new diagram whose boundary has no corner at the two new points, as read along
the `α`-curve at the second one and along the `β`-curve at the first one, is the transport of its
restriction to the old regions. -/
theorem eq_fingerMoveDomain_of_arcBoundary {D : Region ⊕ Fin 2 → ℤ}
    (hα : (H.fingerMove hP).alphaArcBoundary ((H.fingerMove hP).alphaBoundary D) (Sum.inr 1) = 0)
    (hβ : (H.fingerMove hP).betaArcBoundary ((H.fingerMove hP).betaBoundary D) (Sum.inr 0) = 0) :
    D = H.fingerMoveDomain P (D ∘ Sum.inl) := by
  simp only [Fin.isValue, alphaArcBoundary_apply, fingerMove_alphaNext,
    fingerMoveAlphaNext_symm_inr_one, alphaBoundary_apply, fingerMove_alphaLeft,
    fingerMove_alphaRight, fingerMoveAlphaLeft_inr_zero, fingerMoveAlphaRight_inr_zero,
    fingerMoveAlphaLeft_inr_one, fingerMoveAlphaRight_inr_one, betaArcBoundary_apply,
    fingerMove_betaNext, fingerMoveBetaNext_symm_inr_zero, betaBoundary_apply, fingerMove_betaLeft,
    fingerMove_betaRight, fingerMoveBetaLeft_inl, fingerMoveBetaRight_inl,
    hP.betaStart_notMem_betaLeftCut, hP.betaStart_mem_betaRightCut, ↓reduceIte,
    fingerMoveBetaLeft_inr_zero, fingerMoveBetaRight_inr_zero] at hα hβ
  -- The tip carries `D(R') + D(S) - D(R)` and the cut-off piece `D(R)`.
  have h₁ : D (Sum.inr 1) = D (Sum.inl (H.betaLeft P.betaStart)) +
      D (Sum.inl (H.alphaRight P.alphaStart)) - D (Sum.inl (H.alphaLeft P.alphaStart)) := by
    omega
  have h₀ : D (Sum.inr 0) = D (Sum.inl (H.alphaLeft P.alphaStart)) := by
    omega
  ext (r | k)
  · rfl
  · fin_cases k
    · exact h₀
    · exact h₁

variable {hP} {x y : H.Generator} in
/-- A transported domain connects the old generators `x` and `y` in the new diagram exactly when
it connects them in the old one. -/
theorem isDomainBetween_fingerMove_fingerMoveDomain_iff {D : Region → ℤ} :
    (H.fingerMove hP).IsDomainBetween (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) (H.fingerMoveDomain P D) ↔ H.IsDomainBetween x y D := by
  simp only [isDomainBetween_iff, alphaBoundary_fingerMove_fingerMoveDomain,
    betaBoundary_fingerMove_fingerMoveDomain, alphaArcBoundary_fingerMove_sumElim,
    betaArcBoundary_fingerMove_sumElim, generatorChain_fingerMoveGenerator]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨funext fun q => by simpa using congrFun h₁ (Sum.inl q),
      funext fun q => by simpa using congrFun h₂ (Sum.inl q)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨funext fun q => ?_, funext fun q => ?_⟩ <;> rcases q with q | k <;> simp [h₁, h₂]

variable {hP} {x y : H.Generator} in
/-- A domain of the new diagram connects two old generators exactly when it is the transport of its
restriction to the old regions and that restriction connects them in the old diagram. -/
theorem isDomainBetween_fingerMove_iff {D : Region ⊕ Fin 2 → ℤ} :
    (H.fingerMove hP).IsDomainBetween (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) D ↔
      D = H.fingerMoveDomain P (D ∘ Sum.inl) ∧ H.IsDomainBetween x y (D ∘ Sum.inl) := by
  constructor
  · intro h
    have hD := H.eq_fingerMoveDomain_of_arcBoundary hP
      (by simpa using congrFun (isDomainBetween_iff.mp h).1 (Sum.inr 1))
      (by simpa using congrFun (isDomainBetween_iff.mp h).2 (Sum.inr 0))
    rw [hD] at h
    exact ⟨hD, (H.isDomainBetween_fingerMove_fingerMoveDomain_iff).mp h⟩
  · rintro ⟨hD, h⟩
    rw [hD]
    exact (H.isDomainBetween_fingerMove_fingerMoveDomain_iff).mpr h

variable {hP} in
/-- The `α`- and `β`-parts of the boundary of a transported domain are cycles in the new diagram
exactly when those of the original domain are cycles in the old one. -/
theorem arcBoundary_fingerMove_fingerMoveDomain_eq_zero_iff {Q : Region → ℤ} :
    ((H.fingerMove hP).alphaArcBoundary
          ((H.fingerMove hP).alphaBoundary (H.fingerMoveDomain P Q)) = 0 ∧
        (H.fingerMove hP).betaArcBoundary
          ((H.fingerMove hP).betaBoundary (H.fingerMoveDomain P Q)) = 0) ↔
      H.alphaArcBoundary (H.alphaBoundary Q) = 0 ∧ H.betaArcBoundary (H.betaBoundary Q) = 0 := by
  simp only [alphaBoundary_fingerMove_fingerMoveDomain, betaBoundary_fingerMove_fingerMoveDomain,
    alphaArcBoundary_fingerMove_sumElim, betaArcBoundary_fingerMove_sumElim]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨funext fun q => by simpa using congrFun h₁ (Sum.inl q),
      funext fun q => by simpa using congrFun h₂ (Sum.inl q)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simp [h₁], by simp [h₂]⟩

variable {hP} in
/-- The `α`- and `β`-parts of the boundary of a domain of the new diagram are cycles exactly when
the domain is the transport of its restriction to the old regions and the parts of that restriction
are cycles in the old diagram. -/
theorem arcBoundary_fingerMove_eq_zero_iff {Q : Region ⊕ Fin 2 → ℤ} :
    ((H.fingerMove hP).alphaArcBoundary ((H.fingerMove hP).alphaBoundary Q) = 0 ∧
        (H.fingerMove hP).betaArcBoundary ((H.fingerMove hP).betaBoundary Q) = 0) ↔
      Q = H.fingerMoveDomain P (Q ∘ Sum.inl) ∧
        H.alphaArcBoundary (H.alphaBoundary (Q ∘ Sum.inl)) = 0 ∧
          H.betaArcBoundary (H.betaBoundary (Q ∘ Sum.inl)) = 0 := by
  constructor
  · intro h
    have hQ := H.eq_fingerMoveDomain_of_arcBoundary hP (by rw [h.1]; rfl) (by rw [h.2]; rfl)
    rw [hQ] at h
    exact ⟨hQ, H.arcBoundary_fingerMove_fingerMoveDomain_eq_zero_iff.mp h⟩
  · rintro ⟨hQ, h⟩
    rw [hQ]
    exact H.arcBoundary_fingerMove_fingerMoveDomain_eq_zero_iff.mpr h

variable {hP} in
/-- A transported domain is periodic in the new diagram exactly when it is periodic in the old
one. -/
theorem fingerMoveDomain_mem_periodicDomains_fingerMove_iff {Q : Region → ℤ} :
    H.fingerMoveDomain P Q ∈ (H.fingerMove hP).periodicDomains ↔ Q ∈ H.periodicDomains := by
  rw [mem_periodicDomains_iff, mem_periodicDomains_iff,
    H.arcBoundary_fingerMove_fingerMoveDomain_eq_zero_iff]
  simp only [fingerMove_basepoint, comp_apply, fingerMoveDomain_inl]

variable {hP} in
/-- A domain of the new diagram is periodic exactly when it is the transport of its restriction
to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_fingerMove_iff {Q : Region ⊕ Fin 2 → ℤ} :
    Q ∈ (H.fingerMove hP).periodicDomains ↔
      Q = H.fingerMoveDomain P (Q ∘ Sum.inl) ∧ Q ∘ Sum.inl ∈ H.periodicDomains := by
  rw [mem_periodicDomains_iff, mem_periodicDomains_iff, H.arcBoundary_fingerMove_eq_zero_iff,
    and_left_comm]
  simp only [fingerMove_basepoint, comp_apply]

/-- **The periodic domains are unchanged by a finger move**: transporting domains identifies the
periodic domains of the original diagram with those of the new one. -/
def fingerMovePeriodicDomainsEquiv :
    H.periodicDomains ≃+ (H.fingerMove hP).periodicDomains where
  toFun Q := ⟨H.fingerMoveDomain P Q,
    (H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff).mpr Q.property⟩
  invFun Q := ⟨(Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl,
    ((H.mem_periodicDomains_fingerMove_iff).mp Q.property).2⟩
  left_inv _ := rfl
  right_inv Q := Subtype.ext ((H.mem_periodicDomains_fingerMove_iff).mp Q.property).1.symm
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp]
theorem coe_fingerMovePeriodicDomainsEquiv_apply (Q : H.periodicDomains) :
    (H.fingerMovePeriodicDomainsEquiv hP Q : Region ⊕ Fin 2 → ℤ) = H.fingerMoveDomain P Q :=
  (rfl)

@[simp]
theorem coe_fingerMovePeriodicDomainsEquiv_symm_apply (Q : (H.fingerMove hP).periodicDomains) :
    ((H.fingerMovePeriodicDomainsEquiv hP).symm Q : Region → ℤ) =
      (Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl :=
  (rfl)

/-- A finger move preserves weak admissibility: a nonnegative periodic domain of the new diagram
restricts to a nonnegative periodic domain of the old one. -/
theorem WeaklyAdmissible.fingerMove (h : H.WeaklyAdmissible) :
    (H.fingerMove hP).WeaklyAdmissible := by
  rw [weaklyAdmissible_iff] at h ⊢
  intro Q hQ hQ₀
  obtain ⟨hQeq, hQ'⟩ := (H.mem_periodicDomains_fingerMove_iff).mp hQ
  rw [hQeq, h _ hQ' fun r => hQ₀ (Sum.inl r), map_zero]

variable {H hP} in
/-- **The corner conditions at the new points.** For a domain `D` of the new diagram from `g` to
`g'`, the corner conditions at the two new points, read along the `α`-curve of the finger: the
jumps of `D` across the `α`-arcs ending at `Sum.inr 0` and `Sum.inr 1`, minus those across the
`α`-arcs starting there, are the changes of the `0`-chains of the generators there. -/
theorem IsDomainBetween.fingerMove_corner_eq {g g' : (H.fingerMove hP).Generator}
    {D : Region ⊕ Fin 2 → ℤ} (hD : (H.fingerMove hP).IsDomainBetween g g' D) :
    D (Sum.inr 0) - D (Sum.inl (H.alphaRight P.alphaStart)) -
        (D (Sum.inl (H.betaLeft P.betaStart)) - D (Sum.inr 1)) =
      (H.fingerMove hP).generatorChain g' (Sum.inr 0) -
        (H.fingerMove hP).generatorChain g (Sum.inr 0) ∧
    D (Sum.inl (H.betaLeft P.betaStart)) - D (Sum.inr 1) -
        (D (Sum.inl (H.alphaLeft P.alphaStart)) - D (Sum.inl (H.alphaRight P.alphaStart))) =
      (H.fingerMove hP).generatorChain g' (Sum.inr 1) -
        (H.fingerMove hP).generatorChain g (Sum.inr 1) := by
  have h (k : Fin 2) := congrFun (isDomainBetween_iff.mp hD).1 (Sum.inr k)
  have h0 := h 0
  have h1 := h 1
  simp only [alphaArcBoundary_apply, alphaBoundary_apply, fingerMove_alphaNext,
    fingerMove_alphaLeft, fingerMove_alphaRight, fingerMoveAlphaNext_symm_inr_zero,
    fingerMoveAlphaNext_symm_inr_one, fingerMoveAlphaLeft_inl, fingerMoveAlphaRight_inl,
    hP.alphaStart_mem_alphaLeftCut, hP.alphaStart_notMem_alphaRightCut, ite_true, ite_false,
    fingerMoveAlphaLeft_inr_zero, fingerMoveAlphaRight_inr_zero, fingerMoveAlphaLeft_inr_one,
    fingerMoveAlphaRight_inr_one, Pi.sub_apply] at h0 h1
  exact ⟨h0, h1⟩

end Domain

section Euler

variable [DecidableEq Region] (P : FingerPath Point)

/-- The Euler characteristics of the regions after the finger move along `P`, when the piece cut
off from the region `R = H.alphaLeft P.alphaStart` of the finger has Euler characteristic `e`: the
rest of `R` has `χ(R) + 1 - e`, since cutting along an arc raises the Euler characteristic by one,
the other old regions keep theirs, and the tip is a disc. For the finger move at a corner the
cut-off piece is a bigon, `e = 1`, and `R` keeps its Euler characteristic. -/
def fingerMoveEuler (χ : Region → ℤ) (e : ℤ) : Region ⊕ Fin 2 → ℤ :=
  Sum.elim (χ + Pi.single (H.alphaLeft P.alphaStart) (1 - e)) ![e, 1]

@[simp]
theorem fingerMoveEuler_inl (χ : Region → ℤ) (e : ℤ) (r : Region) :
    H.fingerMoveEuler P χ e (Sum.inl r) =
      χ r + (Pi.single (H.alphaLeft P.alphaStart) (1 - e) : Region → ℤ) r :=
  (rfl)

@[simp]
theorem fingerMoveEuler_inr_zero (χ : Region → ℤ) (e : ℤ) :
    H.fingerMoveEuler P χ e (Sum.inr 0) = e :=
  (rfl)

@[simp]
theorem fingerMoveEuler_inr_one (χ : Region → ℤ) (e : ℤ) :
    H.fingerMoveEuler P χ e (Sum.inr 1) = 1 :=
  (rfl)

/-- On the old regions, the Euler characteristic term of a domain `D` changes by `(1 - e) D(R)`:
the rest of the region `R` of the finger is the only old region whose Euler characteristic
changes. -/
private theorem sum_fingerMoveEuler_inl_mul [Fintype Region] (χ : Region → ℤ) (e : ℤ)
    (D : Region → ℤ) :
    ∑ r, (H.fingerMoveEuler P χ e (Sum.inl r) : ℚ) * D r =
      ∑ r, (χ r : ℚ) * D r + (1 - e) * D (H.alphaLeft P.alphaStart) := by
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

end Euler

section MaslovIndex

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.IsFingerPath P)

/-- At an old point the point measure of a transported domain is the old one. -/
theorem pointMeasure_fingerMove_fingerMoveDomain_inl (D : Region → ℤ) (q : Point) :
    (H.fingerMove hP).pointMeasure (H.fingerMoveDomain P D) (Sum.inl q) =
      H.pointMeasure D q := by
  have hL : H.fingerMoveDomain P D
      (H.fingerMoveAlphaLeft P ((H.fingerMoveAlphaNext P).symm (Sum.inl q))) =
        D (H.alphaLeft (H.alphaNext.symm q)) :=
    H.apply_fingerMoveAlphaNext_symm_inl P (f := H.fingerMoveDomain P D ∘ H.fingerMoveAlphaLeft P)
      (g := D ∘ H.alphaLeft) (by simp)
      (fun r _ => H.fingerMoveDomain_fingerMoveAlphaLeft_inl hP D r) q
  have hR : H.fingerMoveDomain P D
      (H.fingerMoveAlphaRight P ((H.fingerMoveAlphaNext P).symm (Sum.inl q))) =
        D (H.alphaRight (H.alphaNext.symm q)) :=
    H.apply_fingerMoveAlphaNext_symm_inl P (f := H.fingerMoveDomain P D ∘ H.fingerMoveAlphaRight P)
      (g := D ∘ H.alphaRight) (by simp)
      (fun r _ => H.fingerMoveDomain_fingerMoveAlphaRight_inl hP D r) q
  rw [pointMeasure_apply, pointMeasure_apply, fingerMove_alphaNext, fingerMove_alphaLeft,
    fingerMove_alphaRight, hL, hR, H.fingerMoveDomain_fingerMoveAlphaLeft_inl hP,
    H.fingerMoveDomain_fingerMoveAlphaRight_inl hP]

/-- At each new point the point measure of a transported domain, the average of its multiplicities
in the four corners there, is `(D(R') + D(S)) / 2`. The corners are `R'`, `S`, the tip, with
multiplicity `D(R') + D(S) - D(R)`, and one corner with multiplicity `D(R)`: the cut-off piece at
`Sum.inr 0` and the rest of `R` at `Sum.inr 1`. -/
theorem pointMeasure_fingerMove_fingerMoveDomain_inr (D : Region → ℤ) (k : Fin 2) :
    (H.fingerMove hP).pointMeasure (H.fingerMoveDomain P D) (Sum.inr k) =
      ((D (H.betaLeft P.betaStart) : ℚ) + D (H.alphaRight P.alphaStart)) / 2 := by
  fin_cases k <;>
    simp [pointMeasure_apply, hP.alphaStart_mem_alphaLeftCut,
      hP.alphaStart_notMem_alphaRightCut] <;> ring

/-- The point measure of a transported domain at an old generator is the old one. -/
theorem generatorPointMeasure_fingerMove_fingerMoveGenerator (x : H.Generator)
    (D : Region → ℤ) :
    (H.fingerMove hP).generatorPointMeasure (H.fingerMoveGenerator hP x)
        (H.fingerMoveDomain P D) = H.generatorPointMeasure x D := by
  simp only [generatorPointMeasure_apply, HeegaardIntersectionSystem.point_apply,
    fingerMoveGenerator_val, H.pointMeasure_fingerMove_fingerMoveDomain_inl hP]

variable [DecidableEq Region] [Fintype Point] [Fintype Region]

/-- The Euler measure of a transported domain is the old one: the cut and the tip add
`D(R') + D(S)` to the Euler characteristic term, and the two new points take it away again in
point measure. -/
theorem eulerMeasure_fingerMove_fingerMoveDomain (χ : Region → ℤ) (e : ℤ) (D : Region → ℤ) :
    (H.fingerMove hP).eulerMeasure (H.fingerMoveEuler P χ e) (H.fingerMoveDomain P D) =
      H.eulerMeasure χ D := by
  rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fingerMoveDomain_inl, H.sum_fingerMoveEuler_inl_mul]
  simp [H.pointMeasure_fingerMove_fingerMoveDomain_inl hP,
    H.pointMeasure_fingerMove_fingerMoveDomain_inr hP, Fin.sum_univ_two]
  ring

/-- **The Maslov index is unchanged by a finger move**: a transported domain between old
generators has the Maslov index of the original domain. -/
theorem maslovIndex_fingerMove_fingerMoveDomain (χ : Region → ℤ) (e : ℤ) (x y : H.Generator)
    (D : Region → ℤ) :
    (H.fingerMove hP).maslovIndex (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) (H.fingerMoveDomain P D) = H.maslovIndex χ x y D := by
  rw [maslovIndex_apply, maslovIndex_apply, H.eulerMeasure_fingerMove_fingerMoveDomain hP,
    H.generatorPointMeasure_fingerMove_fingerMoveGenerator hP,
    H.generatorPointMeasure_fingerMove_fingerMoveGenerator hP]

/-- The periodic Maslov indices at an old generator are unchanged by a finger move. -/
theorem periodicMaslovIndices_fingerMove (χ : Region → ℤ) (e : ℤ) (x : H.Generator) :
    (H.fingerMove hP).periodicMaslovIndices (H.fingerMoveEuler P χ e)
        (H.fingerMoveGenerator hP x) = H.periodicMaslovIndices χ x := by
  ext q
  simp only [mem_periodicMaslovIndices_iff]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨hQeq, hQ'⟩ := (H.mem_periodicDomains_fingerMove_iff).mp hQ
    exact ⟨_, hQ', by
      rw [hQeq, H.maslovIndex_fingerMove_fingerMoveDomain hP, fingerMoveDomain_comp_inl]⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨_, (H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff).mpr hQ,
      H.maslovIndex_fingerMove_fingerMoveDomain hP ..⟩

variable {χ : Region → ℤ} {e : ℤ} {x : H.Generator}

/-- A finger move preserves weak admissibility at an old generator. -/
theorem WeaklyAdmissibleAt.fingerMove (h : H.WeaklyAdmissibleAt χ x) :
    (H.fingerMove hP).WeaklyAdmissibleAt (H.fingerMoveEuler P χ e)
      (H.fingerMoveGenerator hP x) := by
  rw [weaklyAdmissibleAt_iff] at h ⊢
  intro Q hQ hμ hQ₀
  obtain ⟨hQeq, hQ'⟩ := (H.mem_periodicDomains_fingerMove_iff).mp hQ
  rw [hQeq, H.maslovIndex_fingerMove_fingerMoveDomain hP] at hμ
  rw [hQeq, h _ hQ' hμ fun r => hQ₀ (Sum.inl r), map_zero]

/-- A finger move preserves strong admissibility at an old generator. -/
theorem StronglyAdmissible.fingerMove (h : H.StronglyAdmissible χ x) :
    (H.fingerMove hP).StronglyAdmissible (H.fingerMoveEuler P χ e)
      (H.fingerMoveGenerator hP x) := by
  rw [stronglyAdmissible_iff] at h ⊢
  intro Q hQ hQ₀ hμ
  obtain ⟨hQeq, hQ'⟩ := (H.mem_periodicDomains_fingerMove_iff).mp hQ
  rw [hQeq, H.maslovIndex_fingerMove_fingerMoveDomain hP] at hμ ⊢
  obtain ⟨r, hr⟩ := h _ hQ' (fun h0 => hQ₀ (by rw [hQeq, h0, map_zero])) hμ
  exact ⟨Sum.inl r, hr⟩

end MaslovIndex

section RelativeGrading

variable [DecidableEq Point] [DecidableEq Region] [Fintype Point] [Fintype Region]
  [Fintype Basepoint] {P : FingerPath Point} (hP : H.IsFingerPath P) {χ : Region → ℤ} {e : ℤ}

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.coe_relativeGrading_eq` in the old diagram, a finger
move does not change the relative grading of two old generators, modulo the periodic Maslov
indices at the source. -/
theorem coe_relativeGrading_fingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (x y : H.Generator) :
    ((H.fingerMove hP).relativeGrading (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) : ℚ ⧸ H.periodicMaslovIndices χ x) =
      H.relativeGrading χ x y :=
  -- Every domain of the new diagram between old generators is a transport.
  coe_relativeGrading_eq_of_forall_isDomainBetween hself
    (fun ⟨_, hD⟩ => ⟨_, H.isDomainBetween_fingerMove_fingerMoveDomain_iff.mpr hD⟩) fun D' hD' => by
      obtain ⟨hD'eq, hD'old⟩ := H.isDomainBetween_fingerMove_iff.mp hD'
      refine ⟨_, hD'old, ?_⟩
      rw [hD'eq, H.maslovIndex_fingerMove_fingerMoveDomain hP]
      simp

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_eq` in the old diagram, a finger
move does not change the relative grading of two old generators. -/
theorem relativeGrading_fingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    {x : H.Generator} (hper : ∀ Q ∈ H.periodicDomains, H.maslovIndex χ x x Q = 0)
    (y : H.Generator) :
    (H.fingerMove hP).relativeGrading (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
      (H.fingerMoveGenerator hP y) = H.relativeGrading χ x y :=
  coe_injective_of_forall_maslovIndex_eq_zero hper
    (H.coe_relativeGrading_fingerMove hP (e := e) hself x y)

end RelativeGrading

end HeegaardRegionSystem

end TauCeti
