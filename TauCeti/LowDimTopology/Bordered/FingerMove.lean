/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Domain
public import TauCeti.Logic.Equiv.Sum
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Finger moves of a bordered Heegaard diagram

Lipshitz, Ozsváth and Thurston make a bordered Heegaard diagram admissible by isotoping its
`α`-curves away from the boundary, winding them along dual curves as Ozsváth and Szabó do for
closed diagrams. The local step of such an isotopy is the *finger move*: a small finger of an
`α`-segment is pushed through a region `R` and across one of the `β`-arcs on the boundary of `R`,
meeting it in two new points. This file performs the finger move on the incidence data
`TauCeti.BorderedHeegaardRegionSystem` (`TauCeti.BorderedHeegaardRegionSystem.fingerMove`), as
`TauCeti.LowDimTopology.Heegaard.FingerMove` does for closed diagrams, and shows that it changes
neither the periodic nor the provincial periodic domains, so that it preserves admissibility and
provincial admissibility.

**The data of the move.** A finger path (`TauCeti.BorderedHeegaardRegionSystem.FingerPath`)
names the `α`-segment starting at a node `a` from which the finger leaves, into the region `R` to
its left, and the `β`-arc starting at a point `b` which it crosses, having `R` to its right. The
node `a` is an intersection point or the boundary node of an `α`-arc, whose segment is the initial
segment of the arc. The finger runs through `R` and cuts it into two pieces: the piece containing
the corners of `R` at `a` and at `b`, and the rest of `R`. The first piece is recorded by the old
sides of segments and the intervals of the boundary `∂Σ` that it contains: one set of nodes for
each side of the `α`-segments, one set of points for each side of the `β`-arcs, and one set of
boundary intervals. For these data to describe a cut of `R`
(`TauCeti.BorderedHeegaardRegionSystem.IsFingerPath`), the recorded sides and intervals must lie
in `R`, and the relabelled sides must still meet consistently at every old crossing and at both
ends of every `α`-arc. When the `β`-arc follows the `α`-segment at a corner of `R` at a positive
crossing `p`, the cut-off piece is the corner bigon between them
(`TauCeti.BorderedHeegaardRegionSystem.FingerPath.corner`): this is the finger move at a corner,
which is a finger path (`TauCeti.BorderedHeegaardRegionSystem.isFingerPath_corner`).

**The new diagram.** The finger crosses the `β`-arc in the new points `Sum.inr 0` and then
`Sum.inr 1`, which follow `a` along its `α`-curve and `b` along its `β`-circle; they lie on the
`α`-curve of `a`, so the arcs, their ends and the pointed matched circle are unchanged. The
nodes of the new diagram are `(Point ⊕ Fin 2) ⊕ Arc`; reordered by
`TauCeti.BorderedHeegaardRegionSystem.fingerMoveNodeEquiv` as `(Point ⊕ Arc) ⊕ Fin 2`, the new
successor along the `α`-curves splices the two new points after `a` into the old one, as for
closed diagrams. The cut-off piece of `R` is the new region `Sum.inr 0`, and the label `Sum.inl R`
now stands for the rest of `R`. The tip of the finger beyond the `β`-arc is the bigon `Sum.inr 1`,
cut out of the region `R'` to the left of the `β`-arc, and the inside of the finger belongs to the
region `S` to the right of the `α`-segment.

The old generators are generators of the new diagram, with the same occupied arcs
(`TauCeti.BorderedHeegaardRegionSystem.fingerMoveGenerator`). A domain `D` of the old diagram is
transported (`TauCeti.BorderedHeegaardRegionSystem.fingerMoveDomain`) to the domain with the same
multiplicities on the old regions, `D(R)` on the cut-off piece and `D(R') + D(S) - D(R)` on the
tip. Its boundary is the old boundary, cut along the new arcs, and its multiplicities along `∂Σ`
are the old ones, so:

* a domain of the new diagram connects two old generators exactly when it is the transport of its
  restriction to the old regions and that restriction connects them in the old diagram
  (`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_fingerMove_iff`), and the border class is
  unchanged (`TauCeti.BorderedHeegaardRegionSystem.borderClass_fingerMove_fingerMoveDomain`);
* the periodic and the provincial periodic domains of the two diagrams correspond under transport
  (`TauCeti.BorderedHeegaardRegionSystem.fingerMovePeriodicDomainsEquiv`,
  `TauCeti.BorderedHeegaardRegionSystem.fingerMoveProvincialPeriodicDomainsEquiv`).

Every (provincial) periodic domain of the new diagram restricts to one of the old diagram with the
same coefficients on the old regions, so admissibility and provincial admissibility pass to the
new diagram (`TauCeti.BorderedHeegaardRegionSystem.Admissible.fingerMove`,
`TauCeti.BorderedHeegaardRegionSystem.ProvinciallyAdmissible.fingerMove`). The argument does not
run backwards: the coefficient `P(R') + P(S) - P(R)` of a transported periodic domain on the tip
can be negative while its old coefficients are not.

These are the moves whose iteration winds an `α`-curve along a dual curve; the transport of
periodic domains is the input that `TauCeti.LowDimTopology.Bordered.Winding` takes as a
hypothesis. Only fingers of `α`-segments across `β`-arcs having the finger's region to their right
are constructed here; the move across a `β`-arc having it on its left is in
`TauCeti.LowDimTopology.Bordered.FingerMove.Left`.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.IsPositiveCrossing`: the crossing at `p` has the local
  orientation in which the outgoing `α`-segment and `β`-arc bound a common corner on the left of
  the `α`-segment.
* `TauCeti.BorderedHeegaardRegionSystem.FingerPath`: the segments of a finger move and the cut it
  makes.
* `TauCeti.BorderedHeegaardRegionSystem.IsFingerPath`: these data describe a cut of the region of
  the finger.
* `TauCeti.BorderedHeegaardRegionSystem.fingerMove`: the finger move along a finger path.
* `TauCeti.BorderedHeegaardRegionSystem.fingerMoveGenerator`: an old generator in the new diagram.
* `TauCeti.BorderedHeegaardRegionSystem.fingerMoveDomain`: the transport of domains.
* `TauCeti.BorderedHeegaardRegionSystem.fingerMovePeriodicDomainsEquiv` and
  `TauCeti.BorderedHeegaardRegionSystem.fingerMoveProvincialPeriodicDomainsEquiv`: the
  identifications of the periodic and of the provincial periodic domains.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.isFingerPath_corner`: the finger move at a positive
  crossing.
* `TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_fingerMove_iff`: domains between old
  generators.
* `TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_fingerMove_iff` and
  `TauCeti.BorderedHeegaardRegionSystem.mem_provincialPeriodicDomains_fingerMove_iff`: periodic and
  provincial periodic domains.
* `TauCeti.BorderedHeegaardRegionSystem.Admissible.fingerMove` and
  `TauCeti.BorderedHeegaardRegionSystem.ProvinciallyAdmissible.fingerMove`: admissibility and
  provincial admissibility are preserved.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §4.4:
  admissibility and provincial admissibility of bordered Heegaard diagrams, achieved by isotopies
  of the `α`-curves.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains)
  and §5 (winding a curve to make a diagram admissible).
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

open Function

section Construction

/-- The crossing at `p` has the first of the two local orientations allowed by
`TauCeti.HeegaardRegionSystem.IsCrossingCompatible`: the region to the left of the `α`-segment
starting at `p` is the region to the right of the `β`-arc starting at `p`, and the other three
corners are placed accordingly. For the orientation of the surface in which the left of an oriented
curve is its counterclockwise side, the oriented `β`-circle crosses the oriented `α`-curve from
right to left. -/
def IsPositiveCrossing (p : Point) : Prop :=
  H.alphaLeft (H.alphaNext.symm (.inl p)) = H.betaLeft p ∧
    H.alphaRight (H.alphaNext.symm (.inl p)) = H.betaLeft (H.betaNext.symm p) ∧
      H.alphaLeft (.inl p) = H.betaRight p ∧
        H.alphaRight (.inl p) = H.betaRight (H.betaNext.symm p)

theorem isPositiveCrossing_iff {p : Point} :
    H.IsPositiveCrossing p ↔
      H.alphaLeft (H.alphaNext.symm (.inl p)) = H.betaLeft p ∧
        H.alphaRight (H.alphaNext.symm (.inl p)) = H.betaLeft (H.betaNext.symm p) ∧
          H.alphaLeft (.inl p) = H.betaRight p ∧
            H.alphaRight (.inl p) = H.betaRight (H.betaNext.symm p) :=
  Iff.rfl

/-- The data of a finger move on a bordered Heegaard diagram with `n` boundary points: the finger
leaves the `α`-segment starting at the node `alphaStart` into the region `R` to its left and
crosses the `β`-arc starting at `betaStart`, cutting `R` into two pieces. The five sets record the
piece containing the corners of `R` at `alphaStart` and at `betaStart`: the old segments whose
left, respectively right, side lies in it, and the intervals of the boundary beside it. The first
parts of the two arcs of the finger, up to the finger, are recorded by `alphaStart` in
`alphaLeftCut` and `betaStart` in `betaRightCut`. Whether these data describe such a cut is
`TauCeti.BorderedHeegaardRegionSystem.IsFingerPath`. -/
@[ext]
structure FingerPath (Point : Type w) (Arc : Type u) (n : ℕ) where
  /-- The starting node of the `α`-segment from which the finger leaves. -/
  alphaStart : Point ⊕ Arc
  /-- The starting point of the `β`-arc across which the finger is pushed. -/
  betaStart : Point
  /-- The `α`-segments, by their starting nodes, whose left side lies in the cut-off piece. -/
  alphaLeftCut : Finset (Point ⊕ Arc)
  /-- The `α`-segments, by their starting nodes, whose right side lies in the cut-off piece. -/
  alphaRightCut : Finset (Point ⊕ Arc)
  /-- The `β`-arcs, by their starting points, whose left side lies in the cut-off piece. -/
  betaLeftCut : Finset Point
  /-- The `β`-arcs, by their starting points, whose right side lies in the cut-off piece. -/
  betaRightCut : Finset Point
  /-- The intervals of the boundary beside the cut-off piece. -/
  borderCut : Finset (Fin (n + 1))

/-- The finger path through the corner at the intersection point `p`: the finger leaves the
`α`-segment starting at `p` and crosses the `β`-arc starting at `p`, so the cut-off piece is the
corner bigon between them, bounded by their first parts only. -/
@[expose, simps]
def FingerPath.corner (p : Point) : FingerPath Point Arc n :=
  ⟨.inl p, p, {.inl p}, ∅, ∅, {p}, ∅⟩

/-- The nodes of the `α`-curves after a finger move, the old intersection points, the two new
points and the boundary nodes of the arcs, reordered with the two new points last by
`Equiv.sumRightComm`. -/
def fingerMoveNodeEquiv : (Point ⊕ Fin 2) ⊕ Arc ≃ (Point ⊕ Arc) ⊕ Fin 2 :=
  Equiv.sumRightComm Point (Fin 2) Arc

/-- An old node, as a node of the diagram after a finger move. -/
def fingerMoveNode : Point ⊕ Arc → (Point ⊕ Fin 2) ⊕ Arc :=
  Sum.map Sum.inl id

theorem fingerMoveNode_inl (q : Point) :
    (fingerMoveNode (.inl q) : (Point ⊕ Fin 2) ⊕ Arc) = .inl (.inl q) :=
  (rfl)

theorem fingerMoveNode_inr (a : Arc) :
    (fingerMoveNode (.inr a) : (Point ⊕ Fin 2) ⊕ Arc) = .inr a :=
  (rfl)

theorem fingerMoveNode_injective :
    Injective (fingerMoveNode : Point ⊕ Arc → (Point ⊕ Fin 2) ⊕ Arc) :=
  Sum.map_injective.2 ⟨Sum.inl_injective, injective_id⟩

@[simp]
theorem fingerMoveNodeEquiv_fingerMoveNode (v : Point ⊕ Arc) :
    fingerMoveNodeEquiv (fingerMoveNode v : (Point ⊕ Fin 2) ⊕ Arc) = .inl v := by
  rcases v with q | a <;> rfl

@[simp]
theorem fingerMoveNodeEquiv_inl_inl (q : Point) :
    fingerMoveNodeEquiv (.inl (.inl q) : (Point ⊕ Fin 2) ⊕ Arc) = .inl (.inl q) :=
  (rfl)

@[simp]
theorem fingerMoveNodeEquiv_inr (a : Arc) :
    fingerMoveNodeEquiv (.inr a : (Point ⊕ Fin 2) ⊕ Arc) = .inl (.inr a) :=
  (rfl)

@[simp]
theorem fingerMoveNodeEquiv_inl_inr (k : Fin 2) :
    fingerMoveNodeEquiv (.inl (.inr k) : (Point ⊕ Fin 2) ⊕ Arc) = .inr k :=
  (rfl)

@[simp]
theorem fingerMoveNodeEquiv_symm_inl (v : Point ⊕ Arc) :
    fingerMoveNodeEquiv.symm (.inl v) = (fingerMoveNode v : (Point ⊕ Fin 2) ⊕ Arc) := by
  rw [Equiv.symm_apply_eq, fingerMoveNodeEquiv_fingerMoveNode]

@[simp]
theorem fingerMoveNodeEquiv_symm_inr (k : Fin 2) :
    fingerMoveNodeEquiv.symm (.inr k) = (.inl (.inr k) : (Point ⊕ Fin 2) ⊕ Arc) :=
  (rfl)

variable (P : FingerPath Point Arc n)

/-- The region beside each interval of the boundary after the finger move along `P`: the cut-off
piece `Sum.inr 0` for the intervals of `P.borderCut` and the old region for the others. -/
def fingerMoveBorderRegion (i : Fin (n + 1)) : Region ⊕ Fin 2 :=
  if i ∈ P.borderCut then .inr 0 else .inl (H.borderRegion i)

theorem fingerMoveBorderRegion_apply (i : Fin (n + 1)) :
    H.fingerMoveBorderRegion P i =
      if i ∈ P.borderCut then .inr 0 else .inl (H.borderRegion i) :=
  (rfl)

variable [DecidableEq Point]

/-- The successor along the `β`-circles after the finger move along `P`: the two new points
`Sum.inr 0` and then `Sum.inr 1` follow the start of the `β`-arc of the finger. -/
def fingerMoveBetaNext : Equiv.Perm (Point ⊕ Fin 2) :=
  Equiv.Perm.sumCongr H.betaNext 1 * Equiv.swap (Sum.inl P.betaStart) (Sum.inr 1) *
    Equiv.swap (Sum.inl P.betaStart) (Sum.inr 0)

/-- The successor along the `β`-circles after the finger move splices the two new points into the
old successor after the start of the `β`-arc of the finger. -/
theorem fingerMoveBetaNext_def :
    H.fingerMoveBetaNext P =
      Equiv.Perm.sumCongr H.betaNext 1 * Equiv.swap (Sum.inl P.betaStart) (Sum.inr 1) *
        Equiv.swap (Sum.inl P.betaStart) (Sum.inr 0) :=
  (rfl)

/-- The region to the left of each `β`-arc after the finger move along `P`: the cut-off piece
`Sum.inr 0` for the old arcs of `P.betaLeftCut`, the old region for the other old arcs, the tip
between the two new points, and the region beyond the `β`-arc after them. -/
def fingerMoveBetaLeft : Point ⊕ Fin 2 → Region ⊕ Fin 2 :=
  Sum.elim (fun q => if q ∈ P.betaLeftCut then .inr 0 else .inl (H.betaLeft q))
    ![.inr 1, .inl (H.betaLeft P.betaStart)]

/-- The region to the right of each `β`-arc after the finger move along `P`: the cut-off piece
`Sum.inr 0` for the old arcs of `P.betaRightCut`, the old region for the other old arcs, the inside
of the finger between the two new points, and the rest of the region of the finger after them. -/
def fingerMoveBetaRight : Point ⊕ Fin 2 → Region ⊕ Fin 2 :=
  Sum.elim (fun q => if q ∈ P.betaRightCut then .inr 0 else .inl (H.betaRight q))
    ![.inl (H.alphaRight P.alphaStart), .inl (H.betaRight P.betaStart)]

@[simp]
theorem fingerMoveBetaLeft_inl (q : Point) :
    H.fingerMoveBetaLeft P (.inl q) =
      if q ∈ P.betaLeftCut then .inr 0 else .inl (H.betaLeft q) :=
  (rfl)

@[simp]
theorem fingerMoveBetaLeft_inr_zero : H.fingerMoveBetaLeft P (.inr 0) = .inr 1 :=
  (rfl)

@[simp]
theorem fingerMoveBetaLeft_inr_one :
    H.fingerMoveBetaLeft P (.inr 1) = .inl (H.betaLeft P.betaStart) :=
  (rfl)

@[simp]
theorem fingerMoveBetaRight_inl (q : Point) :
    H.fingerMoveBetaRight P (.inl q) =
      if q ∈ P.betaRightCut then .inr 0 else .inl (H.betaRight q) :=
  (rfl)

@[simp]
theorem fingerMoveBetaRight_inr_zero :
    H.fingerMoveBetaRight P (.inr 0) = .inl (H.alphaRight P.alphaStart) :=
  (rfl)

@[simp]
theorem fingerMoveBetaRight_inr_one :
    H.fingerMoveBetaRight P (.inr 1) = .inl (H.betaRight P.betaStart) :=
  (rfl)

@[simp]
theorem fingerMoveBetaNext_inl_betaStart :
    H.fingerMoveBetaNext P (.inl P.betaStart) = .inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_self H.betaNext P.betaStart

@[simp]
theorem fingerMoveBetaNext_inr_zero : H.fingerMoveBetaNext P (.inr 0) = .inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_zero H.betaNext P.betaStart

@[simp]
theorem fingerMoveBetaNext_inr_one :
    H.fingerMoveBetaNext P (.inr 1) = .inl (H.betaNext P.betaStart) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_one H.betaNext P.betaStart

@[simp]
theorem fingerMoveBetaNext_inl_of_ne {q : Point} (hq : q ≠ P.betaStart) :
    H.fingerMoveBetaNext P (.inl q) = .inl (H.betaNext q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_of_ne H.betaNext P.betaStart hq

@[simp]
theorem fingerMoveBetaNext_symm_inr_zero :
    (H.fingerMoveBetaNext P).symm (.inr 0) = .inl P.betaStart :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_zero H.betaNext P.betaStart

@[simp]
theorem fingerMoveBetaNext_symm_inr_one :
    (H.fingerMoveBetaNext P).symm (.inr 1) = .inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_one H.betaNext P.betaStart

@[simp]
theorem fingerMoveBetaNext_symm_inl_betaNext_betaStart :
    (H.fingerMoveBetaNext P).symm (.inl (H.betaNext P.betaStart)) = .inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_apply_self H.betaNext P.betaStart

@[simp]
theorem fingerMoveBetaNext_symm_inl_of_ne {q : Point} (hq : q ≠ H.betaNext P.betaStart) :
    (H.fingerMoveBetaNext P).symm (.inl q) = .inl (H.betaNext.symm q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_of_ne H.betaNext P.betaStart hq

/-- A labelling `f` of the new points that agrees with a labelling `f₀` of the old points on the
old points other than the start of the `β`-arc of the finger, and gives the second new point the
label of that start, reads at the new predecessor along the `β`-circles of an old point the label
of its old predecessor. -/
theorem apply_fingerMoveBetaNext_symm_inl {X : Type*} {f : Point ⊕ Fin 2 → X} {f₀ : Point → X}
    (h₁ : f (.inr 1) = f₀ P.betaStart) (hne : ∀ q, q ≠ P.betaStart → f (.inl q) = f₀ q)
    (q : Point) : f ((H.fingerMoveBetaNext P).symm (.inl q)) = f₀ (H.betaNext.symm q) :=
  Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.betaNext P.betaStart h₁ hne q

variable [DecidableEq Arc]

/-- The successor along the `α`-curves after the finger move along `P`: with the nodes reordered
by `TauCeti.BorderedHeegaardRegionSystem.fingerMoveNodeEquiv`, the two new points `Sum.inr 0` and
then `Sum.inr 1` follow the start of the `α`-segment of the finger. -/
def fingerMoveAlphaNext : Equiv.Perm ((Point ⊕ Fin 2) ⊕ Arc) :=
  fingerMoveNodeEquiv.symm.permCongr
    (Equiv.Perm.sumCongr H.alphaNext 1 * Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 1) *
      Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 0))

/-- The successor along the `α`-curves after the finger move is the splice of the two new points
after the start of the `α`-segment of the finger, transported to the new nodes. -/
theorem fingerMoveAlphaNext_def :
    H.fingerMoveAlphaNext P =
      fingerMoveNodeEquiv.symm.permCongr
        (Equiv.Perm.sumCongr H.alphaNext 1 * Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 1) *
          Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 0)) :=
  (rfl)

/-- The successor along the `α`-curves after the finger move splices the two new points into the
old successor after the start of the `α`-segment of the finger. -/
theorem fingerMoveAlphaNext_apply (w : (Point ⊕ Fin 2) ⊕ Arc) :
    H.fingerMoveAlphaNext P w =
      fingerMoveNodeEquiv.symm ((Equiv.Perm.sumCongr H.alphaNext (1 : Equiv.Perm (Fin 2)) *
        Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 1) *
          Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 0) : Equiv.Perm ((Point ⊕ Arc) ⊕ Fin 2))
            (fingerMoveNodeEquiv w)) :=
  (rfl)

/-- The predecessor along the `α`-curves after the finger move, read on the reordered nodes. -/
theorem fingerMoveAlphaNext_symm_apply (w : (Point ⊕ Fin 2) ⊕ Arc) :
    (H.fingerMoveAlphaNext P).symm w =
      fingerMoveNodeEquiv.symm ((Equiv.Perm.sumCongr H.alphaNext (1 : Equiv.Perm (Fin 2)) *
        Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 1) *
          Equiv.swap (Sum.inl P.alphaStart) (Sum.inr 0) : Equiv.Perm ((Point ⊕ Arc) ⊕ Fin 2)).symm
            (fingerMoveNodeEquiv w)) := by
  rw [Equiv.symm_apply_eq, fingerMoveAlphaNext_apply]
  simp

/-- The region to the left of each `α`-segment after the finger move along `P`, read on the
reordered nodes: the cut-off piece `Sum.inr 0` for the old segments of `P.alphaLeftCut`, the old
region for the other old segments, the region beyond the `β`-arc around the tip, and the rest of
the region of the finger on the way back. -/
def fingerMoveAlphaLeft : (Point ⊕ Fin 2) ⊕ Arc → Region ⊕ Fin 2 :=
  Sum.elim (fun v => if v ∈ P.alphaLeftCut then .inr 0 else .inl (H.alphaLeft v))
    ![.inl (H.betaLeft P.betaStart), .inl (H.alphaLeft P.alphaStart)] ∘ fingerMoveNodeEquiv

/-- The region to the right of each `α`-segment after the finger move along `P`, read on the
reordered nodes: the cut-off piece `Sum.inr 0` for the old segments of `P.alphaRightCut`, the old
region for the other old segments, the tip around the tip, and the inside of the finger on the way
back. -/
def fingerMoveAlphaRight : (Point ⊕ Fin 2) ⊕ Arc → Region ⊕ Fin 2 :=
  Sum.elim (fun v => if v ∈ P.alphaRightCut then .inr 0 else .inl (H.alphaRight v))
    ![.inr 1, .inl (H.alphaRight P.alphaStart)] ∘ fingerMoveNodeEquiv

@[simp]
theorem fingerMoveAlphaLeft_fingerMoveNode (v : Point ⊕ Arc) :
    H.fingerMoveAlphaLeft P (fingerMoveNode v) =
      if v ∈ P.alphaLeftCut then .inr 0 else .inl (H.alphaLeft v) := by
  simp [fingerMoveAlphaLeft]

@[simp]
theorem fingerMoveAlphaLeft_inl_inl (q : Point) :
    H.fingerMoveAlphaLeft P (.inl (.inl q)) =
      if .inl q ∈ P.alphaLeftCut then .inr 0 else .inl (H.alphaLeft (.inl q)) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaLeft_inr (a : Arc) :
    H.fingerMoveAlphaLeft P (.inr a) =
      if .inr a ∈ P.alphaLeftCut then .inr 0 else .inl (H.alphaLeft (.inr a)) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaLeft_inl_inr_zero :
    H.fingerMoveAlphaLeft P (.inl (.inr 0)) = .inl (H.betaLeft P.betaStart) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaLeft_inl_inr_one :
    H.fingerMoveAlphaLeft P (.inl (.inr 1)) = .inl (H.alphaLeft P.alphaStart) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaRight_fingerMoveNode (v : Point ⊕ Arc) :
    H.fingerMoveAlphaRight P (fingerMoveNode v) =
      if v ∈ P.alphaRightCut then .inr 0 else .inl (H.alphaRight v) := by
  simp [fingerMoveAlphaRight]

@[simp]
theorem fingerMoveAlphaRight_inl_inl (q : Point) :
    H.fingerMoveAlphaRight P (.inl (.inl q)) =
      if .inl q ∈ P.alphaRightCut then .inr 0 else .inl (H.alphaRight (.inl q)) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaRight_inr (a : Arc) :
    H.fingerMoveAlphaRight P (.inr a) =
      if .inr a ∈ P.alphaRightCut then .inr 0 else .inl (H.alphaRight (.inr a)) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaRight_inl_inr_zero : H.fingerMoveAlphaRight P (.inl (.inr 0)) = .inr 1 :=
  (rfl)

@[simp]
theorem fingerMoveAlphaRight_inl_inr_one :
    H.fingerMoveAlphaRight P (.inl (.inr 1)) = .inl (H.alphaRight P.alphaStart) :=
  (rfl)

@[simp]
theorem fingerMoveAlphaNext_fingerMoveNode_alphaStart :
    H.fingerMoveAlphaNext P (fingerMoveNode P.alphaStart) = .inl (.inr 0) := by
  simp [fingerMoveAlphaNext_apply, Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_self]

@[simp]
theorem fingerMoveAlphaNext_inl_inr_zero :
    H.fingerMoveAlphaNext P (.inl (.inr 0)) = .inl (.inr 1) := by
  simp [fingerMoveAlphaNext_apply, Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_zero]

@[simp]
theorem fingerMoveAlphaNext_inl_inr_one :
    H.fingerMoveAlphaNext P (.inl (.inr 1)) = fingerMoveNode (H.alphaNext P.alphaStart) := by
  simp [fingerMoveAlphaNext_apply, Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_one]

@[simp]
theorem fingerMoveAlphaNext_fingerMoveNode_of_ne {v : Point ⊕ Arc} (hv : v ≠ P.alphaStart) :
    H.fingerMoveAlphaNext P (fingerMoveNode v) = fingerMoveNode (H.alphaNext v) := by
  simp [fingerMoveAlphaNext_apply, Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_of_ne _ _ hv]

@[simp]
theorem fingerMoveAlphaNext_symm_inl_inr_zero :
    (H.fingerMoveAlphaNext P).symm (.inl (.inr 0)) = fingerMoveNode P.alphaStart := by
  rw [Equiv.symm_apply_eq, fingerMoveAlphaNext_fingerMoveNode_alphaStart]

@[simp]
theorem fingerMoveAlphaNext_symm_inl_inr_one :
    (H.fingerMoveAlphaNext P).symm (.inl (.inr 1)) = .inl (.inr 0) := by
  rw [Equiv.symm_apply_eq, fingerMoveAlphaNext_inl_inr_zero]

@[simp]
theorem fingerMoveAlphaNext_symm_fingerMoveNode_alphaNext_alphaStart :
    (H.fingerMoveAlphaNext P).symm (fingerMoveNode (H.alphaNext P.alphaStart)) = .inl (.inr 1) := by
  rw [Equiv.symm_apply_eq, fingerMoveAlphaNext_inl_inr_one]

@[simp]
theorem fingerMoveAlphaNext_symm_fingerMoveNode_of_ne {v : Point ⊕ Arc}
    (hv : v ≠ H.alphaNext P.alphaStart) :
    (H.fingerMoveAlphaNext P).symm (fingerMoveNode v) = fingerMoveNode (H.alphaNext.symm v) := by
  have hv' : H.alphaNext.symm v ≠ P.alphaStart := fun h => hv (by rw [← h, Equiv.apply_symm_apply])
  rw [Equiv.symm_apply_eq, H.fingerMoveAlphaNext_fingerMoveNode_of_ne P hv',
    Equiv.apply_symm_apply]

/-- A labelling `f` of the reordered new nodes that agrees with a labelling `f₀` of the old nodes
on the old nodes other than the start of the `α`-segment of the finger, and gives the second new
point the label of that start, reads at the new predecessor along the `α`-curves of an old node
the label of its old predecessor. -/
theorem apply_fingerMoveAlphaNext_symm_fingerMoveNode {X : Type*}
    {f : (Point ⊕ Arc) ⊕ Fin 2 → X} {f₀ : Point ⊕ Arc → X} (h₁ : f (.inr 1) = f₀ P.alphaStart)
    (hne : ∀ v, v ≠ P.alphaStart → f (.inl v) = f₀ v) (v : Point ⊕ Arc) :
    f (fingerMoveNodeEquiv ((H.fingerMoveAlphaNext P).symm (fingerMoveNode v))) =
      f₀ (H.alphaNext.symm v) := by
  rw [fingerMoveAlphaNext_symm_apply, Equiv.apply_symm_apply, fingerMoveNodeEquiv_fingerMoveNode]
  exact Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.alphaNext P.alphaStart
    h₁ hne v

/-- **A finger path.** The data `P` describe a cut of the region `R` to the left of the
`α`-segment starting at `P.alphaStart`, along a finger from that segment to the `β`-arc starting at
`P.betaStart`:

* `R` is also the region to the right of that `β`-arc;
* the first parts of the two arcs of the finger lie in the cut-off piece on the side of `R`, and
  not on their other sides;
* the other recorded sides and the recorded boundary intervals lie in `R`;
* after the relabelling of the recorded sides and intervals by the cut-off piece, the regions still
  meet consistently at every old crossing and at both ends of every `α`-arc, and the two outer
  intervals of the boundary still lie in one region.

The consistency conditions are read on the labels of the new diagram, so that the first and the
last parts of the segments of the finger are told apart. -/
structure IsFingerPath : Prop where
  alphaLeft_alphaStart_eq_betaRight_betaStart : H.alphaLeft P.alphaStart = H.betaRight P.betaStart
  alphaStart_mem_alphaLeftCut : P.alphaStart ∈ P.alphaLeftCut
  alphaStart_notMem_alphaRightCut : P.alphaStart ∉ P.alphaRightCut
  betaStart_notMem_betaLeftCut : P.betaStart ∉ P.betaLeftCut
  betaStart_mem_betaRightCut : P.betaStart ∈ P.betaRightCut
  alphaLeft_eq_of_mem_alphaLeftCut {v : Point ⊕ Arc} :
    v ∈ P.alphaLeftCut → H.alphaLeft v = H.alphaLeft P.alphaStart
  alphaRight_eq_of_mem_alphaRightCut {v : Point ⊕ Arc} :
    v ∈ P.alphaRightCut → H.alphaRight v = H.alphaLeft P.alphaStart
  betaLeft_eq_of_mem_betaLeftCut {q : Point} :
    q ∈ P.betaLeftCut → H.betaLeft q = H.alphaLeft P.alphaStart
  betaRight_eq_of_mem_betaRightCut {q : Point} :
    q ∈ P.betaRightCut → H.betaRight q = H.alphaLeft P.alphaStart
  borderRegion_eq_of_mem_borderCut {i : Fin (n + 1)} :
    i ∈ P.borderCut → H.borderRegion i = H.alphaLeft P.alphaStart
  crossingCompatible (q : Point) :
    HeegaardRegionSystem.IsCrossingCompatible (H.fingerMoveAlphaNext P) (H.fingerMoveAlphaLeft P)
      (H.fingerMoveAlphaRight P) (H.fingerMoveBetaNext P) (H.fingerMoveBetaLeft P)
      (H.fingerMoveBetaRight P) (.inl (.inl q)) (.inl q)
  alphaLeft_inr (a : Arc) :
    H.fingerMoveAlphaLeft P (.inr a) = H.fingerMoveBorderRegion P (H.arcEnd (.inl a)).castSucc
  alphaRight_inr (a : Arc) :
    H.fingerMoveAlphaRight P (.inr a) = H.fingerMoveBorderRegion P (H.arcEnd (.inl a)).succ
  alphaLeft_symm_inr (a : Arc) :
    H.fingerMoveAlphaLeft P ((H.fingerMoveAlphaNext P).symm (.inr a)) =
      H.fingerMoveBorderRegion P (H.arcEnd (.inr a)).succ
  alphaRight_symm_inr (a : Arc) :
    H.fingerMoveAlphaRight P ((H.fingerMoveAlphaNext P).symm (.inr a)) =
      H.fingerMoveBorderRegion P (H.arcEnd (.inr a)).castSucc
  borderRegion_last : H.fingerMoveBorderRegion P (Fin.last n) = H.fingerMoveBorderRegion P 0

variable {P} (hP : H.IsFingerPath P)

/-- The regions meet consistently at the two new points: the corners there are the cut-off
piece, the inside of the finger, the region beyond the `β`-arc and the tip at the first one, and the
region beyond the `β`-arc, the tip, the rest of the region of the finger and the inside of the
finger at the second one. -/
private theorem isCrossingCompatible_fingerMove_inr (hP : H.IsFingerPath P) (k : Fin 2) :
    HeegaardRegionSystem.IsCrossingCompatible (H.fingerMoveAlphaNext P) (H.fingerMoveAlphaLeft P)
      (H.fingerMoveAlphaRight P) (H.fingerMoveBetaNext P) (H.fingerMoveBetaLeft P)
      (H.fingerMoveBetaRight P) (.inl (.inr k)) (.inr k) := by
  rw [HeegaardRegionSystem.isCrossingCompatible_iff]
  fin_cases k
  · right
    simp [hP.alphaStart_mem_alphaLeftCut, hP.alphaStart_notMem_alphaRightCut,
      hP.betaStart_notMem_betaLeftCut, hP.betaStart_mem_betaRightCut]
  · left
    simp [hP.alphaLeft_alphaStart_eq_betaRight_betaStart]

/-- Every region of the new diagram meets a segment or the boundary: an old region other than that
of the finger where it met one before, at a side or an interval that is not recorded, the rest of
the region of the finger at the second part of the `α`-segment of the finger, the cut-off piece at
its first part and the tip at the segment around the tip. -/
private theorem exists_fingerMove_label_eq (hP : H.IsFingerPath P) (r : Region ⊕ Fin 2) :
    (∃ w, H.fingerMoveAlphaLeft P w = r ∨ H.fingerMoveAlphaRight P w = r) ∨
      (∃ q, H.fingerMoveBetaLeft P q = r ∨ H.fingerMoveBetaRight P q = r) ∨
        ∃ i, H.fingerMoveBorderRegion P i = r := by
  rcases r with r | k
  · by_cases hr : r = H.alphaLeft P.alphaStart
    · exact .inl ⟨.inl (.inr 1), .inl (by simp [hr])⟩
    rcases H.regionCovered r with ⟨v, hv⟩ | ⟨q, hq⟩ | ⟨i, hi⟩
    · refine .inl ⟨fingerMoveNode v, ?_⟩
      rcases hv with h | h
      · have hm : v ∉ P.alphaLeftCut := fun hm =>
          hr (h.symm.trans (hP.alphaLeft_eq_of_mem_alphaLeftCut hm))
        simp [hm, h]
      · have hm : v ∉ P.alphaRightCut := fun hm =>
          hr (h.symm.trans (hP.alphaRight_eq_of_mem_alphaRightCut hm))
        simp [hm, h]
    · refine .inr (.inl ⟨.inl q, ?_⟩)
      rcases hq with h | h
      · have hm : q ∉ P.betaLeftCut := fun hm =>
          hr (h.symm.trans (hP.betaLeft_eq_of_mem_betaLeftCut hm))
        simp [hm, h]
      · have hm : q ∉ P.betaRightCut := fun hm =>
          hr (h.symm.trans (hP.betaRight_eq_of_mem_betaRightCut hm))
        simp [hm, h]
    · have hm : i ∉ P.borderCut := fun hm =>
        hr (hi.symm.trans (hP.borderRegion_eq_of_mem_borderCut hm))
      exact .inr (.inr ⟨i, by simp [fingerMoveBorderRegion_apply, hm, hi]⟩)
  · fin_cases k
    · exact .inl ⟨fingerMoveNode P.alphaStart, .inl (by simp [hP.alphaStart_mem_alphaLeftCut])⟩
    · exact .inl ⟨.inl (.inr 0), .inr rfl⟩

/-- **The finger move along a finger path.** Push a finger of the `α`-segment starting at
`P.alphaStart` through the region `R` to its left and across the `β`-arc starting at
`P.betaStart`. The finger crosses the `β`-arc in two new points, the first `Sum.inr 0` and then
`Sum.inr 1` along both curves, which follow the starts of the two segments. It cuts `R` into the
piece `Sum.inr 0` recorded by `P` and the rest, which keeps the label `Sum.inl R`, and beyond the
`β`-arc its tip is the bigon `Sum.inr 1` with corners `Sum.inr 0` and `Sum.inr 1`. The finger is
an isotopy of the `α`-curve supported near the finger, away from the boundary; the arcs, their ends
and the regions beside the boundary intervals not recorded by `P` are unchanged. -/
def fingerMove :
    BorderedHeegaardRegionSystem g n Arc AlphaCircle (Point ⊕ Fin 2) (Region ⊕ Fin 2) where
  alpha := Sum.elim H.alpha fun _ => H.alphaCurve P.alphaStart
  beta := Sum.elim H.beta fun _ => H.beta P.betaStart
  arcEnd := H.arcEnd
  alphaNext := H.fingerMoveAlphaNext P
  alphaNext_isCycleOn c := by
    have h := (Equiv.Perm.isCycleOn_sumCongr_one_mul_swap_mul_swap_fiber
      H.alphaNext_isCycleOn_alphaCurve P.alphaStart c).permCongr fingerMoveNodeEquiv.symm
    rw [Equiv.image_symm_eq_preimage] at h
    rw [fingerMoveAlphaNext_def]
    convert h using 1
    ext ((q | k) | a) <;> simp
  betaNext := H.fingerMoveBetaNext P
  betaNext_isCycleOn :=
    Equiv.Perm.isCycleOn_sumCongr_one_mul_swap_mul_swap_fiber H.betaNext_isCycleOn P.betaStart
  alphaLeft := H.fingerMoveAlphaLeft P
  alphaRight := H.fingerMoveAlphaRight P
  betaLeft := H.fingerMoveBetaLeft P
  betaRight := H.fingerMoveBetaRight P
  borderRegion := H.fingerMoveBorderRegion P
  crossingCompatible
    | .inl q => hP.crossingCompatible q
    | .inr k => H.isCrossingCompatible_fingerMove_inr hP k
  alphaLeft_inr := hP.alphaLeft_inr
  alphaRight_inr := hP.alphaRight_inr
  alphaLeft_symm_inr := hP.alphaLeft_symm_inr
  alphaRight_symm_inr := hP.alphaRight_symm_inr
  borderRegion_last := hP.borderRegion_last
  regionCovered := H.exists_fingerMove_label_eq hP

/-- The new points lie on the `α`-curve of the start of the `α`-segment of the finger. -/
@[simp]
theorem fingerMove_alpha :
    (H.fingerMove hP).alpha = Sum.elim H.alpha fun _ => H.alphaCurve P.alphaStart :=
  (rfl)

/-- The new points lie on the `β`-circle of the start of the `β`-arc of the finger. -/
@[simp]
theorem fingerMove_beta :
    (H.fingerMove hP).beta = Sum.elim H.beta fun _ => H.beta P.betaStart :=
  (rfl)

/-- The ends of the arcs on the boundary are unchanged. -/
@[simp]
theorem fingerMove_arcEnd : (H.fingerMove hP).arcEnd = H.arcEnd :=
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

@[simp]
theorem fingerMove_borderRegion : (H.fingerMove hP).borderRegion = H.fingerMoveBorderRegion P :=
  (rfl)

/-- The matching of the boundary points is unchanged. -/
@[simp]
theorem fingerMove_matching : (H.fingerMove hP).matching = H.matching := by
  ext i
  obtain ⟨e, rfl⟩ := H.arcEnd.surjective i
  have h₁ := (H.fingerMove hP).matching_arcEnd_inl
  have h₂ := (H.fingerMove hP).matching_arcEnd_inr
  rw [fingerMove_arcEnd] at h₁ h₂
  rcases e with a | a <;> simp [h₁, h₂]

/-- The boundary of a `1`-chain on the `α`-segments of the new diagram that is constant on the
three segments into which the finger cuts the old `α`-segment of the finger is the old boundary,
with no coefficient at the new points. -/
theorem alphaArcBoundary_fingerMove_sumElim_comp (c : Point ⊕ Arc → ℤ) :
    (H.fingerMove hP).alphaArcBoundary
        (Sum.elim c (fun _ => c P.alphaStart) ∘ fingerMoveNodeEquiv) =
      Sum.elim (H.alphaArcBoundary c) 0 ∘ fingerMoveNodeEquiv := by
  ext w
  obtain ⟨u, rfl⟩ := fingerMoveNodeEquiv.symm.surjective w
  rcases u with v | k
  · simp only [alphaArcBoundary_apply, fingerMove_alphaNext, comp_apply,
      fingerMoveNodeEquiv_symm_inl, fingerMoveNodeEquiv_fingerMoveNode, Sum.elim_inl]
    exact congrArg (· - c v)
      (H.apply_fingerMoveAlphaNext_symm_fingerMoveNode P
        (f := Sum.elim c fun _ => c P.alphaStart) (f₀ := c) (by simp) (fun _ _ => by simp) v)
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
      (H.apply_fingerMoveBetaNext_symm_inl P (f := Sum.elim c fun _ => c P.betaStart) (f₀ := c)
        (by simp) (fun _ _ => by simp) q)
  · fin_cases k <;> simp

end Construction

section Corner

variable [DecidableEq Point] [DecidableEq Arc] {p : Point}

/-! The labellings of the corner finger move, read at the predecessor of an old node, give the
labels of the old predecessor. -/

private theorem fingerMoveAlphaLeft_corner_symm_fingerMoveNode (v : Point ⊕ Arc) :
    H.fingerMoveAlphaLeft (.corner p)
        ((H.fingerMoveAlphaNext (.corner p)).symm (fingerMoveNode v)) =
      .inl (H.alphaLeft (H.alphaNext.symm v)) :=
  H.apply_fingerMoveAlphaNext_symm_fingerMoveNode (.corner p) (f₀ := Sum.inl ∘ H.alphaLeft)
    (by simp) (fun _ hv => by simpa using hv) v

private theorem fingerMoveAlphaRight_corner_symm_fingerMoveNode (v : Point ⊕ Arc) :
    H.fingerMoveAlphaRight (.corner p)
        ((H.fingerMoveAlphaNext (.corner p)).symm (fingerMoveNode v)) =
      .inl (H.alphaRight (H.alphaNext.symm v)) :=
  H.apply_fingerMoveAlphaNext_symm_fingerMoveNode (.corner p) (f₀ := Sum.inl ∘ H.alphaRight)
    (by simp) (fun _ _ => by simp) v

omit [DecidableEq Arc] in
private theorem fingerMoveBetaLeft_corner_symm_inl (q : Point) :
    H.fingerMoveBetaLeft (.corner p) ((H.fingerMoveBetaNext (.corner p)).symm (.inl q)) =
      .inl (H.betaLeft (H.betaNext.symm q)) :=
  H.apply_fingerMoveBetaNext_symm_inl (.corner p) (f₀ := Sum.inl ∘ H.betaLeft) (by simp)
    (fun _ _ => by simp) q

omit [DecidableEq Arc] in
private theorem fingerMoveBetaRight_corner_symm_inl (q : Point) :
    H.fingerMoveBetaRight (.corner p) ((H.fingerMoveBetaNext (.corner p)).symm (.inl q)) =
      .inl (H.betaRight (H.betaNext.symm q)) :=
  H.apply_fingerMoveBetaNext_symm_inl (.corner p) (f₀ := Sum.inl ∘ H.betaRight) (by simp)
    (fun _ hq => by simpa using hq) q

omit [DecidableEq Point] [DecidableEq Arc] in
private theorem fingerMoveBorderRegion_corner (i : Fin (n + 1)) :
    H.fingerMoveBorderRegion (.corner p) i = .inl (H.borderRegion i) := by
  simp [fingerMoveBorderRegion_apply]

/-- The regions of the corner finger move meet consistently at every old crossing: at `p` the
corner bigon is the corner between the outgoing segment and arc, and the other crossings keep their
old corners. -/
private theorem isCrossingCompatible_corner (hp : H.IsPositiveCrossing p) (q : Point) :
    HeegaardRegionSystem.IsCrossingCompatible (H.fingerMoveAlphaNext (.corner p))
      (H.fingerMoveAlphaLeft (.corner p)) (H.fingerMoveAlphaRight (.corner p))
      (H.fingerMoveBetaNext (.corner p)) (H.fingerMoveBetaLeft (.corner p))
      (H.fingerMoveBetaRight (.corner p)) (.inl (.inl q)) (.inl q) := by
  rw [HeegaardRegionSystem.isCrossingCompatible_iff, ← fingerMoveNode_inl,
    H.fingerMoveAlphaLeft_corner_symm_fingerMoveNode,
    H.fingerMoveAlphaRight_corner_symm_fingerMoveNode, H.fingerMoveBetaLeft_corner_symm_inl,
    H.fingerMoveBetaRight_corner_symm_inl]
  by_cases hq : q = p
  · subst hq
    obtain ⟨h₁, h₂, -, h₄⟩ := hp
    left
    simp [h₁, h₂, h₄]
  · rcases HeegaardRegionSystem.isCrossingCompatible_iff.1 (H.crossingCompatible q) with h | h
    · left
      simpa [hq] using h
    · right
      simpa [hq] using h

/-- **The finger move at a corner.** At a positive crossing `p`, the finger leaving the
`α`-segment starting at `p` through the corner between the two outgoing arcs and across the
`β`-arc starting at `p` is a finger path: it cuts the corner bigon with corners `p` and
`Sum.inr 0` out of the corner region. -/
theorem isFingerPath_corner (hp : H.IsPositiveCrossing p) : H.IsFingerPath (.corner p) where
  alphaLeft_alphaStart_eq_betaRight_betaStart := hp.2.2.1
  alphaStart_mem_alphaLeftCut := Finset.mem_singleton_self _
  alphaStart_notMem_alphaRightCut := Finset.notMem_empty _
  betaStart_notMem_betaLeftCut := Finset.notMem_empty _
  betaStart_mem_betaRightCut := Finset.mem_singleton_self _
  alphaLeft_eq_of_mem_alphaLeftCut hv := by
    rw [FingerPath.corner_alphaLeftCut, Finset.mem_singleton] at hv
    rw [hv, FingerPath.corner_alphaStart]
  alphaRight_eq_of_mem_alphaRightCut hv := absurd hv (Finset.notMem_empty _)
  betaLeft_eq_of_mem_betaLeftCut hq := absurd hq (Finset.notMem_empty _)
  betaRight_eq_of_mem_betaRightCut hq := by
    rw [FingerPath.corner_betaRightCut, Finset.mem_singleton] at hq
    rw [hq, FingerPath.corner_alphaStart, hp.2.2.1]
  borderRegion_eq_of_mem_borderCut hi := absurd hi (Finset.notMem_empty _)
  crossingCompatible := H.isCrossingCompatible_corner hp
  alphaLeft_inr a := by
    rw [← fingerMoveNode_inr, fingerMoveAlphaLeft_fingerMoveNode, fingerMoveBorderRegion_corner]
    simp [H.alphaLeft_inr]
  alphaRight_inr a := by
    rw [← fingerMoveNode_inr, fingerMoveAlphaRight_fingerMoveNode, fingerMoveBorderRegion_corner]
    simp [H.alphaRight_inr]
  alphaLeft_symm_inr a := by
    rw [← fingerMoveNode_inr, H.fingerMoveAlphaLeft_corner_symm_fingerMoveNode,
      fingerMoveBorderRegion_corner, H.alphaLeft_symm_inr]
  alphaRight_symm_inr a := by
    rw [← fingerMoveNode_inr, H.fingerMoveAlphaRight_corner_symm_fingerMoveNode,
      fingerMoveBorderRegion_corner, H.alphaRight_symm_inr]
  borderRegion_last := by
    rw [fingerMoveBorderRegion_corner, fingerMoveBorderRegion_corner, H.borderRegion_last]

end Corner

section Generator

variable [DecidableEq Point] [DecidableEq Arc] {P : FingerPath Point Arc n}
  (hP : H.IsFingerPath P)

/-- A generator of the original diagram is a generator of the diagram after the finger move,
using neither of the new points. -/
def fingerMoveGenerator (x : H.Generator) : (H.fingerMove hP).Generator where
  point j := .inl (x.point j)
  beta_point j := by simp
  alpha_comp_point_injective := by simpa [comp_def] using x.alpha_comp_point_injective
  exists_alpha_point_eq_inr c := by simpa using x.exists_alpha_point_eq_inr c

/-- The point of `H.fingerMoveGenerator hP x` on the `β`-circle `j` is that of `x`. -/
@[simp]
theorem fingerMoveGenerator_point (x : H.Generator) (j : Fin g) :
    (H.fingerMoveGenerator hP x).point j = .inl (x.point j) :=
  (rfl)

theorem fingerMoveGenerator_injective : Injective (H.fingerMoveGenerator hP) := by
  intro x y h
  refine BorderedHeegaardIntersectionSystem.Generator.ext (funext fun j => ?_)
  simpa using congrArg (fun z : (H.fingerMove hP).Generator => z.point j) h

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem fingerMoveGenerator_inj {x y : H.Generator} :
    H.fingerMoveGenerator hP x = H.fingerMoveGenerator hP y ↔ x = y :=
  (H.fingerMoveGenerator_injective hP).eq_iff

/-- An old generator occupies the same `α`-arcs in the new diagram. -/
@[simp]
theorem occupied_fingerMoveGenerator (x : H.Generator) :
    (H.fingerMove hP).occupied (H.fingerMoveGenerator hP x) = H.occupied x := by
  ext a
  simp

/-- The `0`-chain of an old generator in the new diagram is its old `0`-chain, vanishing at the
new points. -/
@[simp]
theorem generatorChain_fingerMoveGenerator (x : H.Generator) :
    (H.fingerMove hP).generatorChain (H.fingerMoveGenerator hP x) =
      Sum.elim (H.generatorChain x) 0 := by
  ext (q | k) <;> simp

end Generator

section Domain

variable (P : FingerPath Point Arc n)

/-- **The transport of domains along the finger move.** A domain `D` of the original diagram
becomes the domain with the same multiplicities on the old regions, the multiplicity `D(R)` of the
region `R = H.alphaLeft P.alphaStart` of the finger on the piece cut off from it, and
`D(R') + D(S) - D(R)` on the tip, where `R' = H.betaLeft P.betaStart` is the region beyond the
`β`-arc and `S = H.alphaRight P.alphaStart` the region inside the finger. These are the
multiplicities for which the boundary is unchanged: crossing an `α`-curve or a `β`-circle into or
out of the new regions changes the multiplicity as crossing the old segments did. -/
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
    H.fingerMoveDomain P D (.inl r) = D r :=
  (rfl)

@[simp]
theorem fingerMoveDomain_inr_zero (D : Region → ℤ) :
    H.fingerMoveDomain P D (.inr 0) = D (H.alphaLeft P.alphaStart) :=
  (rfl)

@[simp]
theorem fingerMoveDomain_inr_one (D : Region → ℤ) :
    H.fingerMoveDomain P D (.inr 1) =
      D (H.betaLeft P.betaStart) + D (H.alphaRight P.alphaStart) - D (H.alphaLeft P.alphaStart) :=
  (rfl)

/-- On the tip of the finger, a transported domain has the multiplicity of the region beyond the
`β`-arc, lowered by the coefficient of the `α`-segment of the finger in its boundary. -/
theorem fingerMoveDomain_inr_one_eq_sub_alphaBoundary (D : Region → ℤ) :
    H.fingerMoveDomain P D (.inr 1) =
      D (H.betaLeft P.betaStart) - H.alphaBoundary D P.alphaStart := by
  rw [fingerMoveDomain_inr_one, alphaBoundary_apply]
  ring

/-- Restricting a transported domain to the old regions recovers it. -/
@[simp]
theorem fingerMoveDomain_comp_inl (D : Region → ℤ) : H.fingerMoveDomain P D ∘ Sum.inl = D :=
  (rfl)

theorem fingerMoveDomain_injective : Injective (H.fingerMoveDomain P) :=
  fun D E h => by simpa using congrArg (· ∘ Sum.inl) h

variable [DecidableEq Point] [DecidableEq Arc] {P} (hP : H.IsFingerPath P)

/-! A transported domain has the old multiplicity on the side of every old segment and beside
every boundary interval: the recorded sides and intervals lie in the region of the finger, whose
multiplicity the cut-off piece carries. -/

private theorem fingerMoveDomain_fingerMoveAlphaLeft_fingerMoveNode (hP : H.IsFingerPath P)
    (D : Region → ℤ) (v : Point ⊕ Arc) :
    H.fingerMoveDomain P D (H.fingerMoveAlphaLeft P (fingerMoveNode v)) = D (H.alphaLeft v) := by
  rw [fingerMoveAlphaLeft_fingerMoveNode]
  split_ifs with h
  · rw [fingerMoveDomain_inr_zero, hP.alphaLeft_eq_of_mem_alphaLeftCut h]
  · rfl

private theorem fingerMoveDomain_fingerMoveAlphaRight_fingerMoveNode (hP : H.IsFingerPath P)
    (D : Region → ℤ) (v : Point ⊕ Arc) :
    H.fingerMoveDomain P D (H.fingerMoveAlphaRight P (fingerMoveNode v)) =
      D (H.alphaRight v) := by
  rw [fingerMoveAlphaRight_fingerMoveNode]
  split_ifs with h
  · rw [fingerMoveDomain_inr_zero, hP.alphaRight_eq_of_mem_alphaRightCut h]
  · rfl

private theorem fingerMoveDomain_fingerMoveBetaLeft_inl (hP : H.IsFingerPath P) (D : Region → ℤ)
    (q : Point) :
    H.fingerMoveDomain P D (H.fingerMoveBetaLeft P (.inl q)) = D (H.betaLeft q) := by
  rw [fingerMoveBetaLeft_inl]
  split_ifs with h
  · rw [fingerMoveDomain_inr_zero, hP.betaLeft_eq_of_mem_betaLeftCut h]
  · rfl

private theorem fingerMoveDomain_fingerMoveBetaRight_inl (hP : H.IsFingerPath P) (D : Region → ℤ)
    (q : Point) :
    H.fingerMoveDomain P D (H.fingerMoveBetaRight P (.inl q)) = D (H.betaRight q) := by
  rw [fingerMoveBetaRight_inl]
  split_ifs with h
  · rw [fingerMoveDomain_inr_zero, hP.betaRight_eq_of_mem_betaRightCut h]
  · rfl

private theorem fingerMoveDomain_fingerMoveBorderRegion (hP : H.IsFingerPath P) (D : Region → ℤ)
    (i : Fin (n + 1)) :
    H.fingerMoveDomain P D (H.fingerMoveBorderRegion P i) = D (H.borderRegion i) := by
  rw [fingerMoveBorderRegion_apply]
  split_ifs with h
  · rw [fingerMoveDomain_inr_zero, hP.borderRegion_eq_of_mem_borderCut h]
  · rfl

/-- The `α`-part of the boundary of a transported domain is the old one, with the coefficient of
the old `α`-segment of the finger on each of the three segments into which the finger cuts it. -/
theorem alphaBoundary_fingerMove_fingerMoveDomain (D : Region → ℤ) :
    (H.fingerMove hP).alphaBoundary (H.fingerMoveDomain P D) =
      Sum.elim (H.alphaBoundary D) (fun _ => H.alphaBoundary D P.alphaStart) ∘
        fingerMoveNodeEquiv := by
  ext w
  obtain ⟨u, rfl⟩ := fingerMoveNodeEquiv.symm.surjective w
  rcases u with v | k
  · simp only [alphaBoundary_apply, fingerMove_alphaLeft, fingerMove_alphaRight, comp_apply,
      fingerMoveNodeEquiv_symm_inl, fingerMoveNodeEquiv_fingerMoveNode, Sum.elim_inl,
      H.fingerMoveDomain_fingerMoveAlphaLeft_fingerMoveNode hP,
      H.fingerMoveDomain_fingerMoveAlphaRight_fingerMoveNode hP]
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

/-- **The border class is unchanged by a finger move**: a transported domain has the old
multiplicities beside the intervals of the boundary. -/
@[simp]
theorem borderClass_fingerMove_fingerMoveDomain (D : Region → ℤ) :
    (H.fingerMove hP).borderClass (H.fingerMoveDomain P D) = H.borderClass D := by
  ext i
  simp only [borderClass_apply, fingerMove_borderRegion,
    H.fingerMoveDomain_fingerMoveBorderRegion hP]

/-- The `α`-part of the boundary of a transported domain is a cycle at the old nodes exactly where
the old one is, and always at the new points. -/
private theorem alphaArcBoundary_fingerMove_alphaBoundary_fingerMoveDomain (D : Region → ℤ) :
    (H.fingerMove hP).alphaArcBoundary
        ((H.fingerMove hP).alphaBoundary (H.fingerMoveDomain P D)) =
      Sum.elim (H.alphaArcBoundary (H.alphaBoundary D)) 0 ∘ fingerMoveNodeEquiv := by
  rw [alphaBoundary_fingerMove_fingerMoveDomain, alphaArcBoundary_fingerMove_sumElim_comp]

/-- A domain of the new diagram whose boundary has no corner at the two new points, as read along
the `α`-curve at the second one and along the `β`-circle at the first one, is the transport of its
restriction to the old regions. -/
private theorem eq_fingerMoveDomain_of_arcBoundary {D : Region ⊕ Fin 2 → ℤ}
    (hα : (H.fingerMove hP).alphaArcBoundary ((H.fingerMove hP).alphaBoundary D)
      (.inl (.inr 1)) = 0)
    (hβ : (H.fingerMove hP).betaArcBoundary ((H.fingerMove hP).betaBoundary D) (.inr 0) = 0) :
    D = H.fingerMoveDomain P (D ∘ Sum.inl) := by
  simp only [Fin.isValue, alphaArcBoundary_apply, fingerMove_alphaNext,
    fingerMoveAlphaNext_symm_inl_inr_one, alphaBoundary_apply, fingerMove_alphaLeft,
    fingerMove_alphaRight, fingerMoveAlphaLeft_inl_inr_zero, fingerMoveAlphaRight_inl_inr_zero,
    fingerMoveAlphaLeft_inl_inr_one, fingerMoveAlphaRight_inl_inr_one, betaArcBoundary_apply,
    fingerMove_betaNext, fingerMoveBetaNext_symm_inr_zero, betaBoundary_apply, fingerMove_betaLeft,
    fingerMove_betaRight, fingerMoveBetaLeft_inl, fingerMoveBetaRight_inl,
    hP.betaStart_notMem_betaLeftCut, hP.betaStart_mem_betaRightCut, ↓reduceIte,
    fingerMoveBetaLeft_inr_zero, fingerMoveBetaRight_inr_zero] at hα hβ
  -- The tip carries `D(R') + D(S) - D(R)` and the cut-off piece `D(R)`.
  have h₁ : D (.inr 1) = D (.inl (H.betaLeft P.betaStart)) +
      D (.inl (H.alphaRight P.alphaStart)) - D (.inl (H.alphaLeft P.alphaStart)) := by
    omega
  have h₀ : D (.inr 0) = D (.inl (H.alphaLeft P.alphaStart)) := by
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
  simp only [isDomainBetween_iff, H.alphaArcBoundary_fingerMove_alphaBoundary_fingerMoveDomain hP,
    betaBoundary_fingerMove_fingerMoveDomain, betaArcBoundary_fingerMove_sumElim,
    generatorChain_fingerMoveGenerator]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun q => by simpa using h₁ (.inl q),
      funext fun q => by simpa using congrFun h₂ (.inl q)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun q => ?_, funext fun q => ?_⟩ <;> rcases q with q | k <;> simp [h₁, h₂]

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
      (by simpa using (isDomainBetween_iff.mp h).1 (.inr 1))
      (by simpa using congrFun (isDomainBetween_iff.mp h).2 (.inr 0))
    rw [hD] at h
    exact ⟨hD, (H.isDomainBetween_fingerMove_fingerMoveDomain_iff).mp h⟩
  · rintro ⟨hD, h⟩
    rw [hD]
    exact (H.isDomainBetween_fingerMove_fingerMoveDomain_iff).mpr h

variable {hP} in
/-- A transported domain is periodic in the new diagram exactly when it is periodic in the old
one. -/
theorem fingerMoveDomain_mem_periodicDomains_fingerMove_iff {Q : Region → ℤ} :
    H.fingerMoveDomain P Q ∈ (H.fingerMove hP).periodicDomains ↔ Q ∈ H.periodicDomains := by
  simp only [mem_periodicDomains_iff, fingerMove_borderRegion,
    H.fingerMoveDomain_fingerMoveBorderRegion hP,
    H.alphaArcBoundary_fingerMove_alphaBoundary_fingerMoveDomain hP,
    betaBoundary_fingerMove_fingerMoveDomain, betaArcBoundary_fingerMove_sumElim]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨h₀, funext fun v => by simpa using congrFun h₁ (fingerMoveNodeEquiv.symm (.inl v)),
      funext fun q => by simpa using congrFun h₂ (.inl q)⟩
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨h₀, by simp [h₁], by simp [h₂]⟩

variable {hP} in
/-- A domain of the new diagram is periodic exactly when it is the transport of its restriction
to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_fingerMove_iff {Q : Region ⊕ Fin 2 → ℤ} :
    Q ∈ (H.fingerMove hP).periodicDomains ↔
      Q = H.fingerMoveDomain P (Q ∘ Sum.inl) ∧ Q ∘ Sum.inl ∈ H.periodicDomains := by
  constructor
  · intro h
    have hQ := H.eq_fingerMoveDomain_of_arcBoundary hP
      (by rw [((H.fingerMove hP).mem_periodicDomains_iff.mp h).2.1]; rfl)
      (by rw [((H.fingerMove hP).mem_periodicDomains_iff.mp h).2.2]; rfl)
    rw [hQ] at h
    exact ⟨hQ, (H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff).mp h⟩
  · rintro ⟨hQ, h⟩
    rw [hQ]
    exact (H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff).mpr h

variable {hP} in
/-- A transported domain is a provincial periodic domain in the new diagram exactly when it is one
in the old diagram. -/
theorem fingerMoveDomain_mem_provincialPeriodicDomains_fingerMove_iff {Q : Region → ℤ} :
    H.fingerMoveDomain P Q ∈ (H.fingerMove hP).provincialPeriodicDomains ↔
      Q ∈ H.provincialPeriodicDomains := by
  rw [mem_provincialPeriodicDomains_iff, mem_provincialPeriodicDomains_iff,
    H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff, borderClass_fingerMove_fingerMoveDomain]

variable {hP} in
/-- A domain of the new diagram is a provincial periodic domain exactly when it is the transport of
its restriction to the old regions and that restriction is a provincial periodic domain. -/
theorem mem_provincialPeriodicDomains_fingerMove_iff {Q : Region ⊕ Fin 2 → ℤ} :
    Q ∈ (H.fingerMove hP).provincialPeriodicDomains ↔
      Q = H.fingerMoveDomain P (Q ∘ Sum.inl) ∧ Q ∘ Sum.inl ∈ H.provincialPeriodicDomains := by
  constructor
  · intro h
    have hQ := ((H.mem_periodicDomains_fingerMove_iff).mp
      (provincialPeriodicDomains_le_periodicDomains _ h)).1
    refine ⟨hQ, ?_⟩
    rw [hQ] at h
    exact (H.fingerMoveDomain_mem_provincialPeriodicDomains_fingerMove_iff).mp h
  · rintro ⟨hQ, h⟩
    rw [hQ]
    exact (H.fingerMoveDomain_mem_provincialPeriodicDomains_fingerMove_iff).mpr h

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

/-- **The provincial periodic domains are unchanged by a finger move**: transporting domains
identifies the provincial periodic domains of the original diagram with those of the new one. -/
def fingerMoveProvincialPeriodicDomainsEquiv :
    H.provincialPeriodicDomains ≃+ (H.fingerMove hP).provincialPeriodicDomains where
  toFun Q := ⟨H.fingerMoveDomain P Q,
    (H.fingerMoveDomain_mem_provincialPeriodicDomains_fingerMove_iff).mpr Q.property⟩
  invFun Q := ⟨(Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl,
    ((H.mem_provincialPeriodicDomains_fingerMove_iff).mp Q.property).2⟩
  left_inv _ := rfl
  right_inv Q :=
    Subtype.ext ((H.mem_provincialPeriodicDomains_fingerMove_iff).mp Q.property).1.symm
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp]
theorem coe_fingerMoveProvincialPeriodicDomainsEquiv_apply (Q : H.provincialPeriodicDomains) :
    (H.fingerMoveProvincialPeriodicDomainsEquiv hP Q : Region ⊕ Fin 2 → ℤ) =
      H.fingerMoveDomain P Q :=
  (rfl)

@[simp]
theorem coe_fingerMoveProvincialPeriodicDomainsEquiv_symm_apply
    (Q : (H.fingerMove hP).provincialPeriodicDomains) :
    ((H.fingerMoveProvincialPeriodicDomainsEquiv hP).symm Q : Region → ℤ) =
      (Q : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl :=
  (rfl)

/-- A finger move preserves admissibility: a nonnegative periodic domain of the new diagram
restricts to a nonnegative periodic domain of the old one. -/
theorem Admissible.fingerMove (h : H.Admissible) : (H.fingerMove hP).Admissible := by
  rw [admissible_iff] at h ⊢
  intro Q hQ hQ₀
  obtain ⟨hQeq, hQ'⟩ := (H.mem_periodicDomains_fingerMove_iff).mp hQ
  rw [hQeq, h _ hQ' fun r => hQ₀ (.inl r), map_zero]

/-- A finger move preserves provincial admissibility: a nonnegative provincial periodic domain of
the new diagram restricts to a nonnegative provincial periodic domain of the old one. -/
theorem ProvinciallyAdmissible.fingerMove (h : H.ProvinciallyAdmissible) :
    (H.fingerMove hP).ProvinciallyAdmissible := by
  rw [provinciallyAdmissible_iff] at h ⊢
  intro Q hQ hQ₀
  obtain ⟨hQeq, hQ'⟩ := (H.mem_provincialPeriodicDomains_fingerMove_iff).mp hQ
  rw [hQeq, h _ hQ' fun r => hQ₀ (.inl r), map_zero]

end Domain

end BorderedHeegaardRegionSystem

end TauCeti
