/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.RelativeGrading
public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility
public import TauCeti.LowDimTopology.Heegaard.Swap
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Finger moves at a corner of a Heegaard diagram

An isotopy of the attaching curves of a pointed Heegaard diagram, in general position and away from
the basepoints, creates and cancels pairs of intersection points. The local model of a creation is
the *finger move*: a small finger of an `α`-arc is pushed across a `β`-arc, meeting it in two new
points. This file performs the finger move through the corner between the `α`-arc and the `β`-arc
starting at a crossing `p`, on the incidence data `TauCeti.HeegaardRegionSystem`
(`TauCeti.HeegaardRegionSystem.fingerMove`), and shows that it changes neither the periodic
domains nor their Maslov indices, so that it preserves weak admissibility, and weak and strong
admissibility at every old generator.

Let `R`, the corner region, be the region to the left of the `α`-arc starting at `p`, `S` the
region to its right, and `R'` the region to the left of the `β`-arc starting at `p`. The move is
stated at a positive crossing (`TauCeti.HeegaardRegionSystem.IsPositiveCrossing`), where `R` is
also the region to the right of the `β`-arc, so that the two outgoing arcs bound the corner `R`.
The finger leaves the `α`-arc, runs through `R` and crosses the `β`-arc twice, in the new points
`Sum.inr 0` and then `Sum.inr 1`, with its tip in `R'`; its inside belongs to `S`. Along both
curves the new points follow `p`. The finger cuts out of `R` the bigon `Sum.inr 0` with corners
`p` and `Sum.inr 0`, and its tip beyond the `β`-arc is the bigon `Sum.inr 1` with corners
`Sum.inr 0` and `Sum.inr 1`. At a crossing of the other local orientation the move is that of the
exchanged diagram `H.swap`, a finger of the `β`-arc across the `α`-arc: every crossing is positive
in `H` or in `H.swap` (`TauCeti.HeegaardRegionSystem.isPositiveCrossing_or_swap`).

The old generators are generators of the new diagram
(`TauCeti.HeegaardRegionSystem.fingerMoveGenerator`). A domain `D` of the old diagram is
transported (`TauCeti.HeegaardRegionSystem.fingerMoveDomain`) to the domain with the same
multiplicities on the old regions, `D(R)` on the corner bigon and `D(R') + D(S) - D(R)` on the tip.
The boundary of the transported domain is the old boundary, cut along the new arcs, so:

* a domain of the new diagram connects two old generators exactly when it is the transport of its
  restriction to the old regions and that restriction connects them in the old diagram
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMove_iff`);
* the periodic domains of the two diagrams correspond under transport
  (`TauCeti.HeegaardRegionSystem.mem_periodicDomains_fingerMove_iff`,
  `TauCeti.HeegaardRegionSystem.fingerMovePeriodicDomainsEquiv`);
* with Euler characteristic `1` for the two new bigons
  (`TauCeti.HeegaardRegionSystem.fingerMoveEuler`), a transported domain has the Maslov index of
  the original one (`TauCeti.HeegaardRegionSystem.maslovIndex_fingerMove_fingerMoveDomain`): the new
  bigons add `D(R') + D(S)` to the Euler characteristic term of the Euler measure, and the two new
  points take it away again in point measure. So the periodic Maslov indices at old generators
  are unchanged (`TauCeti.HeegaardRegionSystem.periodicMaslovIndices_fingerMove`).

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
* `TauCeti.HeegaardRegionSystem.fingerMove`: the finger move at a positive crossing.
* `TauCeti.HeegaardRegionSystem.fingerMoveGenerator`: an old generator in the new diagram.
* `TauCeti.HeegaardRegionSystem.fingerMoveDomain`: the transport of domains.
* `TauCeti.HeegaardRegionSystem.fingerMoveEuler`: the Euler characteristics of the new regions.
* `TauCeti.HeegaardRegionSystem.fingerMovePeriodicDomainsEquiv`: the periodic domains of the two
  diagrams are identified by transport.

## Main results

* `TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMove_iff`: domains between old generators.
* `TauCeti.HeegaardRegionSystem.mem_periodicDomains_fingerMove_iff`: periodic domains.
* `TauCeti.HeegaardRegionSystem.maslovIndex_fingerMove_fingerMoveDomain` and
  `TauCeti.HeegaardRegionSystem.periodicMaslovIndices_fingerMove`: Maslov indices are unchanged.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMove`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissibleAt.fingerMove` and
  `TauCeti.HeegaardRegionSystem.StronglyAdmissible.fingerMove`: admissibility is preserved.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains and periodic domains),
  §4.2 (admissibility) and §5 (winding a curve to make a diagram admissible).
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

variable [DecidableEq Point] (p : Point) (hp : H.IsPositiveCrossing p)

/-! The labellings of `TauCeti.HeegaardRegionSystem.fingerMove`, read at the predecessor of an old
point, give the labels of the old predecessor. -/

private theorem alphaLeft_splice_symm_inl (q : Point) :
    Sum.elim (fun q => if q = p then Sum.inr 0 else Sum.inl (H.alphaLeft q))
        ![Sum.inl (H.betaLeft p), Sum.inl (H.alphaLeft p)]
      ((Equiv.Perm.sumCongr H.alphaNext (1 : Equiv.Perm (Fin 2)) *
        Equiv.swap (Sum.inl p) (Sum.inr 1) * Equiv.swap (Sum.inl p) (Sum.inr 0)).symm (Sum.inl q)) =
      (Sum.inl (H.alphaLeft (H.alphaNext.symm q)) : Region ⊕ Fin 2) :=
  Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.alphaNext p
    (g := Sum.inl ∘ H.alphaLeft) (by simp) (fun r hr => by simp [hr]) q

private theorem alphaRight_splice_symm_inl (q : Point) :
    Sum.elim (Sum.inl ∘ H.alphaRight) ![Sum.inr 1, Sum.inl (H.alphaRight p)]
      ((Equiv.Perm.sumCongr H.alphaNext (1 : Equiv.Perm (Fin 2)) *
        Equiv.swap (Sum.inl p) (Sum.inr 1) * Equiv.swap (Sum.inl p) (Sum.inr 0)).symm (Sum.inl q)) =
      (Sum.inl (H.alphaRight (H.alphaNext.symm q)) : Region ⊕ Fin 2) :=
  Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.alphaNext p
    (g := Sum.inl ∘ H.alphaRight) (by simp) (fun r _ => by simp) q

private theorem betaLeft_splice_symm_inl (q : Point) :
    Sum.elim (Sum.inl ∘ H.betaLeft) ![Sum.inr 1, Sum.inl (H.betaLeft p)]
      ((Equiv.Perm.sumCongr H.betaNext (1 : Equiv.Perm (Fin 2)) *
        Equiv.swap (Sum.inl p) (Sum.inr 1) * Equiv.swap (Sum.inl p) (Sum.inr 0)).symm (Sum.inl q)) =
      (Sum.inl (H.betaLeft (H.betaNext.symm q)) : Region ⊕ Fin 2) :=
  Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.betaNext p
    (g := Sum.inl ∘ H.betaLeft) (by simp) (fun r _ => by simp) q

private theorem betaRight_splice_symm_inl (q : Point) :
    Sum.elim (fun q => if q = p then Sum.inr 0 else Sum.inl (H.betaRight q))
        ![Sum.inl (H.alphaRight p), Sum.inl (H.betaRight p)]
      ((Equiv.Perm.sumCongr H.betaNext (1 : Equiv.Perm (Fin 2)) *
        Equiv.swap (Sum.inl p) (Sum.inr 1) * Equiv.swap (Sum.inl p) (Sum.inr 0)).symm (Sum.inl q)) =
      (Sum.inl (H.betaRight (H.betaNext.symm q)) : Region ⊕ Fin 2) :=
  Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.betaNext p
    (g := Sum.inl ∘ H.betaRight) (by simp) (fun r hr => by simp [hr]) q

/-- **The finger move at a corner.** At a positive crossing `p`, push a small finger of the
`α`-arc starting at `p` across the `β`-arc starting at `p`, through the corner between these two
arcs. The finger crosses the `β`-arc in two new points, the first `Sum.inr 0` and then
`Sum.inr 1` along both curves, which follow `p` on its `α`- and `β`-curve. Of the corner region
`R` between the two outgoing arcs it cuts off the bigon `Sum.inr 0` with corners `p` and
`Sum.inr 0`, and beyond the `β`-arc its tip is the bigon `Sum.inr 1` with corners `Sum.inr 0`
and `Sum.inr 1`. The region label `Sum.inl R` now stands for `R` with the corner bigon removed.
The finger is an isotopy of the `α`-curve supported near `p`, away from the basepoints. -/
def fingerMove : HeegaardRegionSystem n (Point ⊕ Fin 2) (Region ⊕ Fin 2) Basepoint where
  pointFintype := letI := H.pointFintype; inferInstance
  alpha := Sum.elim H.alpha fun _ => H.alpha p
  beta := Sum.elim H.beta fun _ => H.beta p
  alphaNext := Equiv.Perm.sumCongr H.alphaNext 1 * Equiv.swap (Sum.inl p) (Sum.inr 1) *
    Equiv.swap (Sum.inl p) (Sum.inr 0)
  alphaNext_isCycleOn :=
    Equiv.Perm.isCycleOn_sumCongr_one_mul_swap_mul_swap_fiber H.alphaNext_isCycleOn p
  betaNext := Equiv.Perm.sumCongr H.betaNext 1 * Equiv.swap (Sum.inl p) (Sum.inr 1) *
    Equiv.swap (Sum.inl p) (Sum.inr 0)
  betaNext_isCycleOn :=
    Equiv.Perm.isCycleOn_sumCongr_one_mul_swap_mul_swap_fiber H.betaNext_isCycleOn p
  alphaLeft := Sum.elim (fun q => if q = p then Sum.inr 0 else Sum.inl (H.alphaLeft q))
    ![Sum.inl (H.betaLeft p), Sum.inl (H.alphaLeft p)]
  alphaRight := Sum.elim (Sum.inl ∘ H.alphaRight) ![Sum.inr 1, Sum.inl (H.alphaRight p)]
  betaLeft := Sum.elim (Sum.inl ∘ H.betaLeft) ![Sum.inr 1, Sum.inl (H.betaLeft p)]
  betaRight := Sum.elim (fun q => if q = p then Sum.inr 0 else Sum.inl (H.betaRight q))
    ![Sum.inl (H.alphaRight p), Sum.inl (H.betaRight p)]
  regionNonempty := ⟨Sum.inr 0⟩
  crossingCompatible := by
    rintro (q | k) <;> rw [isCrossingCompatible_iff]
    · rw [H.alphaLeft_splice_symm_inl p, H.alphaRight_splice_symm_inl p,
        H.betaLeft_splice_symm_inl p, H.betaRight_splice_symm_inl p]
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
    · fin_cases k
      · right
        simp [Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_zero, hp.2.2.1]
      · left
        simp [Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_one, hp.2.2.1]
  regionCovered := by
    rintro (r | k)
    · refine Or.inl ?_
      rcases H.regionCovered r with ⟨q, hq⟩ | ⟨hP, -⟩
      · by_cases hqp : q = p
        · subst hqp
          rcases hq with h | h | h | h
          · exact ⟨Sum.inr 1, by simp [h]⟩
          · exact ⟨Sum.inl q, by simp [h]⟩
          · exact ⟨Sum.inl q, by simp [h]⟩
          · exact ⟨Sum.inr 1, by simp [h]⟩
        · exact ⟨Sum.inl q, by simpa [hqp] using hq⟩
      · exact (hP.false p).elim
    · refine Or.inl ?_
      fin_cases k
      · exact ⟨Sum.inl p, by simp⟩
      · exact ⟨Sum.inr 0, by simp⟩
  basepoint := Sum.inl ∘ H.basepoint

/-- The new points lie on the `α`-curve of `p`. -/
@[simp]
theorem fingerMove_alpha :
    (H.fingerMove p hp).alpha = Sum.elim H.alpha fun _ => H.alpha p :=
  (rfl)

/-- The new points lie on the `β`-curve of `p`. -/
@[simp]
theorem fingerMove_beta :
    (H.fingerMove p hp).beta = Sum.elim H.beta fun _ => H.beta p :=
  (rfl)

/-- Along the `α`-curves the two new points follow `p`, first `Sum.inr 0` and then
`Sum.inr 1`. -/
theorem fingerMove_alphaNext :
    (H.fingerMove p hp).alphaNext = Equiv.Perm.sumCongr H.alphaNext 1 *
      Equiv.swap (Sum.inl p) (Sum.inr 1) * Equiv.swap (Sum.inl p) (Sum.inr 0) :=
  (rfl)

/-- Along the `β`-curves the two new points follow `p`, first `Sum.inr 0` and then
`Sum.inr 1`. -/
theorem fingerMove_betaNext :
    (H.fingerMove p hp).betaNext = Equiv.Perm.sumCongr H.betaNext 1 *
      Equiv.swap (Sum.inl p) (Sum.inr 1) * Equiv.swap (Sum.inl p) (Sum.inr 0) :=
  (rfl)

/-- Along its `α`-curve, `p` is followed by the first new point. -/
@[simp]
theorem fingerMove_alphaNext_inl_self :
    (H.fingerMove p hp).alphaNext (Sum.inl p) = Sum.inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_self H.alphaNext p

/-- Along its `α`-curve, the first new point is followed by the second one. -/
@[simp]
theorem fingerMove_alphaNext_inr_zero :
    (H.fingerMove p hp).alphaNext (Sum.inr 0) = Sum.inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_zero H.alphaNext p

/-- Along its `α`-curve, the second new point is followed by the old successor of `p`. -/
@[simp]
theorem fingerMove_alphaNext_inr_one :
    (H.fingerMove p hp).alphaNext (Sum.inr 1) = Sum.inl (H.alphaNext p) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_one H.alphaNext p

/-- Along its `α`-curve, an old point other than `p` is followed by its old successor. -/
@[simp]
theorem fingerMove_alphaNext_inl_of_ne {q : Point} (hq : q ≠ p) :
    (H.fingerMove p hp).alphaNext (Sum.inl q) = Sum.inl (H.alphaNext q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_of_ne H.alphaNext p hq

/-- Along its `β`-curve, `p` is followed by the first new point. -/
@[simp]
theorem fingerMove_betaNext_inl_self :
    (H.fingerMove p hp).betaNext (Sum.inl p) = Sum.inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_self H.betaNext p

/-- Along its `β`-curve, the first new point is followed by the second one. -/
@[simp]
theorem fingerMove_betaNext_inr_zero :
    (H.fingerMove p hp).betaNext (Sum.inr 0) = Sum.inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_zero H.betaNext p

/-- Along its `β`-curve, the second new point is followed by the old successor of `p`. -/
@[simp]
theorem fingerMove_betaNext_inr_one :
    (H.fingerMove p hp).betaNext (Sum.inr 1) = Sum.inl (H.betaNext p) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inr_one H.betaNext p

/-- Along its `β`-curve, an old point other than `p` is followed by its old successor. -/
@[simp]
theorem fingerMove_betaNext_inl_of_ne {q : Point} (hq : q ≠ p) :
    (H.fingerMove p hp).betaNext (Sum.inl q) = Sum.inl (H.betaNext q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_apply_inl_of_ne H.betaNext p hq

/-- The region to the left of the `α`-arc starting at an old point: the corner bigon for `p`, and
the old region otherwise. -/
@[simp]
theorem fingerMove_alphaLeft_inl (q : Point) :
    (H.fingerMove p hp).alphaLeft (Sum.inl q) =
      if q = p then Sum.inr 0 else Sum.inl (H.alphaLeft q) :=
  (rfl)

/-- The `α`-arc around the tip of the finger has the region beyond the `β`-arc on its left. -/
@[simp]
theorem fingerMove_alphaLeft_inr_zero :
    (H.fingerMove p hp).alphaLeft (Sum.inr 0) = Sum.inl (H.betaLeft p) :=
  (rfl)

/-- The `α`-arc returning from the finger has the corner region on its left. -/
@[simp]
theorem fingerMove_alphaLeft_inr_one :
    (H.fingerMove p hp).alphaLeft (Sum.inr 1) = Sum.inl (H.alphaLeft p) :=
  (rfl)

/-- The region to the right of the `α`-arc starting at an old point is unchanged: the finger lies
in the region to the right of the `α`-arc starting at `p`. -/
@[simp]
theorem fingerMove_alphaRight_inl (q : Point) :
    (H.fingerMove p hp).alphaRight (Sum.inl q) = Sum.inl (H.alphaRight q) :=
  (rfl)

/-- The `α`-arc around the tip of the finger has the tip bigon on its right. -/
@[simp]
theorem fingerMove_alphaRight_inr_zero :
    (H.fingerMove p hp).alphaRight (Sum.inr 0) = Sum.inr 1 :=
  (rfl)

/-- The `α`-arc returning from the finger has the inside of the finger on its right. -/
@[simp]
theorem fingerMove_alphaRight_inr_one :
    (H.fingerMove p hp).alphaRight (Sum.inr 1) = Sum.inl (H.alphaRight p) :=
  (rfl)

/-- The region to the left of the `β`-arc starting at an old point is unchanged. -/
@[simp]
theorem fingerMove_betaLeft_inl (q : Point) :
    (H.fingerMove p hp).betaLeft (Sum.inl q) = Sum.inl (H.betaLeft q) :=
  (rfl)

/-- The `β`-arc between the two new points has the tip bigon on its left. -/
@[simp]
theorem fingerMove_betaLeft_inr_zero :
    (H.fingerMove p hp).betaLeft (Sum.inr 0) = Sum.inr 1 :=
  (rfl)

/-- The `β`-arc leaving the finger has the region beyond the old `β`-arc on its left. -/
@[simp]
theorem fingerMove_betaLeft_inr_one :
    (H.fingerMove p hp).betaLeft (Sum.inr 1) = Sum.inl (H.betaLeft p) :=
  (rfl)

/-- The region to the right of the `β`-arc starting at an old point: the corner bigon for `p`, and
the old region otherwise. -/
@[simp]
theorem fingerMove_betaRight_inl (q : Point) :
    (H.fingerMove p hp).betaRight (Sum.inl q) =
      if q = p then Sum.inr 0 else Sum.inl (H.betaRight q) :=
  (rfl)

/-- The `β`-arc between the two new points has the inside of the finger on its right. -/
@[simp]
theorem fingerMove_betaRight_inr_zero :
    (H.fingerMove p hp).betaRight (Sum.inr 0) = Sum.inl (H.alphaRight p) :=
  (rfl)

/-- The `β`-arc leaving the finger has the corner region on its right. -/
@[simp]
theorem fingerMove_betaRight_inr_one :
    (H.fingerMove p hp).betaRight (Sum.inr 1) = Sum.inl (H.betaRight p) :=
  (rfl)

/-- The basepoints stay in their regions. -/
@[simp]
theorem fingerMove_basepoint : (H.fingerMove p hp).basepoint = Sum.inl ∘ H.basepoint :=
  (rfl)

/-- The predecessor of the first new point along its `α`-curve is `p`. -/
@[simp]
theorem fingerMove_alphaNext_symm_inr_zero :
    (H.fingerMove p hp).alphaNext.symm (Sum.inr 0) = Sum.inl p :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_zero H.alphaNext p

/-- The predecessor of the second new point along its `α`-curve is the first one. -/
@[simp]
theorem fingerMove_alphaNext_symm_inr_one :
    (H.fingerMove p hp).alphaNext.symm (Sum.inr 1) = Sum.inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_one H.alphaNext p

/-- The predecessor of the old successor of `p` along its `α`-curve is the second new point. -/
@[simp]
theorem fingerMove_alphaNext_symm_inl_alphaNext_self :
    (H.fingerMove p hp).alphaNext.symm (Sum.inl (H.alphaNext p)) = Sum.inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_apply_self H.alphaNext p

/-- Along its `α`-curve, an old point other than the old successor of `p` has its old
predecessor. -/
@[simp]
theorem fingerMove_alphaNext_symm_inl_of_ne {q : Point} (hq : q ≠ H.alphaNext p) :
    (H.fingerMove p hp).alphaNext.symm (Sum.inl q) = Sum.inl (H.alphaNext.symm q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_of_ne H.alphaNext p hq

/-- The predecessor of the first new point along its `β`-curve is `p`. -/
@[simp]
theorem fingerMove_betaNext_symm_inr_zero :
    (H.fingerMove p hp).betaNext.symm (Sum.inr 0) = Sum.inl p :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_zero H.betaNext p

/-- The predecessor of the second new point along its `β`-curve is the first one. -/
@[simp]
theorem fingerMove_betaNext_symm_inr_one :
    (H.fingerMove p hp).betaNext.symm (Sum.inr 1) = Sum.inr 0 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inr_one H.betaNext p

/-- The predecessor of the old successor of `p` along its `β`-curve is the second new point. -/
@[simp]
theorem fingerMove_betaNext_symm_inl_betaNext_self :
    (H.fingerMove p hp).betaNext.symm (Sum.inl (H.betaNext p)) = Sum.inr 1 :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_apply_self H.betaNext p

/-- Along its `β`-curve, an old point other than the old successor of `p` has its old
predecessor. -/
@[simp]
theorem fingerMove_betaNext_symm_inl_of_ne {q : Point} (hq : q ≠ H.betaNext p) :
    (H.fingerMove p hp).betaNext.symm (Sum.inl q) = Sum.inl (H.betaNext.symm q) :=
  Equiv.Perm.sumCongr_one_mul_swap_mul_swap_symm_apply_inl_of_ne H.betaNext p hq

/-- The `α`-arc ending at an old point has the region on its left that the old arc ending there
had. -/
@[simp]
theorem fingerMove_alphaLeft_alphaNext_symm_inl (q : Point) :
    (H.fingerMove p hp).alphaLeft ((H.fingerMove p hp).alphaNext.symm (Sum.inl q)) =
      Sum.inl (H.alphaLeft (H.alphaNext.symm q)) :=
  H.alphaLeft_splice_symm_inl p q

/-- The `α`-arc ending at an old point has the region on its right that the old arc ending there
had. -/
@[simp]
theorem fingerMove_alphaRight_alphaNext_symm_inl (q : Point) :
    (H.fingerMove p hp).alphaRight ((H.fingerMove p hp).alphaNext.symm (Sum.inl q)) =
      Sum.inl (H.alphaRight (H.alphaNext.symm q)) :=
  H.alphaRight_splice_symm_inl p q

/-- The `β`-arc ending at an old point has the region on its left that the old arc ending there
had. -/
@[simp]
theorem fingerMove_betaLeft_betaNext_symm_inl (q : Point) :
    (H.fingerMove p hp).betaLeft ((H.fingerMove p hp).betaNext.symm (Sum.inl q)) =
      Sum.inl (H.betaLeft (H.betaNext.symm q)) :=
  H.betaLeft_splice_symm_inl p q

/-- The `β`-arc ending at an old point has the region on its right that the old arc ending there
had. -/
@[simp]
theorem fingerMove_betaRight_betaNext_symm_inl (q : Point) :
    (H.fingerMove p hp).betaRight ((H.fingerMove p hp).betaNext.symm (Sum.inl q)) =
      Sum.inl (H.betaRight (H.betaNext.symm q)) :=
  H.betaRight_splice_symm_inl p q

/-- The boundary of a `1`-chain on the `α`-arcs of the new diagram that is constant on the three
arcs into which the finger cuts the old `α`-arc starting at `p` is the old boundary, with no
coefficient at the new points. -/
theorem alphaArcBoundary_fingerMove_sum_elim (c : Point → ℤ) :
    (H.fingerMove p hp).alphaArcBoundary (Sum.elim c fun _ => c p) =
      Sum.elim (H.alphaArcBoundary c) 0 := by
  ext (q | k)
  · simp only [alphaArcBoundary_apply, Sum.elim_inl]
    exact congrArg (· - c q)
      (Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.alphaNext p
        (f := Sum.elim c fun _ => c p) (g := c) (by simp) (fun r _ => by simp) q)
  · fin_cases k <;> simp

/-- The boundary of a `1`-chain on the `β`-arcs of the new diagram that is constant on the three
arcs into which the finger cuts the old `β`-arc starting at `p` is the old boundary, with no
coefficient at the new points. -/
theorem betaArcBoundary_fingerMove_sum_elim (c : Point → ℤ) :
    (H.fingerMove p hp).betaArcBoundary (Sum.elim c fun _ => c p) =
      Sum.elim (H.betaArcBoundary c) 0 := by
  ext (q | k)
  · simp only [betaArcBoundary_apply, Sum.elim_inl]
    exact congrArg (· - c q)
      (Equiv.Perm.apply_sumCongr_one_mul_swap_mul_swap_symm_apply_inl H.betaNext p
        (f := Sum.elim c fun _ => c p) (g := c) (by simp) (fun r _ => by simp) q)
  · fin_cases k <;> simp

end Construction

section Generator

variable [DecidableEq Point] (p : Point) (hp : H.IsPositiveCrossing p)

/-- A generator of the original diagram is a generator of the diagram after the finger move,
using neither of the new points. -/
def fingerMoveGenerator (x : H.Generator) : (H.fingerMove p hp).Generator :=
  ⟨x.1, fun i => ⟨Sum.inl (x.2 i), (x.2 i).property⟩⟩

@[simp]
theorem fingerMoveGenerator_fst (x : H.Generator) : (H.fingerMoveGenerator p hp x).1 = x.1 :=
  (rfl)

/-- The intersection point of `H.fingerMoveGenerator p hp x` on the `α`-curve `i` is that of
`x`. -/
@[simp]
theorem fingerMoveGenerator_val (x : H.Generator) (i : Fin n) :
    ((H.fingerMoveGenerator p hp x).2 i : Point ⊕ Fin 2) = Sum.inl (x.2 i : Point) :=
  (rfl)

theorem fingerMoveGenerator_injective : Injective (H.fingerMoveGenerator p hp) := by
  intro x y h
  refine H.point_injective (funext fun i => ?_)
  have hi := congrArg (fun g : (H.fingerMove p hp).Generator => (g.2 i : Point ⊕ Fin 2)) h
  simpa using hi

/-- Two old generators agree in the new diagram exactly when they agree. -/
@[simp]
theorem fingerMoveGenerator_inj {x y : H.Generator} :
    H.fingerMoveGenerator p hp x = H.fingerMoveGenerator p hp y ↔ x = y :=
  (H.fingerMoveGenerator_injective p hp).eq_iff

/-- The `0`-chain of an old generator in the new diagram is its old `0`-chain, vanishing at the
new points. -/
@[simp]
theorem generatorChain_fingerMoveGenerator (x : H.Generator) :
    (H.fingerMove p hp).generatorChain (H.fingerMoveGenerator p hp x) =
      Sum.elim (H.generatorChain x) 0 := by
  ext (q | k) <;> simp [HeegaardIntersectionSystem.generatorChain_apply, fingerMoveGenerator]

end Generator

section Domain

variable (p : Point)

/-- **The transport of domains along the finger move.** A domain `D` of the original diagram
becomes the domain with the same multiplicities on the old regions, the multiplicity
`D(R)` of the corner region `R = H.alphaLeft p` on the corner bigon, from which it was cut off,
and `D(R') + D(S) - D(R)` on the tip bigon, where `R' = H.betaLeft p` is the region beyond the
`β`-arc and `S = H.alphaRight p` the region inside the finger. These are the multiplicities
for which the boundary is unchanged: crossing the `α`-curve or the `β`-curve into or out of the
new bigons changes the multiplicity as crossing the old arcs did. -/
def fingerMoveDomain : (Region → ℤ) →+ (Region ⊕ Fin 2 → ℤ) where
  toFun D := Sum.elim D
    ![D (H.alphaLeft p), D (H.betaLeft p) + D (H.alphaRight p) - D (H.alphaLeft p)]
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
    H.fingerMoveDomain p D (Sum.inl r) = D r :=
  (rfl)

@[simp]
theorem fingerMoveDomain_inr_zero (D : Region → ℤ) :
    H.fingerMoveDomain p D (Sum.inr 0) = D (H.alphaLeft p) :=
  (rfl)

@[simp]
theorem fingerMoveDomain_inr_one (D : Region → ℤ) :
    H.fingerMoveDomain p D (Sum.inr 1) =
      D (H.betaLeft p) + D (H.alphaRight p) - D (H.alphaLeft p) :=
  (rfl)

/-- Restricting a transported domain to the old regions recovers it. -/
@[simp]
theorem fingerMoveDomain_comp_inl (D : Region → ℤ) : H.fingerMoveDomain p D ∘ Sum.inl = D :=
  (rfl)

theorem fingerMoveDomain_injective : Injective (H.fingerMoveDomain p) :=
  fun D E h => by simpa using congrArg (· ∘ Sum.inl) h

variable [DecidableEq Point] (hp : H.IsPositiveCrossing p)

/-- The `α`-part of the boundary of a transported domain is the old one, with the coefficient of
the old arc starting at `p` on each of the three arcs into which the finger cuts it. -/
theorem alphaBoundary_fingerMove_fingerMoveDomain (D : Region → ℤ) :
    (H.fingerMove p hp).alphaBoundary (H.fingerMoveDomain p D) =
      Sum.elim (H.alphaBoundary D) fun _ => H.alphaBoundary D p := by
  ext (q | k)
  · by_cases hq : q = p
    · subst hq
      simp
    · simp [hq]
  · fin_cases k
    · simp
      ring
    · simp

/-- The `β`-part of the boundary of a transported domain is the old one, with the coefficient of
the old arc starting at `p` on each of the three arcs into which the finger cuts it. -/
theorem betaBoundary_fingerMove_fingerMoveDomain (D : Region → ℤ) :
    (H.fingerMove p hp).betaBoundary (H.fingerMoveDomain p D) =
      Sum.elim (H.betaBoundary D) fun _ => H.betaBoundary D p := by
  have h := hp.2.2.1
  ext (q | k)
  · by_cases hq : q = p
    · subst hq
      simp [h]
    · simp [hq]
  · fin_cases k
    · simp [h]
      ring
    · simp

/-- A domain of the new diagram whose boundary has no corner at the two new points, as read along
the `α`-curve at the second one and along the `β`-curve at the first one, is the transport of its
restriction to the old regions. -/
private theorem eq_fingerMoveDomain_of_arcBoundary {D : Region ⊕ Fin 2 → ℤ}
    (hα : (H.fingerMove p hp).alphaArcBoundary ((H.fingerMove p hp).alphaBoundary D)
      (Sum.inr 1) = 0)
    (hβ : (H.fingerMove p hp).betaArcBoundary ((H.fingerMove p hp).betaBoundary D)
      (Sum.inr 0) = 0) :
    D = H.fingerMoveDomain p (D ∘ Sum.inl) := by
  simp only [Fin.isValue, alphaArcBoundary_apply, fingerMove_alphaNext_symm_inr_one,
    alphaBoundary_apply, fingerMove_alphaLeft_inr_zero, fingerMove_alphaRight_inr_zero,
    fingerMove_alphaLeft_inr_one, fingerMove_alphaRight_inr_one, betaArcBoundary_apply,
    fingerMove_betaNext_symm_inr_zero, betaBoundary_apply, fingerMove_betaLeft_inl,
    fingerMove_betaRight_inl, ↓reduceIte, fingerMove_betaLeft_inr_zero,
    fingerMove_betaRight_inr_zero] at hα hβ
  -- The tip carries `D(R') + D(S) - D(R)` and the corner bigon `D(R)`.
  have h₁ : D (Sum.inr 1) = D (Sum.inl (H.betaLeft p)) + D (Sum.inl (H.alphaRight p)) -
      D (Sum.inl (H.alphaLeft p)) := by
    omega
  have h₀ : D (Sum.inr 0) = D (Sum.inl (H.alphaLeft p)) := by
    omega
  ext (r | k)
  · rfl
  · fin_cases k
    · exact h₀
    · exact h₁

variable {p hp} {x y : H.Generator}

/-- A transported domain connects the old generators `x` and `y` in the new diagram exactly when
it connects them in the old one. -/
theorem isDomainBetween_fingerMove_fingerMoveDomain_iff {D : Region → ℤ} :
    (H.fingerMove p hp).IsDomainBetween (H.fingerMoveGenerator p hp x)
        (H.fingerMoveGenerator p hp y) (H.fingerMoveDomain p D) ↔ H.IsDomainBetween x y D := by
  simp only [isDomainBetween_iff, alphaBoundary_fingerMove_fingerMoveDomain,
    betaBoundary_fingerMove_fingerMoveDomain, alphaArcBoundary_fingerMove_sum_elim,
    betaArcBoundary_fingerMove_sum_elim, generatorChain_fingerMoveGenerator]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨funext fun q => by simpa using congrFun h₁ (Sum.inl q),
      funext fun q => by simpa using congrFun h₂ (Sum.inl q)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨funext fun q => ?_, funext fun q => ?_⟩ <;> rcases q with q | k <;> simp [h₁, h₂]

/-- A domain of the new diagram connects two old generators exactly when it is the transport of
its restriction to the old regions and that restriction connects them in the old diagram. -/
theorem isDomainBetween_fingerMove_iff {D : Region ⊕ Fin 2 → ℤ} :
    (H.fingerMove p hp).IsDomainBetween (H.fingerMoveGenerator p hp x)
        (H.fingerMoveGenerator p hp y) D ↔
      D = H.fingerMoveDomain p (D ∘ Sum.inl) ∧ H.IsDomainBetween x y (D ∘ Sum.inl) := by
  constructor
  · intro h
    have hD := H.eq_fingerMoveDomain_of_arcBoundary p hp
      (by simpa using congrFun (isDomainBetween_iff.mp h).1 (Sum.inr 1))
      (by simpa using congrFun (isDomainBetween_iff.mp h).2 (Sum.inr 0))
    rw [hD] at h
    exact ⟨hD, (H.isDomainBetween_fingerMove_fingerMoveDomain_iff).mp h⟩
  · rintro ⟨hD, h⟩
    rw [hD]
    exact (H.isDomainBetween_fingerMove_fingerMoveDomain_iff).mpr h

/-- A transported domain is periodic in the new diagram exactly when it is periodic in the old
one. -/
theorem fingerMoveDomain_mem_periodicDomains_fingerMove_iff {P : Region → ℤ} :
    H.fingerMoveDomain p P ∈ (H.fingerMove p hp).periodicDomains ↔ P ∈ H.periodicDomains := by
  simp only [mem_periodicDomains_iff, alphaBoundary_fingerMove_fingerMoveDomain,
    betaBoundary_fingerMove_fingerMoveDomain, alphaArcBoundary_fingerMove_sum_elim,
    betaArcBoundary_fingerMove_sum_elim, fingerMove_basepoint, comp_apply, fingerMoveDomain_inl]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨h₀, funext fun q => by simpa using congrFun h₁ (Sum.inl q),
      funext fun q => by simpa using congrFun h₂ (Sum.inl q)⟩
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨h₀, by simp [h₁], by simp [h₂]⟩

/-- A domain of the new diagram is periodic exactly when it is the transport of its restriction
to the old regions and that restriction is periodic. -/
theorem mem_periodicDomains_fingerMove_iff {P : Region ⊕ Fin 2 → ℤ} :
    P ∈ (H.fingerMove p hp).periodicDomains ↔
      P = H.fingerMoveDomain p (P ∘ Sum.inl) ∧ P ∘ Sum.inl ∈ H.periodicDomains := by
  constructor
  · intro h
    have hP := H.eq_fingerMoveDomain_of_arcBoundary p hp
      (by rw [(mem_periodicDomains_iff.mp h).2.1]; rfl)
      (by rw [(mem_periodicDomains_iff.mp h).2.2]; rfl)
    rw [hP] at h
    exact ⟨hP, (H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff).mp h⟩
  · rintro ⟨hP, h⟩
    rw [hP]
    exact (H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff).mpr h

variable (p hp)

/-- **The periodic domains are unchanged by a finger move**: transporting domains identifies the
periodic domains of the original diagram with those of the new one. -/
def fingerMovePeriodicDomainsEquiv :
    H.periodicDomains ≃+ (H.fingerMove p hp).periodicDomains where
  toFun P := ⟨H.fingerMoveDomain p P,
    (H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff).mpr P.property⟩
  invFun P := ⟨(P : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl,
    ((H.mem_periodicDomains_fingerMove_iff).mp P.property).2⟩
  left_inv _ := rfl
  right_inv P := Subtype.ext ((H.mem_periodicDomains_fingerMove_iff).mp P.property).1.symm
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp]
theorem coe_fingerMovePeriodicDomainsEquiv_apply (P : H.periodicDomains) :
    (H.fingerMovePeriodicDomainsEquiv p hp P : Region ⊕ Fin 2 → ℤ) = H.fingerMoveDomain p P :=
  (rfl)

@[simp]
theorem coe_fingerMovePeriodicDomainsEquiv_symm_apply
    (P : (H.fingerMove p hp).periodicDomains) :
    ((H.fingerMovePeriodicDomainsEquiv p hp).symm P : Region → ℤ) =
      (P : Region ⊕ Fin 2 → ℤ) ∘ Sum.inl :=
  (rfl)

/-- A finger move preserves weak admissibility: a nonnegative periodic domain of the new diagram
restricts to a nonnegative periodic domain of the old one. -/
theorem WeaklyAdmissible.fingerMove (h : H.WeaklyAdmissible) :
    (H.fingerMove p hp).WeaklyAdmissible := by
  rw [weaklyAdmissible_iff] at h ⊢
  intro P hP hP₀
  obtain ⟨hPeq, hP'⟩ := (H.mem_periodicDomains_fingerMove_iff).mp hP
  rw [hPeq, h _ hP' fun r => hP₀ (Sum.inl r), map_zero]

end Domain

section MaslovIndex

variable [DecidableEq Point] (p : Point) (hp : H.IsPositiveCrossing p)

/-- The Euler characteristics of the regions after the finger move: the old regions keep theirs,
and the two new bigons are discs. -/
def fingerMoveEuler (χ : Region → ℤ) : Region ⊕ Fin 2 → ℤ :=
  Sum.elim χ 1

@[simp]
theorem fingerMoveEuler_inl (χ : Region → ℤ) (r : Region) : fingerMoveEuler χ (Sum.inl r) = χ r :=
  (rfl)

@[simp]
theorem fingerMoveEuler_inr (χ : Region → ℤ) (k : Fin 2) : fingerMoveEuler χ (Sum.inr k) = 1 :=
  (rfl)

/-- At an old point the point measure of a transported domain is the old one. -/
theorem pointMeasure_fingerMove_fingerMoveDomain_inl (D : Region → ℤ) (q : Point) :
    (H.fingerMove p hp).pointMeasure (H.fingerMoveDomain p D) (Sum.inl q) =
      H.pointMeasure D q := by
  rw [pointMeasure_apply, pointMeasure_apply]
  by_cases hq : q = p
  · subst hq
    simp
  · simp [hq]

/-- At each new point the point measure of a transported domain, the average of its multiplicities
in the four corners there, is `(D(R') + D(S)) / 2`. The corners are `R'`, `S`, the tip, with
multiplicity `D(R') + D(S) - D(R)`, and one corner with multiplicity `D(R)`: the corner bigon at
`Sum.inr 0` and `R` itself at `Sum.inr 1`. -/
theorem pointMeasure_fingerMove_fingerMoveDomain_inr (D : Region → ℤ) (k : Fin 2) :
    (H.fingerMove p hp).pointMeasure (H.fingerMoveDomain p D) (Sum.inr k) =
      ((D (H.betaLeft p) : ℚ) + D (H.alphaRight p)) / 2 := by
  fin_cases k <;> simp <;> ring

/-- The point measure of a transported domain at an old generator is the old one. -/
theorem generatorPointMeasure_fingerMove_fingerMoveGenerator (x : H.Generator)
    (D : Region → ℤ) :
    (H.fingerMove p hp).generatorPointMeasure (H.fingerMoveGenerator p hp x)
        (H.fingerMoveDomain p D) = H.generatorPointMeasure x D := by
  simp only [generatorPointMeasure_apply, HeegaardIntersectionSystem.point_apply,
    fingerMoveGenerator_val, pointMeasure_fingerMove_fingerMoveDomain_inl]

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The Euler measure of a transported domain is the old one: the two new bigons add
`D(R') + D(S)` to the Euler characteristic term, and the two new points take it away again in
point measure. -/
theorem eulerMeasure_fingerMove_fingerMoveDomain (χ : Region → ℤ) (D : Region → ℤ) :
    (H.fingerMove p hp).eulerMeasure (fingerMoveEuler χ) (H.fingerMoveDomain p D) =
      H.eulerMeasure χ D := by
  rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fingerMoveEuler_inl, fingerMoveEuler_inr, fingerMoveDomain_inl,
    pointMeasure_fingerMove_fingerMoveDomain_inl, pointMeasure_fingerMove_fingerMoveDomain_inr,
    Fin.sum_univ_two, fingerMoveDomain_inr_zero, fingerMoveDomain_inr_one]
  push_cast
  ring

/-- **The Maslov index is unchanged by a finger move**: a transported domain between old
generators has the Maslov index of the original domain. -/
theorem maslovIndex_fingerMove_fingerMoveDomain (χ : Region → ℤ) (x y : H.Generator)
    (D : Region → ℤ) :
    (H.fingerMove p hp).maslovIndex (fingerMoveEuler χ) (H.fingerMoveGenerator p hp x)
        (H.fingerMoveGenerator p hp y) (H.fingerMoveDomain p D) = H.maslovIndex χ x y D := by
  rw [maslovIndex_apply, maslovIndex_apply, eulerMeasure_fingerMove_fingerMoveDomain,
    generatorPointMeasure_fingerMove_fingerMoveGenerator,
    generatorPointMeasure_fingerMove_fingerMoveGenerator]

/-- The periodic Maslov indices at an old generator are unchanged by a finger move. -/
theorem periodicMaslovIndices_fingerMove (χ : Region → ℤ) (x : H.Generator) :
    (H.fingerMove p hp).periodicMaslovIndices (fingerMoveEuler χ) (H.fingerMoveGenerator p hp x) =
      H.periodicMaslovIndices χ x := by
  ext q
  simp only [mem_periodicMaslovIndices_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨hPeq, hP'⟩ := (H.mem_periodicDomains_fingerMove_iff).mp hP
    exact ⟨_, hP', by
      rw [hPeq, maslovIndex_fingerMove_fingerMoveDomain, fingerMoveDomain_comp_inl]⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, (H.fingerMoveDomain_mem_periodicDomains_fingerMove_iff).mpr hP,
      maslovIndex_fingerMove_fingerMoveDomain ..⟩

variable {χ : Region → ℤ} {x : H.Generator}

/-- A finger move preserves weak admissibility at an old generator. -/
theorem WeaklyAdmissibleAt.fingerMove (h : H.WeaklyAdmissibleAt χ x) :
    (H.fingerMove p hp).WeaklyAdmissibleAt (fingerMoveEuler χ) (H.fingerMoveGenerator p hp x) := by
  rw [weaklyAdmissibleAt_iff] at h ⊢
  intro P hP hμ hP₀
  obtain ⟨hPeq, hP'⟩ := (H.mem_periodicDomains_fingerMove_iff).mp hP
  rw [hPeq, maslovIndex_fingerMove_fingerMoveDomain] at hμ
  rw [hPeq, h _ hP' hμ fun r => hP₀ (Sum.inl r), map_zero]

/-- A finger move preserves strong admissibility at an old generator. -/
theorem StronglyAdmissible.fingerMove (h : H.StronglyAdmissible χ x) :
    (H.fingerMove p hp).StronglyAdmissible (fingerMoveEuler χ) (H.fingerMoveGenerator p hp x) := by
  rw [stronglyAdmissible_iff] at h ⊢
  intro P hP hP₀ hμ
  obtain ⟨hPeq, hP'⟩ := (H.mem_periodicDomains_fingerMove_iff).mp hP
  rw [hPeq, maslovIndex_fingerMove_fingerMoveDomain] at hμ ⊢
  obtain ⟨r, hr⟩ := h _ hP' (fun h0 => hP₀ (by rw [hPeq, h0, map_zero])) hμ
  exact ⟨Sum.inl r, hr⟩

end MaslovIndex

end HeegaardRegionSystem

end TauCeti
