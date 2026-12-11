/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Group.AddSubgroup.NonnegativeCoset
public import TauCeti.Algebra.Group.AddSubgroup.PositiveWeights
public import TauCeti.LowDimTopology.Heegaard.Domain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Heegaard quadruple diagrams: rectangle domains and weak admissibility

A pointed Heegaard quadruple diagram `(Σ, α, β, γ, δ, z)` carries four families of `n` attaching
curves. The associativity of the holomorphic triangle maps of Heegaard Floer homology, which gives
the composition law of the maps induced by cobordisms, and the surgery exact triangle are proved by
counting Whitney rectangles: maps of a square whose four edges go, in order, to the tori `T_α`,
`T_β`, `T_γ` and `T_δ`, with corners at generators `x ∈ T_α ∩ T_β`, `y ∈ T_β ∩ T_γ`,
`v ∈ T_γ ∩ T_δ` and `u ∈ T_α ∩ T_δ`. As for Whitney disks and triangles, the class of a rectangle
is recorded by its *domain*, the integral combination of the regions of `Σ - α - β - γ - δ` given
by its local multiplicities.

This file records the incidence data that rectangle domains need, in the same form as
`TauCeti.HeegaardTripleRegionSystem` does for three curve families. The intersection points come
in six kinds, recorded by six intersection systems (`TauCeti.HeegaardIntersectionSystem`); their
generators are the possible corners. The points on an `α`-curve are its `α ∩ β`, `α ∩ γ` and
`α ∩ δ` points, in this order, and similarly for the other families: the points of each family are
listed by the other family they meet, in the order `α`, `β`, `γ`, `δ`. As for triples, the data
does not assert that the region labels are the connected components of the complement of an actual
quadruple of curve families on a surface.

The boundary of the domain of a rectangle with corners `x`, `y`, `v`, `u` runs along `α` from `x`
to `u`, along `δ` from `u` to `v`, along `γ` from `v` to `y` and along `β` from `y` to `x`
(`TauCeti.HeegaardQuadrupleRegionSystem.IsRectangleDomain`). A rectangle degenerates into two
triangles in two ways, by pinching either diagonal. Accordingly, juxtaposing a triangle domain of
the triple `(α, β, γ)` with corners `x`, `y`, `w` and one of `(α, γ, δ)` with corners `w`, `v`, `u`
gives a rectangle domain
(`IsAlphaBetaGammaTriangleDomain.add_isAlphaGammaDeltaTriangleDomain`), and so does juxtaposing a
triangle domain of `(β, γ, δ)` with corners `y`, `v`, `t` and one of `(α, β, δ)` with corners `x`,
`t`, `u` (`IsBetaGammaDeltaTriangleDomain.add_isAlphaBetaDeltaTriangleDomain`). These are the two
compositions of triangle maps, `F_{αγδ} (F_{αβγ} (x ⊗ y) ⊗ v)` and
`F_{αβδ} (x ⊗ F_{βγδ} (y ⊗ v))`, whose comparison is the associativity of the triangle maps.
Juxtaposing disk domains of the four diagrams `(α, β)`, `(β, γ)`, `(γ, δ)` and `(α, δ)` at the
corners of a rectangle domain gives rectangle domains, as for triangles.

Two rectangle domains with the same corners and basepoint multiplicities differ by a *quadruply
periodic domain*, one whose boundary is a sum of whole curves. Among these are the sums of *doubly
periodic domains*, the periodic domains of the six Heegaard diagrams formed by two of the four
families. Ozsváth and Szabó call a quadruple *weakly admissible* when every nonzero sum of doubly
periodic domains has both positive and negative coefficients
(`TauCeti.HeegaardQuadrupleRegionSystem.WeaklyAdmissible`); then each class of domains modulo
these sums contains only finitely many nonnegative domains
(`TauCeti.HeegaardQuadrupleRegionSystem.WeaklyAdmissible.finite_setOf_nonneg_sub_mem`), which is the
finiteness behind the rectangle counts. As for triples, the condition quantifies over all doubly
periodic domains, without restricting to those with zero pairing against the first Chern class of
a spin^c structure.

## Main definitions

In the namespace `TauCeti.HeegaardQuadrupleRegionSystem`:

* `TauCeti.HeegaardQuadrupleRegionSystem`: the incidence data of a pointed Heegaard quadruple
  diagram.
* `IsRectangleDomain`: `D` is a domain of a rectangle with corners `x`, `y`, `v`, `u`.
* `IsAlphaBetaGammaTriangleDomain`, `IsAlphaGammaDeltaTriangleDomain`,
  `IsAlphaBetaDeltaTriangleDomain` and `IsBetaGammaDeltaTriangleDomain`: triangle domains of the
  four triples of the quadruple, read in the regions of the quadruple.
* `IsAlphaBetaDomainBetween`, `IsBetaGammaDomainBetween`, `IsGammaDeltaDomainBetween` and
  `IsAlphaDeltaDomainBetween`: domains of the Heegaard diagrams at the corners of a rectangle.
* `quadruplyPeriodicDomains` and `doublyPeriodicDomains`: the quadruply periodic domains and the
  sums of periodic domains of the six Heegaard diagrams of the quadruple.
* `WeaklyAdmissible`: every nonzero sum of doubly periodic domains has both positive and negative
  coefficients.

## Main results

In the namespace `TauCeti.HeegaardQuadrupleRegionSystem`:

* `boundary_boundary_alphaBeta_eq_zero` and its five counterparts: the full boundary of every
  domain is a cycle.
* `mem_quadruplyPeriodicDomains_iff_exists_curves`: a domain is quadruply periodic exactly when it
  avoids the basepoints and its boundary is a combination of whole curves.
* `IsRectangleDomain.sub_mem_quadruplyPeriodicDomains_iff`: the rectangle domains with given
  corners and basepoint multiplicities form a coset of the quadruply periodic domains.
* `IsAlphaBetaGammaTriangleDomain.add_isAlphaGammaDeltaTriangleDomain` and
  `IsBetaGammaDeltaTriangleDomain.add_isAlphaBetaDeltaTriangleDomain`: the two degenerations of a
  rectangle into a pair of triangles.
* `IsAlphaBetaDomainBetween.add_isRectangleDomain` and its three counterparts: juxtaposition of
  disk domains with rectangle domains at the four corners.
* `IsRectangleDomain.sub_mem_doublyPeriodicDomains_sup_zmultiples_one`: in a singly pointed
  quadruple whose quadruply periodic domains are sums of doubly periodic domains, the rectangle
  domains with given corners lie in one class, up to copies of the whole surface.
* `weaklyAdmissible_iff_exists_pos_forall_sum_mul_eq_zero`: weak admissibility is the existence of
  a strictly positive area form vanishing on doubly periodic domains.
* `WeaklyAdmissible.finite_setOf_nonneg_sub_mem` and
  `weaklyAdmissible_iff_forall_finite_setOf_nonneg_sub_mem`: weak admissibility is the finiteness
  of the nonnegative domains in each class.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8.4 (Heegaard quadruples, Whitney
  rectangles, their admissibility and the associativity of the triangle maps).
* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), for domains of Whitney polygons and
  their corner conditions.
-/

public section

open Finset

namespace TauCeti

universe u₁ u₂ u₃ u₄ u₅ u₆ v w

/-- The incidence data of a pointed Heegaard quadruple diagram `(Σ, α, β, γ, δ, z)` needed for
rectangle domains. The intersection points of the six kinds are recorded by six intersection
systems; each labels a point by its curve in the earlier family of `α, β, γ, δ` (its `alpha` label)
and by its curve in the later family (its `beta` label). The points on each family are listed by
the other family they meet, in the order `α`, `β`, `γ`, `δ`: the `α`-points are
`PointAB ⊕ PointAC ⊕ PointAD`, the `β`-points `PointAB ⊕ PointBC ⊕ PointBD`, the `γ`-points
`PointAC ⊕ PointBC ⊕ PointCD` and the `δ`-points `PointAD ⊕ PointBD ⊕ PointCD`. For each family
the data records the next point along the oriented curve, the regions to the left and right of the
arc starting at each point, compatibility of the region labels at every crossing, and the region
containing each basepoint. The data does not assert that the labels are the connected
complementary regions of a particular quadruple of curve families on a surface. -/
@[ext]
structure HeegaardQuadrupleRegionSystem (n : ℕ) (PointAB : Type u₁) (PointBC : Type u₂)
    (PointCD : Type u₃) (PointAD : Type u₄) (PointAC : Type u₅) (PointBD : Type u₆)
    (Region : Type v) (Basepoint : Type w) where
  /-- The labels of the points of `α ∩ β` by their `α`- and `β`-curves. -/
  alphaBeta : HeegaardIntersectionSystem n PointAB
  /-- The labels of the points of `β ∩ γ` by their `β`-curve (`alpha`) and `γ`-curve (`beta`). -/
  betaGamma : HeegaardIntersectionSystem n PointBC
  /-- The labels of the points of `γ ∩ δ` by their `γ`-curve (`alpha`) and `δ`-curve (`beta`). -/
  gammaDelta : HeegaardIntersectionSystem n PointCD
  /-- The labels of the points of `α ∩ δ` by their `α`-curve (`alpha`) and `δ`-curve (`beta`). -/
  alphaDelta : HeegaardIntersectionSystem n PointAD
  /-- The labels of the points of `α ∩ γ` by their `α`-curve (`alpha`) and `γ`-curve (`beta`). -/
  alphaGamma : HeegaardIntersectionSystem n PointAC
  /-- The labels of the points of `β ∩ δ` by their `β`-curve (`alpha`) and `δ`-curve (`beta`). -/
  betaDelta : HeegaardIntersectionSystem n PointBD
  /-- The next point along the oriented `α`-curve. -/
  alphaNext : Equiv.Perm (PointAB ⊕ PointAC ⊕ PointAD)
  /-- The points on a nonempty `α`-curve form one cycle of `alphaNext`. -/
  alphaNext_isCycleOn (i : Fin n) :
    alphaNext.IsCycleOn
      {p | Sum.elim alphaBeta.alpha (Sum.elim alphaGamma.alpha alphaDelta.alpha) p = i}
  /-- The next point along the oriented `β`-curve. -/
  betaNext : Equiv.Perm (PointAB ⊕ PointBC ⊕ PointBD)
  /-- The points on a nonempty `β`-curve form one cycle of `betaNext`. -/
  betaNext_isCycleOn (j : Fin n) :
    betaNext.IsCycleOn
      {p | Sum.elim alphaBeta.beta (Sum.elim betaGamma.alpha betaDelta.alpha) p = j}
  /-- The next point along the oriented `γ`-curve. -/
  gammaNext : Equiv.Perm (PointAC ⊕ PointBC ⊕ PointCD)
  /-- The points on a nonempty `γ`-curve form one cycle of `gammaNext`. -/
  gammaNext_isCycleOn (k : Fin n) :
    gammaNext.IsCycleOn
      {p | Sum.elim alphaGamma.beta (Sum.elim betaGamma.beta gammaDelta.alpha) p = k}
  /-- The next point along the oriented `δ`-curve. -/
  deltaNext : Equiv.Perm (PointAD ⊕ PointBD ⊕ PointCD)
  /-- The points on a nonempty `δ`-curve form one cycle of `deltaNext`. -/
  deltaNext_isCycleOn (l : Fin n) :
    deltaNext.IsCycleOn
      {p | Sum.elim alphaDelta.beta (Sum.elim betaDelta.beta gammaDelta.beta) p = l}
  /-- The region to the left of the `α`-arc starting at a point. -/
  alphaLeft : PointAB ⊕ PointAC ⊕ PointAD → Region
  /-- The region to the right of the `α`-arc starting at a point. -/
  alphaRight : PointAB ⊕ PointAC ⊕ PointAD → Region
  /-- The region to the left of the `β`-arc starting at a point. -/
  betaLeft : PointAB ⊕ PointBC ⊕ PointBD → Region
  /-- The region to the right of the `β`-arc starting at a point. -/
  betaRight : PointAB ⊕ PointBC ⊕ PointBD → Region
  /-- The region to the left of the `γ`-arc starting at a point. -/
  gammaLeft : PointAC ⊕ PointBC ⊕ PointCD → Region
  /-- The region to the right of the `γ`-arc starting at a point. -/
  gammaRight : PointAC ⊕ PointBC ⊕ PointCD → Region
  /-- The region to the left of the `δ`-arc starting at a point. -/
  deltaLeft : PointAD ⊕ PointBD ⊕ PointCD → Region
  /-- The region to the right of the `δ`-arc starting at a point. -/
  deltaRight : PointAD ⊕ PointBD ⊕ PointCD → Region
  /-- The region labels agree around each crossing of an `α`- and a `β`-curve. -/
  crossing_alphaBeta (p : PointAB) :
    HeegaardRegionSystem.IsCrossingCompatible alphaNext alphaLeft alphaRight betaNext
      betaLeft betaRight (.inl p) (.inl p)
  /-- The region labels agree around each crossing of an `α`- and a `γ`-curve. -/
  crossing_alphaGamma (p : PointAC) :
    HeegaardRegionSystem.IsCrossingCompatible alphaNext alphaLeft alphaRight gammaNext
      gammaLeft gammaRight (.inr (.inl p)) (.inl p)
  /-- The region labels agree around each crossing of an `α`- and a `δ`-curve. -/
  crossing_alphaDelta (p : PointAD) :
    HeegaardRegionSystem.IsCrossingCompatible alphaNext alphaLeft alphaRight deltaNext
      deltaLeft deltaRight (.inr (.inr p)) (.inl p)
  /-- The region labels agree around each crossing of a `β`- and a `γ`-curve. -/
  crossing_betaGamma (p : PointBC) :
    HeegaardRegionSystem.IsCrossingCompatible betaNext betaLeft betaRight gammaNext
      gammaLeft gammaRight (.inr (.inl p)) (.inr (.inl p))
  /-- The region labels agree around each crossing of a `β`- and a `δ`-curve. -/
  crossing_betaDelta (p : PointBD) :
    HeegaardRegionSystem.IsCrossingCompatible betaNext betaLeft betaRight deltaNext
      deltaLeft deltaRight (.inr (.inr p)) (.inr (.inl p))
  /-- The region labels agree around each crossing of a `γ`- and a `δ`-curve. -/
  crossing_gammaDelta (p : PointCD) :
    HeegaardRegionSystem.IsCrossingCompatible gammaNext gammaLeft gammaRight deltaNext
      deltaLeft deltaRight (.inr (.inr p)) (.inr (.inr p))
  /-- The region containing a basepoint. -/
  basepoint : Basepoint → Region

namespace HeegaardQuadrupleRegionSystem

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointCD : Type u₃} {PointAD : Type u₄}
  {PointAC : Type u₅} {PointBD : Type u₆} {Region : Type v} {Basepoint : Type w}
  (Q : HeegaardQuadrupleRegionSystem n PointAB PointBC PointCD PointAD PointAC PointBD Region
    Basepoint)

section Boundary

/-- The `α`-part `∂D ∩ α` of the boundary of a domain, as a `1`-chain on the `α`-arcs: its
coefficient on the arc starting at `p` is the multiplicity of `D` to the left of the arc minus
the multiplicity to its right. -/
def alphaBoundary : (Region → ℤ) →+ (PointAB ⊕ PointAC ⊕ PointAD → ℤ) where
  toFun D p := D (Q.alphaLeft p) - D (Q.alphaRight p)
  map_zero' := by ext; simp
  map_add' D E := by ext; simp only [Pi.add_apply]; abel

/-- The `β`-part `∂D ∩ β` of the boundary of a domain, as a `1`-chain on the `β`-arcs. -/
def betaBoundary : (Region → ℤ) →+ (PointAB ⊕ PointBC ⊕ PointBD → ℤ) where
  toFun D p := D (Q.betaLeft p) - D (Q.betaRight p)
  map_zero' := by ext; simp
  map_add' D E := by ext; simp only [Pi.add_apply]; abel

/-- The `γ`-part `∂D ∩ γ` of the boundary of a domain, as a `1`-chain on the `γ`-arcs. -/
def gammaBoundary : (Region → ℤ) →+ (PointAC ⊕ PointBC ⊕ PointCD → ℤ) where
  toFun D p := D (Q.gammaLeft p) - D (Q.gammaRight p)
  map_zero' := by ext; simp
  map_add' D E := by ext; simp only [Pi.add_apply]; abel

/-- The `δ`-part `∂D ∩ δ` of the boundary of a domain, as a `1`-chain on the `δ`-arcs. -/
def deltaBoundary : (Region → ℤ) →+ (PointAD ⊕ PointBD ⊕ PointCD → ℤ) where
  toFun D p := D (Q.deltaLeft p) - D (Q.deltaRight p)
  map_zero' := by ext; simp
  map_add' D E := by ext; simp only [Pi.add_apply]; abel

@[simp]
theorem alphaBoundary_apply (D : Region → ℤ) (p : PointAB ⊕ PointAC ⊕ PointAD) :
    Q.alphaBoundary D p = D (Q.alphaLeft p) - D (Q.alphaRight p) :=
  (rfl)

@[simp]
theorem betaBoundary_apply (D : Region → ℤ) (p : PointAB ⊕ PointBC ⊕ PointBD) :
    Q.betaBoundary D p = D (Q.betaLeft p) - D (Q.betaRight p) :=
  (rfl)

@[simp]
theorem gammaBoundary_apply (D : Region → ℤ) (p : PointAC ⊕ PointBC ⊕ PointCD) :
    Q.gammaBoundary D p = D (Q.gammaLeft p) - D (Q.gammaRight p) :=
  (rfl)

@[simp]
theorem deltaBoundary_apply (D : Region → ℤ) (p : PointAD ⊕ PointBD ⊕ PointCD) :
    Q.deltaBoundary D p = D (Q.deltaLeft p) - D (Q.deltaRight p) :=
  (rfl)

/-- The whole surface, the domain with multiplicity one in every region, has no `α`-boundary. -/
@[simp]
theorem alphaBoundary_one : Q.alphaBoundary 1 = 0 := by
  ext
  simp

/-- The whole surface, the domain with multiplicity one in every region, has no `β`-boundary. -/
@[simp]
theorem betaBoundary_one : Q.betaBoundary 1 = 0 := by
  ext
  simp

/-- The whole surface, the domain with multiplicity one in every region, has no `γ`-boundary. -/
@[simp]
theorem gammaBoundary_one : Q.gammaBoundary 1 = 0 := by
  ext
  simp

/-- The whole surface, the domain with multiplicity one in every region, has no `δ`-boundary. -/
@[simp]
theorem deltaBoundary_one : Q.deltaBoundary 1 = 0 := by
  ext
  simp

/-- The boundary of a `1`-chain on the `α`-arcs, indexed by starting points: the coefficient at
`q` is that of the arc ending at `q` minus that of the arc starting at `q`. -/
def alphaArcBoundary : (PointAB ⊕ PointAC ⊕ PointAD → ℤ) →+ (PointAB ⊕ PointAC ⊕ PointAD → ℤ) where
  toFun c q := c (Q.alphaNext.symm q) - c q
  map_zero' := by ext; simp
  map_add' c d := by ext; simp only [Pi.add_apply]; abel

/-- The boundary of a `1`-chain on the `β`-arcs, indexed by starting points. -/
def betaArcBoundary : (PointAB ⊕ PointBC ⊕ PointBD → ℤ) →+ (PointAB ⊕ PointBC ⊕ PointBD → ℤ) where
  toFun c q := c (Q.betaNext.symm q) - c q
  map_zero' := by ext; simp
  map_add' c d := by ext; simp only [Pi.add_apply]; abel

/-- The boundary of a `1`-chain on the `γ`-arcs, indexed by starting points. -/
def gammaArcBoundary : (PointAC ⊕ PointBC ⊕ PointCD → ℤ) →+ (PointAC ⊕ PointBC ⊕ PointCD → ℤ) where
  toFun c q := c (Q.gammaNext.symm q) - c q
  map_zero' := by ext; simp
  map_add' c d := by ext; simp only [Pi.add_apply]; abel

/-- The boundary of a `1`-chain on the `δ`-arcs, indexed by starting points. -/
def deltaArcBoundary : (PointAD ⊕ PointBD ⊕ PointCD → ℤ) →+ (PointAD ⊕ PointBD ⊕ PointCD → ℤ) where
  toFun c q := c (Q.deltaNext.symm q) - c q
  map_zero' := by ext; simp
  map_add' c d := by ext; simp only [Pi.add_apply]; abel

@[simp]
theorem alphaArcBoundary_apply (c : PointAB ⊕ PointAC ⊕ PointAD → ℤ)
    (q : PointAB ⊕ PointAC ⊕ PointAD) :
    Q.alphaArcBoundary c q = c (Q.alphaNext.symm q) - c q :=
  (rfl)

@[simp]
theorem betaArcBoundary_apply (c : PointAB ⊕ PointBC ⊕ PointBD → ℤ)
    (q : PointAB ⊕ PointBC ⊕ PointBD) :
    Q.betaArcBoundary c q = c (Q.betaNext.symm q) - c q :=
  (rfl)

@[simp]
theorem gammaArcBoundary_apply (c : PointAC ⊕ PointBC ⊕ PointCD → ℤ)
    (q : PointAC ⊕ PointBC ⊕ PointCD) :
    Q.gammaArcBoundary c q = c (Q.gammaNext.symm q) - c q :=
  (rfl)

@[simp]
theorem deltaArcBoundary_apply (c : PointAD ⊕ PointBD ⊕ PointCD → ℤ)
    (q : PointAD ⊕ PointBD ⊕ PointCD) :
    Q.deltaArcBoundary c q = c (Q.deltaNext.symm q) - c q :=
  (rfl)

/-- At a point of `α ∩ β`, the boundaries of the `α`- and `β`-parts of the boundary of a domain
cancel. -/
theorem boundary_boundary_alphaBeta_eq_zero (D : Region → ℤ) (p : PointAB) :
    Q.alphaArcBoundary (Q.alphaBoundary D) (.inl p) +
      Q.betaArcBoundary (Q.betaBoundary D) (.inl p) = 0 := by
  simpa using (Q.crossing_alphaBeta p).sum_eq_zero D

/-- At a point of `α ∩ γ`, the boundaries of the `α`- and `γ`-parts of the boundary of a domain
cancel. -/
theorem boundary_boundary_alphaGamma_eq_zero (D : Region → ℤ) (p : PointAC) :
    Q.alphaArcBoundary (Q.alphaBoundary D) (.inr (.inl p)) +
      Q.gammaArcBoundary (Q.gammaBoundary D) (.inl p) = 0 := by
  simpa using (Q.crossing_alphaGamma p).sum_eq_zero D

/-- At a point of `α ∩ δ`, the boundaries of the `α`- and `δ`-parts of the boundary of a domain
cancel. -/
theorem boundary_boundary_alphaDelta_eq_zero (D : Region → ℤ) (p : PointAD) :
    Q.alphaArcBoundary (Q.alphaBoundary D) (.inr (.inr p)) +
      Q.deltaArcBoundary (Q.deltaBoundary D) (.inl p) = 0 := by
  simpa using (Q.crossing_alphaDelta p).sum_eq_zero D

/-- At a point of `β ∩ γ`, the boundaries of the `β`- and `γ`-parts of the boundary of a domain
cancel. -/
theorem boundary_boundary_betaGamma_eq_zero (D : Region → ℤ) (p : PointBC) :
    Q.betaArcBoundary (Q.betaBoundary D) (.inr (.inl p)) +
      Q.gammaArcBoundary (Q.gammaBoundary D) (.inr (.inl p)) = 0 := by
  simpa using (Q.crossing_betaGamma p).sum_eq_zero D

/-- At a point of `β ∩ δ`, the boundaries of the `β`- and `δ`-parts of the boundary of a domain
cancel. -/
theorem boundary_boundary_betaDelta_eq_zero (D : Region → ℤ) (p : PointBD) :
    Q.betaArcBoundary (Q.betaBoundary D) (.inr (.inr p)) +
      Q.deltaArcBoundary (Q.deltaBoundary D) (.inr (.inl p)) = 0 := by
  simpa using (Q.crossing_betaDelta p).sum_eq_zero D

/-- At a point of `γ ∩ δ`, the boundaries of the `γ`- and `δ`-parts of the boundary of a domain
cancel. -/
theorem boundary_boundary_gammaDelta_eq_zero (D : Region → ℤ) (p : PointCD) :
    Q.gammaArcBoundary (Q.gammaBoundary D) (.inr (.inr p)) +
      Q.deltaArcBoundary (Q.deltaBoundary D) (.inr (.inr p)) = 0 := by
  simpa using (Q.crossing_gammaDelta p).sum_eq_zero D

/-- A `1`-chain on the `α`-arcs is a cycle exactly when it is a combination of whole `α`-curves. -/
theorem alphaArcBoundary_eq_zero_iff (c : PointAB ⊕ PointAC ⊕ PointAD → ℤ) :
    Q.alphaArcBoundary c = 0 ↔ ∃ a : Fin n → ℤ, ∀ p,
      c p = a (Sum.elim Q.alphaBeta.alpha (Sum.elim Q.alphaGamma.alpha Q.alphaDelta.alpha) p) := by
  simpa [funext_iff] using Q.alphaNext.forall_comp_symm_sub_eq_zero_iff Q.alphaNext_isCycleOn c

/-- A `1`-chain on the `β`-arcs is a cycle exactly when it is a combination of whole `β`-curves. -/
theorem betaArcBoundary_eq_zero_iff (c : PointAB ⊕ PointBC ⊕ PointBD → ℤ) :
    Q.betaArcBoundary c = 0 ↔ ∃ b : Fin n → ℤ, ∀ p,
      c p = b (Sum.elim Q.alphaBeta.beta (Sum.elim Q.betaGamma.alpha Q.betaDelta.alpha) p) := by
  simpa [funext_iff] using Q.betaNext.forall_comp_symm_sub_eq_zero_iff Q.betaNext_isCycleOn c

/-- A `1`-chain on the `γ`-arcs is a cycle exactly when it is a combination of whole `γ`-curves. -/
theorem gammaArcBoundary_eq_zero_iff (c : PointAC ⊕ PointBC ⊕ PointCD → ℤ) :
    Q.gammaArcBoundary c = 0 ↔ ∃ k : Fin n → ℤ, ∀ p,
      c p = k (Sum.elim Q.alphaGamma.beta (Sum.elim Q.betaGamma.beta Q.gammaDelta.alpha) p) := by
  simpa [funext_iff] using Q.gammaNext.forall_comp_symm_sub_eq_zero_iff Q.gammaNext_isCycleOn c

/-- A `1`-chain on the `δ`-arcs is a cycle exactly when it is a combination of whole `δ`-curves. -/
theorem deltaArcBoundary_eq_zero_iff (c : PointAD ⊕ PointBD ⊕ PointCD → ℤ) :
    Q.deltaArcBoundary c = 0 ↔ ∃ l : Fin n → ℤ, ∀ p,
      c p = l (Sum.elim Q.alphaDelta.beta (Sum.elim Q.betaDelta.beta Q.gammaDelta.beta) p) := by
  simpa [funext_iff] using Q.deltaNext.forall_comp_symm_sub_eq_zero_iff Q.deltaNext_isCycleOn c

end Boundary

section Domain

variable {Q}
variable {x x' : Q.alphaBeta.Generator} {y y' : Q.betaGamma.Generator}
  {v v' : Q.gammaDelta.Generator} {u u' : Q.alphaDelta.Generator} {w : Q.alphaGamma.Generator}
  {t : Q.betaDelta.Generator} {D E : Region → ℤ}

/-- `D` is the domain of a rectangle with corners `x ∈ T_α ∩ T_β`, `y ∈ T_β ∩ T_γ`,
`v ∈ T_γ ∩ T_δ` and `u ∈ T_α ∩ T_δ`: the boundary of its `α`-part is `u - x`, that of its
`β`-part is `x - y`, that of its `γ`-part is `y - v` and that of its `δ`-part is `v - u`. So `∂D`
runs along `α` from `x` to `u`, along `δ` from `u` to `v`, along `γ` from `v` to `y` and along `β`
from `y` to `x`. -/
def IsRectangleDomain (x : Q.alphaBeta.Generator) (y : Q.betaGamma.Generator)
    (v : Q.gammaDelta.Generator) (u : Q.alphaDelta.Generator) (D : Region → ℤ) : Prop :=
  Q.alphaArcBoundary (Q.alphaBoundary D) =
      Sum.elim (-Q.alphaBeta.generatorChain x) (Sum.elim 0 (Q.alphaDelta.generatorChain u)) ∧
    Q.betaArcBoundary (Q.betaBoundary D) =
      Sum.elim (Q.alphaBeta.generatorChain x) (Sum.elim (-Q.betaGamma.generatorChain y) 0) ∧
    Q.gammaArcBoundary (Q.gammaBoundary D) =
      Sum.elim (0 : PointAC → ℤ)
        (Sum.elim (Q.betaGamma.generatorChain y) (-Q.gammaDelta.generatorChain v)) ∧
    Q.deltaArcBoundary (Q.deltaBoundary D) =
      Sum.elim (-Q.alphaDelta.generatorChain u) (Sum.elim 0 (Q.gammaDelta.generatorChain v))

@[simp]
theorem isRectangleDomain_iff :
    Q.IsRectangleDomain x y v u D ↔
      Q.alphaArcBoundary (Q.alphaBoundary D) =
          Sum.elim (-Q.alphaBeta.generatorChain x) (Sum.elim 0 (Q.alphaDelta.generatorChain u)) ∧
        Q.betaArcBoundary (Q.betaBoundary D) =
          Sum.elim (Q.alphaBeta.generatorChain x) (Sum.elim (-Q.betaGamma.generatorChain y) 0) ∧
        Q.gammaArcBoundary (Q.gammaBoundary D) =
          Sum.elim (0 : PointAC → ℤ)
            (Sum.elim (Q.betaGamma.generatorChain y) (-Q.gammaDelta.generatorChain v)) ∧
        Q.deltaArcBoundary (Q.deltaBoundary D) =
          Sum.elim (-Q.alphaDelta.generatorChain u) (Sum.elim 0 (Q.gammaDelta.generatorChain v)) :=
  Iff.rfl

/-- `D` is the domain of a triangle of the triple `(α, β, γ)` with corners `x ∈ T_α ∩ T_β`,
`y ∈ T_β ∩ T_γ` and `w ∈ T_α ∩ T_γ`, read in the regions of the quadruple: it has no
`δ`-boundary, and `∂D` runs along `α` from `x` to `w`, along `γ` from `w` to `y` and along `β`
from `y` to `x`, as in `TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain`. -/
def IsAlphaBetaGammaTriangleDomain (x : Q.alphaBeta.Generator) (y : Q.betaGamma.Generator)
    (w : Q.alphaGamma.Generator) (D : Region → ℤ) : Prop :=
  Q.alphaArcBoundary (Q.alphaBoundary D) =
      Sum.elim (-Q.alphaBeta.generatorChain x) (Sum.elim (Q.alphaGamma.generatorChain w) 0) ∧
    Q.betaArcBoundary (Q.betaBoundary D) =
      Sum.elim (Q.alphaBeta.generatorChain x) (Sum.elim (-Q.betaGamma.generatorChain y) 0) ∧
    Q.gammaArcBoundary (Q.gammaBoundary D) =
      Sum.elim (-Q.alphaGamma.generatorChain w) (Sum.elim (Q.betaGamma.generatorChain y) 0) ∧
    Q.deltaBoundary D = 0

@[simp]
theorem isAlphaBetaGammaTriangleDomain_iff :
    Q.IsAlphaBetaGammaTriangleDomain x y w D ↔
      Q.alphaArcBoundary (Q.alphaBoundary D) =
          Sum.elim (-Q.alphaBeta.generatorChain x) (Sum.elim (Q.alphaGamma.generatorChain w) 0) ∧
        Q.betaArcBoundary (Q.betaBoundary D) =
          Sum.elim (Q.alphaBeta.generatorChain x) (Sum.elim (-Q.betaGamma.generatorChain y) 0) ∧
        Q.gammaArcBoundary (Q.gammaBoundary D) =
          Sum.elim (-Q.alphaGamma.generatorChain w) (Sum.elim (Q.betaGamma.generatorChain y) 0) ∧
        Q.deltaBoundary D = 0 :=
  Iff.rfl

/-- `D` is the domain of a triangle of the triple `(α, γ, δ)` with corners `w ∈ T_α ∩ T_γ`,
`v ∈ T_γ ∩ T_δ` and `u ∈ T_α ∩ T_δ`, read in the regions of the quadruple: it has no
`β`-boundary, and `∂D` runs along `α` from `w` to `u`, along `δ` from `u` to `v` and along `γ`
from `v` to `w`. -/
def IsAlphaGammaDeltaTriangleDomain (w : Q.alphaGamma.Generator) (v : Q.gammaDelta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) : Prop :=
  Q.alphaArcBoundary (Q.alphaBoundary D) =
      Sum.elim (0 : PointAB → ℤ)
        (Sum.elim (-Q.alphaGamma.generatorChain w) (Q.alphaDelta.generatorChain u)) ∧
    Q.betaBoundary D = 0 ∧
    Q.gammaArcBoundary (Q.gammaBoundary D) =
      Sum.elim (Q.alphaGamma.generatorChain w) (Sum.elim 0 (-Q.gammaDelta.generatorChain v)) ∧
    Q.deltaArcBoundary (Q.deltaBoundary D) =
      Sum.elim (-Q.alphaDelta.generatorChain u) (Sum.elim 0 (Q.gammaDelta.generatorChain v))

@[simp]
theorem isAlphaGammaDeltaTriangleDomain_iff :
    Q.IsAlphaGammaDeltaTriangleDomain w v u D ↔
      Q.alphaArcBoundary (Q.alphaBoundary D) =
          Sum.elim (0 : PointAB → ℤ)
            (Sum.elim (-Q.alphaGamma.generatorChain w) (Q.alphaDelta.generatorChain u)) ∧
        Q.betaBoundary D = 0 ∧
        Q.gammaArcBoundary (Q.gammaBoundary D) =
          Sum.elim (Q.alphaGamma.generatorChain w) (Sum.elim 0 (-Q.gammaDelta.generatorChain v)) ∧
        Q.deltaArcBoundary (Q.deltaBoundary D) =
          Sum.elim (-Q.alphaDelta.generatorChain u) (Sum.elim 0 (Q.gammaDelta.generatorChain v)) :=
  Iff.rfl

/-- `D` is the domain of a triangle of the triple `(α, β, δ)` with corners `x ∈ T_α ∩ T_β`,
`t ∈ T_β ∩ T_δ` and `u ∈ T_α ∩ T_δ`, read in the regions of the quadruple: it has no
`γ`-boundary, and `∂D` runs along `α` from `x` to `u`, along `δ` from `u` to `t` and along `β`
from `t` to `x`. -/
def IsAlphaBetaDeltaTriangleDomain (x : Q.alphaBeta.Generator) (t : Q.betaDelta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) : Prop :=
  Q.alphaArcBoundary (Q.alphaBoundary D) =
      Sum.elim (-Q.alphaBeta.generatorChain x) (Sum.elim 0 (Q.alphaDelta.generatorChain u)) ∧
    Q.betaArcBoundary (Q.betaBoundary D) =
      Sum.elim (Q.alphaBeta.generatorChain x) (Sum.elim 0 (-Q.betaDelta.generatorChain t)) ∧
    Q.gammaBoundary D = 0 ∧
    Q.deltaArcBoundary (Q.deltaBoundary D) =
      Sum.elim (-Q.alphaDelta.generatorChain u) (Sum.elim (Q.betaDelta.generatorChain t) 0)

@[simp]
theorem isAlphaBetaDeltaTriangleDomain_iff :
    Q.IsAlphaBetaDeltaTriangleDomain x t u D ↔
      Q.alphaArcBoundary (Q.alphaBoundary D) =
          Sum.elim (-Q.alphaBeta.generatorChain x) (Sum.elim 0 (Q.alphaDelta.generatorChain u)) ∧
        Q.betaArcBoundary (Q.betaBoundary D) =
          Sum.elim (Q.alphaBeta.generatorChain x) (Sum.elim 0 (-Q.betaDelta.generatorChain t)) ∧
        Q.gammaBoundary D = 0 ∧
        Q.deltaArcBoundary (Q.deltaBoundary D) =
          Sum.elim (-Q.alphaDelta.generatorChain u) (Sum.elim (Q.betaDelta.generatorChain t) 0) :=
  Iff.rfl

/-- `D` is the domain of a triangle of the triple `(β, γ, δ)` with corners `y ∈ T_β ∩ T_γ`,
`v ∈ T_γ ∩ T_δ` and `t ∈ T_β ∩ T_δ`, read in the regions of the quadruple: it has no
`α`-boundary, and `∂D` runs along `β` from `y` to `t`, along `δ` from `t` to `v` and along `γ`
from `v` to `y`. -/
def IsBetaGammaDeltaTriangleDomain (y : Q.betaGamma.Generator) (v : Q.gammaDelta.Generator)
    (t : Q.betaDelta.Generator) (D : Region → ℤ) : Prop :=
  Q.alphaBoundary D = 0 ∧
    Q.betaArcBoundary (Q.betaBoundary D) =
      Sum.elim (0 : PointAB → ℤ)
        (Sum.elim (-Q.betaGamma.generatorChain y) (Q.betaDelta.generatorChain t)) ∧
    Q.gammaArcBoundary (Q.gammaBoundary D) =
      Sum.elim (0 : PointAC → ℤ)
        (Sum.elim (Q.betaGamma.generatorChain y) (-Q.gammaDelta.generatorChain v)) ∧
    Q.deltaArcBoundary (Q.deltaBoundary D) =
      Sum.elim (0 : PointAD → ℤ)
        (Sum.elim (-Q.betaDelta.generatorChain t) (Q.gammaDelta.generatorChain v))

@[simp]
theorem isBetaGammaDeltaTriangleDomain_iff :
    Q.IsBetaGammaDeltaTriangleDomain y v t D ↔
      Q.alphaBoundary D = 0 ∧
        Q.betaArcBoundary (Q.betaBoundary D) =
          Sum.elim (0 : PointAB → ℤ)
            (Sum.elim (-Q.betaGamma.generatorChain y) (Q.betaDelta.generatorChain t)) ∧
        Q.gammaArcBoundary (Q.gammaBoundary D) =
          Sum.elim (0 : PointAC → ℤ)
            (Sum.elim (Q.betaGamma.generatorChain y) (-Q.gammaDelta.generatorChain v)) ∧
        Q.deltaArcBoundary (Q.deltaBoundary D) =
          Sum.elim (0 : PointAD → ℤ)
            (Sum.elim (-Q.betaDelta.generatorChain t) (Q.gammaDelta.generatorChain v)) :=
  Iff.rfl

/-- **The first degeneration of a rectangle.** Juxtaposing a triangle domain of `(α, β, γ)` with
corners `x`, `y`, `w` and a triangle domain of `(α, γ, δ)` with corners `w`, `v`, `u` gives a
rectangle domain with corners `x`, `y`, `v`, `u`: the two `w`-corners cancel. These pairs of
triangles are counted by `F_{αγδ} (F_{αβγ} (x ⊗ y) ⊗ v)`. -/
theorem IsAlphaBetaGammaTriangleDomain.add_isAlphaGammaDeltaTriangleDomain
    (hD : Q.IsAlphaBetaGammaTriangleDomain x y w D)
    (hE : Q.IsAlphaGammaDeltaTriangleDomain w v u E) : Q.IsRectangleDomain x y v u (D + E) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, map_add, hDα, hEα]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Pi.zero_apply] <;> ring
  · rw [map_add, hEβ, add_zero, hDβ]
  · rw [map_add, map_add, hDγ, hEγ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Pi.zero_apply] <;> ring
  · rw [map_add, hDδ, zero_add, hEδ]

/-- **The second degeneration of a rectangle.** Juxtaposing a triangle domain of `(α, β, δ)` with
corners `x`, `t`, `u` and a triangle domain of `(β, γ, δ)` with corners `y`, `v`, `t` gives a
rectangle domain with corners `x`, `y`, `v`, `u`: the two `t`-corners cancel. These pairs of
triangles are counted by `F_{αβδ} (x ⊗ F_{βγδ} (y ⊗ v))`. -/
theorem IsBetaGammaDeltaTriangleDomain.add_isAlphaBetaDeltaTriangleDomain
    (hD : Q.IsBetaGammaDeltaTriangleDomain y v t D)
    (hE : Q.IsAlphaBetaDeltaTriangleDomain x t u E) : Q.IsRectangleDomain x y v u (D + E) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, hDα, zero_add, hEα]
  · rw [map_add, map_add, hDβ, hEβ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Pi.zero_apply] <;> ring
  · rw [map_add, hEγ, add_zero, hDγ]
  · rw [map_add, map_add, hDδ, hEδ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Pi.zero_apply] <;> ring

/-- `D` is the domain of a disk from `x` to `x'` in the Heegaard diagram `(Σ, α, β)` of the
quadruple, read in the regions of the quadruple: it has no `γ`- or `δ`-boundary, the boundary of
its `α`-part is `x' - x` and that of its `β`-part is `x - x'`. -/
def IsAlphaBetaDomainBetween (x x' : Q.alphaBeta.Generator) (D : Region → ℤ) : Prop :=
  Q.alphaArcBoundary (Q.alphaBoundary D) =
      Sum.elim (Q.alphaBeta.generatorChain x' - Q.alphaBeta.generatorChain x) 0 ∧
    Q.betaArcBoundary (Q.betaBoundary D) =
      Sum.elim (Q.alphaBeta.generatorChain x - Q.alphaBeta.generatorChain x') 0 ∧
    Q.gammaBoundary D = 0 ∧ Q.deltaBoundary D = 0

@[simp]
theorem isAlphaBetaDomainBetween_iff :
    Q.IsAlphaBetaDomainBetween x x' D ↔
      Q.alphaArcBoundary (Q.alphaBoundary D) =
          Sum.elim (Q.alphaBeta.generatorChain x' - Q.alphaBeta.generatorChain x) 0 ∧
        Q.betaArcBoundary (Q.betaBoundary D) =
          Sum.elim (Q.alphaBeta.generatorChain x - Q.alphaBeta.generatorChain x') 0 ∧
        Q.gammaBoundary D = 0 ∧ Q.deltaBoundary D = 0 :=
  Iff.rfl

/-- `D` is the domain of a disk from `y` to `y'` in the Heegaard diagram `(Σ, β, γ)` of the
quadruple: it has no `α`- or `δ`-boundary, the boundary of its `β`-part is `y' - y` and that of its
`γ`-part is `y - y'`. -/
def IsBetaGammaDomainBetween (y y' : Q.betaGamma.Generator) (D : Region → ℤ) : Prop :=
  Q.alphaBoundary D = 0 ∧
    Q.betaArcBoundary (Q.betaBoundary D) =
      Sum.elim (0 : PointAB → ℤ)
        (Sum.elim (Q.betaGamma.generatorChain y' - Q.betaGamma.generatorChain y) 0) ∧
    Q.gammaArcBoundary (Q.gammaBoundary D) =
      Sum.elim (0 : PointAC → ℤ)
        (Sum.elim (Q.betaGamma.generatorChain y - Q.betaGamma.generatorChain y') 0) ∧
    Q.deltaBoundary D = 0

@[simp]
theorem isBetaGammaDomainBetween_iff :
    Q.IsBetaGammaDomainBetween y y' D ↔
      Q.alphaBoundary D = 0 ∧
        Q.betaArcBoundary (Q.betaBoundary D) =
          Sum.elim (0 : PointAB → ℤ)
            (Sum.elim (Q.betaGamma.generatorChain y' - Q.betaGamma.generatorChain y) 0) ∧
        Q.gammaArcBoundary (Q.gammaBoundary D) =
          Sum.elim (0 : PointAC → ℤ)
            (Sum.elim (Q.betaGamma.generatorChain y - Q.betaGamma.generatorChain y') 0) ∧
        Q.deltaBoundary D = 0 :=
  Iff.rfl

/-- `D` is the domain of a disk from `v` to `v'` in the Heegaard diagram `(Σ, γ, δ)` of the
quadruple: it has no `α`- or `β`-boundary, the boundary of its `γ`-part is `v' - v` and that of its
`δ`-part is `v - v'`. -/
def IsGammaDeltaDomainBetween (v v' : Q.gammaDelta.Generator) (D : Region → ℤ) : Prop :=
  Q.alphaBoundary D = 0 ∧ Q.betaBoundary D = 0 ∧
    Q.gammaArcBoundary (Q.gammaBoundary D) =
      Sum.elim (0 : PointAC → ℤ)
        (Sum.elim 0 (Q.gammaDelta.generatorChain v' - Q.gammaDelta.generatorChain v)) ∧
    Q.deltaArcBoundary (Q.deltaBoundary D) =
      Sum.elim (0 : PointAD → ℤ)
        (Sum.elim 0 (Q.gammaDelta.generatorChain v - Q.gammaDelta.generatorChain v'))

@[simp]
theorem isGammaDeltaDomainBetween_iff :
    Q.IsGammaDeltaDomainBetween v v' D ↔
      Q.alphaBoundary D = 0 ∧ Q.betaBoundary D = 0 ∧
        Q.gammaArcBoundary (Q.gammaBoundary D) =
          Sum.elim (0 : PointAC → ℤ)
            (Sum.elim 0 (Q.gammaDelta.generatorChain v' - Q.gammaDelta.generatorChain v)) ∧
        Q.deltaArcBoundary (Q.deltaBoundary D) =
          Sum.elim (0 : PointAD → ℤ)
            (Sum.elim 0 (Q.gammaDelta.generatorChain v - Q.gammaDelta.generatorChain v')) :=
  Iff.rfl

/-- `D` is the domain of a disk from `u` to `u'` in the Heegaard diagram `(Σ, α, δ)` of the
quadruple: it has no `β`- or `γ`-boundary, the boundary of its `α`-part is `u' - u` and that of its
`δ`-part is `u - u'`. -/
def IsAlphaDeltaDomainBetween (u u' : Q.alphaDelta.Generator) (D : Region → ℤ) : Prop :=
  Q.alphaArcBoundary (Q.alphaBoundary D) =
      Sum.elim (0 : PointAB → ℤ)
        (Sum.elim 0 (Q.alphaDelta.generatorChain u' - Q.alphaDelta.generatorChain u)) ∧
    Q.betaBoundary D = 0 ∧ Q.gammaBoundary D = 0 ∧
    Q.deltaArcBoundary (Q.deltaBoundary D) =
      Sum.elim (Q.alphaDelta.generatorChain u - Q.alphaDelta.generatorChain u') 0

@[simp]
theorem isAlphaDeltaDomainBetween_iff :
    Q.IsAlphaDeltaDomainBetween u u' D ↔
      Q.alphaArcBoundary (Q.alphaBoundary D) =
          Sum.elim (0 : PointAB → ℤ)
            (Sum.elim 0 (Q.alphaDelta.generatorChain u' - Q.alphaDelta.generatorChain u)) ∧
        Q.betaBoundary D = 0 ∧ Q.gammaBoundary D = 0 ∧
        Q.deltaArcBoundary (Q.deltaBoundary D) =
          Sum.elim (Q.alphaDelta.generatorChain u - Q.alphaDelta.generatorChain u') 0 :=
  Iff.rfl

/-- Juxtaposing a disk domain from `x` to `x'` in `(Σ, α, β)` with a rectangle domain at the
corner `x'` gives a rectangle domain at the corner `x`. -/
theorem IsAlphaBetaDomainBetween.add_isRectangleDomain (hD : Q.IsAlphaBetaDomainBetween x x' D)
    (hE : Q.IsRectangleDomain x' y v u E) : Q.IsRectangleDomain x y v u (D + E) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, map_add, hDα, hEα]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] <;> ring
  · rw [map_add, map_add, hDβ, hEβ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] <;> ring
  · rw [map_add, hDγ, zero_add, hEγ]
  · rw [map_add, hDδ, zero_add, hEδ]

/-- Juxtaposing a disk domain from `y` to `y'` in `(Σ, β, γ)` with a rectangle domain at the
corner `y'` gives a rectangle domain at the corner `y`. -/
theorem IsBetaGammaDomainBetween.add_isRectangleDomain (hD : Q.IsBetaGammaDomainBetween y y' D)
    (hE : Q.IsRectangleDomain x y' v u E) : Q.IsRectangleDomain x y v u (D + E) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, hDα, zero_add, hEα]
  · rw [map_add, map_add, hDβ, hEβ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] <;> ring
  · rw [map_add, map_add, hDγ, hEγ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] <;> ring
  · rw [map_add, hDδ, zero_add, hEδ]

/-- Juxtaposing a disk domain from `v` to `v'` in `(Σ, γ, δ)` with a rectangle domain at the
corner `v'` gives a rectangle domain at the corner `v`. -/
theorem IsGammaDeltaDomainBetween.add_isRectangleDomain (hD : Q.IsGammaDeltaDomainBetween v v' D)
    (hE : Q.IsRectangleDomain x y v' u E) : Q.IsRectangleDomain x y v u (D + E) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, hDα, zero_add, hEα]
  · rw [map_add, hDβ, zero_add, hEβ]
  · rw [map_add, map_add, hDγ, hEγ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] <;> ring
  · rw [map_add, map_add, hDδ, hEδ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] <;> ring

/-- Juxtaposing a rectangle domain at the corner `u` with a disk domain from `u` to `u'` in
`(Σ, α, δ)` gives a rectangle domain at the corner `u'`. -/
theorem IsRectangleDomain.add_isAlphaDeltaDomainBetween (hE : Q.IsRectangleDomain x y v u E)
    (hD : Q.IsAlphaDeltaDomainBetween u u' D) : Q.IsRectangleDomain x y v u' (E + D) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, map_add, hDα, hEα]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] <;> ring
  · rw [map_add, hDβ, add_zero, hEβ]
  · rw [map_add, hDγ, add_zero, hEγ]
  · rw [map_add, map_add, hDδ, hEδ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] <;> ring

/-- Adding copies of the whole surface to a rectangle domain gives a rectangle domain with the same
corners. -/
theorem IsRectangleDomain.add_zsmul_one (hD : Q.IsRectangleDomain x y v u D) (k : ℤ) :
    Q.IsRectangleDomain x y v u (D + k • 1) := by
  simpa only [isRectangleDomain_iff, map_add, map_zsmul, alphaBoundary_one, betaBoundary_one,
    gammaBoundary_one, deltaBoundary_one, smul_zero, map_zero, add_zero] using hD

end Domain

section Periodic

variable {Q}
variable {x : Q.alphaBeta.Generator} {y : Q.betaGamma.Generator} {v : Q.gammaDelta.Generator}
  {u : Q.alphaDelta.Generator} {D D' E P : Region → ℤ}

variable (Q) in
/-- The quadruply periodic domains: the domains with multiplicity zero at every basepoint whose
boundary is a sum of whole `α`-, `β`-, `γ`- and `δ`-curves. -/
def quadruplyPeriodicDomains : AddSubgroup (Region → ℤ) where
  carrier := {P | (∀ z, P (Q.basepoint z) = 0) ∧ Q.alphaArcBoundary (Q.alphaBoundary P) = 0 ∧
    Q.betaArcBoundary (Q.betaBoundary P) = 0 ∧ Q.gammaArcBoundary (Q.gammaBoundary P) = 0 ∧
    Q.deltaArcBoundary (Q.deltaBoundary P) = 0}
  add_mem' {P P'} hP hP' := ⟨fun z => by simp [hP.1 z, hP'.1 z], by simp [hP.2.1, hP'.2.1],
    by simp [hP.2.2.1, hP'.2.2.1], by simp [hP.2.2.2.1, hP'.2.2.2.1],
    by simp [hP.2.2.2.2, hP'.2.2.2.2]⟩
  zero_mem' := by simp
  neg_mem' {P} hP := ⟨fun z => by simp [hP.1 z], by simp [hP.2.1], by simp [hP.2.2.1],
    by simp [hP.2.2.2.1], by simp [hP.2.2.2.2]⟩

@[simp]
theorem mem_quadruplyPeriodicDomains_iff :
    P ∈ Q.quadruplyPeriodicDomains ↔ (∀ z, P (Q.basepoint z) = 0) ∧
      Q.alphaArcBoundary (Q.alphaBoundary P) = 0 ∧ Q.betaArcBoundary (Q.betaBoundary P) = 0 ∧
        Q.gammaArcBoundary (Q.gammaBoundary P) = 0 ∧ Q.deltaArcBoundary (Q.deltaBoundary P) = 0 :=
  Iff.rfl

/-- A domain is quadruply periodic exactly when it has multiplicity zero at every basepoint and its
boundary is `∑ aᵢ αᵢ + ∑ bⱼ βⱼ + ∑ cₖ γₖ + ∑ dₗ δₗ` for some integers `aᵢ`, `bⱼ`, `cₖ`, `dₗ`. -/
theorem mem_quadruplyPeriodicDomains_iff_exists_curves :
    P ∈ Q.quadruplyPeriodicDomains ↔ (∀ z, P (Q.basepoint z) = 0) ∧
      (∃ a : Fin n → ℤ, ∀ p, P (Q.alphaLeft p) - P (Q.alphaRight p) =
        a (Sum.elim Q.alphaBeta.alpha (Sum.elim Q.alphaGamma.alpha Q.alphaDelta.alpha) p)) ∧
      (∃ b : Fin n → ℤ, ∀ p, P (Q.betaLeft p) - P (Q.betaRight p) =
        b (Sum.elim Q.alphaBeta.beta (Sum.elim Q.betaGamma.alpha Q.betaDelta.alpha) p)) ∧
      (∃ c : Fin n → ℤ, ∀ p, P (Q.gammaLeft p) - P (Q.gammaRight p) =
        c (Sum.elim Q.alphaGamma.beta (Sum.elim Q.betaGamma.beta Q.gammaDelta.alpha) p)) ∧
      ∃ d : Fin n → ℤ, ∀ p, P (Q.deltaLeft p) - P (Q.deltaRight p) =
        d (Sum.elim Q.alphaDelta.beta (Sum.elim Q.betaDelta.beta Q.gammaDelta.beta) p) := by
  simp [alphaArcBoundary_eq_zero_iff, betaArcBoundary_eq_zero_iff, gammaArcBoundary_eq_zero_iff,
    deltaArcBoundary_eq_zero_iff]

/-- Given a rectangle domain `D` with corners `x`, `y`, `v`, `u`, another domain `D'` is a
rectangle domain with the same corners and basepoint multiplicities exactly when `D' - D` is
quadruply periodic. So these rectangle domains form a coset of the quadruply periodic domains. -/
theorem IsRectangleDomain.sub_mem_quadruplyPeriodicDomains_iff
    (hD : Q.IsRectangleDomain x y v u D) :
    D' - D ∈ Q.quadruplyPeriodicDomains ↔
      Q.IsRectangleDomain x y v u D' ∧ ∀ z, D' (Q.basepoint z) = D (Q.basepoint z) := by
  simp only [mem_quadruplyPeriodicDomains_iff, isRectangleDomain_iff, map_sub, hD.1, hD.2.1,
    hD.2.2.1, hD.2.2.2, Pi.sub_apply, sub_eq_zero]
  tauto

variable (Q) in
/-- The periodic domains of the Heegaard diagram `(Σ, α, β)`, read in the regions of the
quadruple: the domains with multiplicity zero at every basepoint and no `γ`- or `δ`-boundary whose
`α`- and `β`-boundaries are sums of whole curves. -/
def alphaBetaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.gammaBoundary.ker ⊓ Q.deltaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram `(Σ, β, γ)`, read in the regions of the
quadruple: the quadruply periodic domains with no `α`- or `δ`-boundary. -/
def betaGammaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.alphaBoundary.ker ⊓ Q.deltaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram `(Σ, γ, δ)`, read in the regions of the
quadruple: the quadruply periodic domains with no `α`- or `β`-boundary. -/
def gammaDeltaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.alphaBoundary.ker ⊓ Q.betaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram `(Σ, α, δ)`, read in the regions of the
quadruple: the quadruply periodic domains with no `β`- or `γ`-boundary. -/
def alphaDeltaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.betaBoundary.ker ⊓ Q.gammaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram `(Σ, α, γ)`, read in the regions of the
quadruple: the quadruply periodic domains with no `β`- or `δ`-boundary. -/
def alphaGammaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.betaBoundary.ker ⊓ Q.deltaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram `(Σ, β, δ)`, read in the regions of the
quadruple: the quadruply periodic domains with no `α`- or `γ`-boundary. -/
def betaDeltaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.alphaBoundary.ker ⊓ Q.gammaBoundary.ker)

@[simp]
theorem mem_alphaBetaPeriodicDomains_iff :
    P ∈ Q.alphaBetaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.gammaBoundary P = 0 ∧ Q.deltaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_betaGammaPeriodicDomains_iff :
    P ∈ Q.betaGammaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.alphaBoundary P = 0 ∧ Q.deltaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_gammaDeltaPeriodicDomains_iff :
    P ∈ Q.gammaDeltaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.alphaBoundary P = 0 ∧ Q.betaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_alphaDeltaPeriodicDomains_iff :
    P ∈ Q.alphaDeltaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.betaBoundary P = 0 ∧ Q.gammaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_alphaGammaPeriodicDomains_iff :
    P ∈ Q.alphaGammaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.betaBoundary P = 0 ∧ Q.deltaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_betaDeltaPeriodicDomains_iff :
    P ∈ Q.betaDeltaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.alphaBoundary P = 0 ∧ Q.gammaBoundary P = 0 :=
  Iff.rfl

variable (Q) in
/-- The sums of doubly periodic domains: the subgroup generated by the periodic domains of the six
Heegaard diagrams `(Σ, α, β)`, `(Σ, β, γ)`, `(Σ, γ, δ)`, `(Σ, α, δ)`, `(Σ, α, γ)` and
`(Σ, β, δ)` of the quadruple. -/
def doublyPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.alphaBetaPeriodicDomains ⊔ Q.betaGammaPeriodicDomains ⊔ Q.gammaDeltaPeriodicDomains ⊔
    Q.alphaDeltaPeriodicDomains ⊔ Q.alphaGammaPeriodicDomains ⊔ Q.betaDeltaPeriodicDomains

/-- A domain is a sum of doubly periodic domains exactly when it is the sum of a periodic domain
of each of the six Heegaard diagrams of the quadruple. -/
theorem mem_doublyPeriodicDomains_iff :
    P ∈ Q.doublyPeriodicDomains ↔ ∃ P₁ ∈ Q.alphaBetaPeriodicDomains,
      ∃ P₂ ∈ Q.betaGammaPeriodicDomains, ∃ P₃ ∈ Q.gammaDeltaPeriodicDomains,
        ∃ P₄ ∈ Q.alphaDeltaPeriodicDomains, ∃ P₅ ∈ Q.alphaGammaPeriodicDomains,
          ∃ P₆ ∈ Q.betaDeltaPeriodicDomains, P₁ + P₂ + P₃ + P₄ + P₅ + P₆ = P := by
  simp only [doublyPeriodicDomains, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨P₁, hP₁, P₂, hP₂, rfl⟩, P₃, hP₃, rfl⟩, P₄, hP₄, rfl⟩, P₅, hP₅, rfl⟩,
      P₆, hP₆, rfl⟩
    exact ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, P₅, hP₅, P₆, hP₆, rfl⟩
  · rintro ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, P₅, hP₅, P₆, hP₆, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨P₁, hP₁, P₂, hP₂, rfl⟩, P₃, hP₃, rfl⟩, P₄, hP₄, rfl⟩, P₅, hP₅, rfl⟩,
      P₆, hP₆, rfl⟩

/-- Every sum of doubly periodic domains is quadruply periodic. -/
theorem doublyPeriodicDomains_le_quadruplyPeriodicDomains :
    Q.doublyPeriodicDomains ≤ Q.quadruplyPeriodicDomains := by
  simp only [doublyPeriodicDomains, alphaBetaPeriodicDomains, betaGammaPeriodicDomains,
    gammaDeltaPeriodicDomains, alphaDeltaPeriodicDomains, alphaGammaPeriodicDomains,
    betaDeltaPeriodicDomains, sup_le_iff]
  exact ⟨⟨⟨⟨⟨inf_le_left, inf_le_left⟩, inf_le_left⟩, inf_le_left⟩, inf_le_left⟩, inf_le_left⟩

/-- Adding a sum of doubly periodic domains to a rectangle domain gives a rectangle domain with the
same corners and basepoint multiplicities. -/
theorem IsRectangleDomain.of_sub_mem_doublyPeriodicDomains (hD : Q.IsRectangleDomain x y v u D)
    (h : D' - D ∈ Q.doublyPeriodicDomains) :
    Q.IsRectangleDomain x y v u D' ∧ ∀ z, D' (Q.basepoint z) = D (Q.basepoint z) :=
  hD.sub_mem_quadruplyPeriodicDomains_iff.mp (doublyPeriodicDomains_le_quadruplyPeriodicDomains h)

/-- When every quadruply periodic domain is a sum of doubly periodic domains, two rectangle domains
with the same corners and basepoint multiplicities differ by a sum of doubly periodic domains. -/
theorem IsRectangleDomain.sub_mem_doublyPeriodicDomains_of_quadruplyPeriodicDomains_le
    (hle : Q.quadruplyPeriodicDomains ≤ Q.doublyPeriodicDomains)
    (hD : Q.IsRectangleDomain x y v u D) (hE : Q.IsRectangleDomain x y v u E)
    (hz : ∀ z, E (Q.basepoint z) = D (Q.basepoint z)) :
    E - D ∈ Q.doublyPeriodicDomains :=
  hle (hD.sub_mem_quadruplyPeriodicDomains_iff.mpr ⟨hE, hz⟩)

/-- In a singly pointed quadruple, a rectangle domain `E` with the corners of a rectangle domain `D`
differs from it by a sum of doubly periodic domains and copies of the whole surface, when every
quadruply periodic domain is a sum of doubly periodic domains: `E - k Σ` has the basepoint
multiplicity of `D` for `k = n_z(E) - n_z(D)`. -/
theorem IsRectangleDomain.sub_mem_doublyPeriodicDomains_sup_zmultiples_one
    [Subsingleton Basepoint] (hle : Q.quadruplyPeriodicDomains ≤ Q.doublyPeriodicDomains)
    (hD : Q.IsRectangleDomain x y v u D) (hE : Q.IsRectangleDomain x y v u E) :
    E - D ∈ Q.doublyPeriodicDomains ⊔ AddSubgroup.zmultiples 1 := by
  by_cases hB : IsEmpty Basepoint
  · exact AddSubgroup.mem_sup_left
      (hD.sub_mem_doublyPeriodicDomains_of_quadruplyPeriodicDomains_le hle hE hB.elim)
  obtain ⟨z₀⟩ := not_isEmpty_iff.mp hB
  set k := E (Q.basepoint z₀) - D (Q.basepoint z₀)
  -- `D + k Σ` has the corners of `D` and the basepoint multiplicity of `E`.
  have hsub := (hD.add_zsmul_one k).sub_mem_doublyPeriodicDomains_of_quadruplyPeriodicDomains_le
    hle hE fun z => by
      rw [Subsingleton.elim z z₀]
      simp [k]
  have hE' : E - D = (E - (D + k • 1)) + k • 1 := by abel
  rw [hE']
  exact add_mem (AddSubgroup.mem_sup_left hsub)
    (AddSubgroup.mem_sup_right (zsmul_mem (AddSubgroup.mem_zmultiples 1) k))

end Periodic

section Admissible

variable {Q}

variable (Q) in
/-- A Heegaard quadruple region system is weakly admissible when every nonzero sum of doubly
periodic domains has both positive and negative coefficients. -/
def WeaklyAdmissible : Prop :=
  ∀ P ∈ Q.doublyPeriodicDomains, P ≠ 0 → (∃ r, 0 < P r) ∧ ∃ r, P r < 0

/-- A quadruple is weakly admissible exactly when its only nonnegative sum of doubly periodic
domains is zero. -/
theorem weaklyAdmissible_iff :
    Q.WeaklyAdmissible ↔ ∀ P ∈ Q.doublyPeriodicDomains, 0 ≤ P → P = 0 :=
  Q.doublyPeriodicDomains.forall_exists_pos_and_neg_iff_forall_nonneg_eq_zero

variable (Q) in
/-- A quadruple is weakly admissible exactly when its regions carry strictly positive areas `A`
for which every sum of doubly periodic domains has signed area `∑ r, A r * P r` equal to zero. -/
theorem weaklyAdmissible_iff_exists_pos_forall_sum_mul_eq_zero [Fintype Region] :
    Q.WeaklyAdmissible ↔
      ∃ A : Region → ℝ, (∀ r, 0 < A r) ∧
        ∀ P ∈ Q.doublyPeriodicDomains, ∑ r, A r * P r = 0 :=
  weaklyAdmissible_iff.trans
    (Q.doublyPeriodicDomains.exists_pos_sum_mul_intCast_eq_zero_iff (K := ℝ)).symm

/-- If an area form `A` vanishes on the sums of doubly periodic domains, then two domains whose
difference is such a sum, for instance two rectangle domains in the same class, have the same
area. -/
theorem sum_mul_eq_of_sub_mem [Fintype Region] {A : Region → ℝ}
    (hA : ∀ P ∈ Q.doublyPeriodicDomains, ∑ r, A r * P r = 0) {D D' : Region → ℤ}
    (h : D' - D ∈ Q.doublyPeriodicDomains) :
    ∑ r, A r * D' r = ∑ r, A r * D r :=
  sum_mul_intCast_eq_of_sub_mem hA h

/-- In a weakly admissible quadruple with finitely many regions, each class `D₀ + P`, with `P`
ranging over the sums of doubly periodic domains, contains only finitely many nonnegative domains.
When `D₀` is a rectangle domain, these are rectangle domains with the corners and basepoint
multiplicities of `D₀` (`IsRectangleDomain.of_sub_mem_doublyPeriodicDomains`). -/
theorem WeaklyAdmissible.finite_setOf_nonneg_sub_mem [Finite Region] (hQ : Q.WeaklyAdmissible)
    (D₀ : Region → ℤ) :
    {D : Region → ℤ | 0 ≤ D ∧ D - D₀ ∈ Q.doublyPeriodicDomains}.Finite :=
  (AddSubgroup.finite_setOf_nonneg_sub_mem_iff _).mpr (weaklyAdmissible_iff.mp hQ) D₀

variable (Q) in
/-- A quadruple with finitely many regions is weakly admissible exactly when each class `D₀ + P`,
with `P` ranging over the sums of doubly periodic domains, contains only finitely many nonnegative
domains. -/
theorem weaklyAdmissible_iff_forall_finite_setOf_nonneg_sub_mem [Finite Region] :
    Q.WeaklyAdmissible ↔
      ∀ D₀ : Region → ℤ, {D : Region → ℤ | 0 ≤ D ∧ D - D₀ ∈ Q.doublyPeriodicDomains}.Finite := by
  rw [weaklyAdmissible_iff, AddSubgroup.finite_setOf_nonneg_sub_mem_iff]

end Admissible

end HeegaardQuadrupleRegionSystem

end TauCeti
