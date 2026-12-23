/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Domain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Heegaard quadruple diagrams: rectangle domains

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

Two rectangle domains with the same corners and basepoint multiplicities differ by a quadruply
periodic domain; these, the periodic domains of the six Heegaard diagrams of the quadruple and weak
admissibility are in `TauCeti.LowDimTopology.Heegaard.Quadruple.Admissibility`.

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

## Main results

In the namespace `TauCeti.HeegaardQuadrupleRegionSystem`:

* `boundary_boundary_alphaBeta_eq_zero` and its five counterparts: the full boundary of every
  domain is a cycle.
* `IsAlphaBetaGammaTriangleDomain.add_isAlphaGammaDeltaTriangleDomain` and
  `IsBetaGammaDeltaTriangleDomain.add_isAlphaBetaDeltaTriangleDomain`: the two degenerations of a
  rectangle into a pair of triangles.
* `IsAlphaBetaDomainBetween.add_isRectangleDomain` and its three counterparts: juxtaposition of
  disk domains with rectangle domains at the four corners.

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

/-- The successor along an `α`-curve stays on that curve. -/
@[simp]
theorem alpha_alphaNext (p : PointAB ⊕ PointAC ⊕ PointAD) :
    Sum.elim Q.alphaBeta.alpha (Sum.elim Q.alphaGamma.alpha Q.alphaDelta.alpha) (Q.alphaNext p) =
      Sum.elim Q.alphaBeta.alpha (Sum.elim Q.alphaGamma.alpha Q.alphaDelta.alpha) p :=
  (Q.alphaNext_isCycleOn _).1.mapsTo rfl

/-- The predecessor along an `α`-curve stays on that curve. -/
@[simp]
theorem alpha_alphaNext_symm (p : PointAB ⊕ PointAC ⊕ PointAD) :
    Sum.elim Q.alphaBeta.alpha (Sum.elim Q.alphaGamma.alpha Q.alphaDelta.alpha)
        (Q.alphaNext.symm p) =
      Sum.elim Q.alphaBeta.alpha (Sum.elim Q.alphaGamma.alpha Q.alphaDelta.alpha) p := by
  simpa using (Q.alpha_alphaNext (Q.alphaNext.symm p)).symm

/-- The successor along a `β`-curve stays on that curve. -/
@[simp]
theorem beta_betaNext (p : PointAB ⊕ PointBC ⊕ PointBD) :
    Sum.elim Q.alphaBeta.beta (Sum.elim Q.betaGamma.alpha Q.betaDelta.alpha) (Q.betaNext p) =
      Sum.elim Q.alphaBeta.beta (Sum.elim Q.betaGamma.alpha Q.betaDelta.alpha) p :=
  (Q.betaNext_isCycleOn _).1.mapsTo rfl

/-- The predecessor along a `β`-curve stays on that curve. -/
@[simp]
theorem beta_betaNext_symm (p : PointAB ⊕ PointBC ⊕ PointBD) :
    Sum.elim Q.alphaBeta.beta (Sum.elim Q.betaGamma.alpha Q.betaDelta.alpha) (Q.betaNext.symm p) =
      Sum.elim Q.alphaBeta.beta (Sum.elim Q.betaGamma.alpha Q.betaDelta.alpha) p := by
  simpa using (Q.beta_betaNext (Q.betaNext.symm p)).symm

/-- The successor along a `γ`-curve stays on that curve. -/
@[simp]
theorem gamma_gammaNext (p : PointAC ⊕ PointBC ⊕ PointCD) :
    Sum.elim Q.alphaGamma.beta (Sum.elim Q.betaGamma.beta Q.gammaDelta.alpha) (Q.gammaNext p) =
      Sum.elim Q.alphaGamma.beta (Sum.elim Q.betaGamma.beta Q.gammaDelta.alpha) p :=
  (Q.gammaNext_isCycleOn _).1.mapsTo rfl

/-- The predecessor along a `γ`-curve stays on that curve. -/
@[simp]
theorem gamma_gammaNext_symm (p : PointAC ⊕ PointBC ⊕ PointCD) :
    Sum.elim Q.alphaGamma.beta (Sum.elim Q.betaGamma.beta Q.gammaDelta.alpha) (Q.gammaNext.symm p) =
      Sum.elim Q.alphaGamma.beta (Sum.elim Q.betaGamma.beta Q.gammaDelta.alpha) p := by
  simpa using (Q.gamma_gammaNext (Q.gammaNext.symm p)).symm

/-- The successor along a `δ`-curve stays on that curve. -/
@[simp]
theorem delta_deltaNext (p : PointAD ⊕ PointBD ⊕ PointCD) :
    Sum.elim Q.alphaDelta.beta (Sum.elim Q.betaDelta.beta Q.gammaDelta.beta) (Q.deltaNext p) =
      Sum.elim Q.alphaDelta.beta (Sum.elim Q.betaDelta.beta Q.gammaDelta.beta) p :=
  (Q.deltaNext_isCycleOn _).1.mapsTo rfl

/-- The predecessor along a `δ`-curve stays on that curve. -/
@[simp]
theorem delta_deltaNext_symm (p : PointAD ⊕ PointBD ⊕ PointCD) :
    Sum.elim Q.alphaDelta.beta (Sum.elim Q.betaDelta.beta Q.gammaDelta.beta) (Q.deltaNext.symm p) =
      Sum.elim Q.alphaDelta.beta (Sum.elim Q.betaDelta.beta Q.gammaDelta.beta) p := by
  simpa using (Q.delta_deltaNext (Q.deltaNext.symm p)).symm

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

/-- The zero domain connects every generator of `(Σ, α, β)` to itself. -/
theorem isAlphaBetaDomainBetween_zero (x : Q.alphaBeta.Generator) :
    Q.IsAlphaBetaDomainBetween x x 0 := by
  simp

/-- The whole surface connects every generator of `(Σ, α, β)` to itself. -/
theorem isAlphaBetaDomainBetween_one (x : Q.alphaBeta.Generator) :
    Q.IsAlphaBetaDomainBetween x x 1 := by
  simp

/-- The zero domain connects every generator of `(Σ, β, γ)` to itself. -/
theorem isBetaGammaDomainBetween_zero (y : Q.betaGamma.Generator) :
    Q.IsBetaGammaDomainBetween y y 0 := by
  simp

/-- The whole surface connects every generator of `(Σ, β, γ)` to itself. -/
theorem isBetaGammaDomainBetween_one (y : Q.betaGamma.Generator) :
    Q.IsBetaGammaDomainBetween y y 1 := by
  simp

/-- The zero domain connects every generator of `(Σ, γ, δ)` to itself. -/
theorem isGammaDeltaDomainBetween_zero (v : Q.gammaDelta.Generator) :
    Q.IsGammaDeltaDomainBetween v v 0 := by
  simp

/-- The whole surface connects every generator of `(Σ, γ, δ)` to itself. -/
theorem isGammaDeltaDomainBetween_one (v : Q.gammaDelta.Generator) :
    Q.IsGammaDeltaDomainBetween v v 1 := by
  simp

/-- The zero domain connects every generator of `(Σ, α, δ)` to itself. -/
theorem isAlphaDeltaDomainBetween_zero (u : Q.alphaDelta.Generator) :
    Q.IsAlphaDeltaDomainBetween u u 0 := by
  simp

/-- The whole surface connects every generator of `(Σ, α, δ)` to itself. -/
theorem isAlphaDeltaDomainBetween_one (u : Q.alphaDelta.Generator) :
    Q.IsAlphaDeltaDomainBetween u u 1 := by
  simp

/-- Juxtaposing a domain from `x` to `x'` with one from `x'` to `x''` in `(Σ, α, β)` gives a
domain from `x` to `x''`. -/
theorem IsAlphaBetaDomainBetween.add {x'' : Q.alphaBeta.Generator}
    (hD : Q.IsAlphaBetaDomainBetween x x' D) (hE : Q.IsAlphaBetaDomainBetween x' x'' E) :
    Q.IsAlphaBetaDomainBetween x x'' (D + E) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, map_add, hDα, hEα]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.zero_apply] <;> ring
  · rw [map_add, map_add, hDβ, hEβ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.zero_apply] <;> ring
  · rw [map_add, hDγ, hEγ, add_zero]
  · rw [map_add, hDδ, hEδ, add_zero]

/-- Reversing a domain from `x` to `x'` in `(Σ, α, β)` gives a domain from `x'` to `x`. -/
theorem IsAlphaBetaDomainBetween.neg (hD : Q.IsAlphaBetaDomainBetween x x' D) :
    Q.IsAlphaBetaDomainBetween x' x (-D) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_neg, map_neg, hDα]
    ext (p | p | p) <;> simp
  · rw [map_neg, map_neg, hDβ]
    ext (p | p | p) <;> simp
  · rw [map_neg, hDγ, neg_zero]
  · rw [map_neg, hDδ, neg_zero]

/-- Juxtaposing a domain from `y` to `y'` with one from `y'` to `y''` in `(Σ, β, γ)` gives a
domain from `y` to `y''`. -/
theorem IsBetaGammaDomainBetween.add {y'' : Q.betaGamma.Generator}
    (hD : Q.IsBetaGammaDomainBetween y y' D) (hE : Q.IsBetaGammaDomainBetween y' y'' E) :
    Q.IsBetaGammaDomainBetween y y'' (D + E) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, hDα, hEα, add_zero]
  · rw [map_add, map_add, hDβ, hEβ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.zero_apply] <;> ring
  · rw [map_add, map_add, hDγ, hEγ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.zero_apply] <;> ring
  · rw [map_add, hDδ, hEδ, add_zero]

/-- Reversing a domain from `y` to `y'` in `(Σ, β, γ)` gives a domain from `y'` to `y`. -/
theorem IsBetaGammaDomainBetween.neg (hD : Q.IsBetaGammaDomainBetween y y' D) :
    Q.IsBetaGammaDomainBetween y' y (-D) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_neg, hDα, neg_zero]
  · rw [map_neg, map_neg, hDβ]
    ext (p | p | p) <;> simp
  · rw [map_neg, map_neg, hDγ]
    ext (p | p | p) <;> simp
  · rw [map_neg, hDδ, neg_zero]

/-- Juxtaposing a domain from `v` to `v'` with one from `v'` to `v''` in `(Σ, γ, δ)` gives a
domain from `v` to `v''`. -/
theorem IsGammaDeltaDomainBetween.add {v'' : Q.gammaDelta.Generator}
    (hD : Q.IsGammaDeltaDomainBetween v v' D) (hE : Q.IsGammaDeltaDomainBetween v' v'' E) :
    Q.IsGammaDeltaDomainBetween v v'' (D + E) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, hDα, hEα, add_zero]
  · rw [map_add, hDβ, hEβ, add_zero]
  · rw [map_add, map_add, hDγ, hEγ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.zero_apply] <;> ring
  · rw [map_add, map_add, hDδ, hEδ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.zero_apply] <;> ring

/-- Reversing a domain from `v` to `v'` in `(Σ, γ, δ)` gives a domain from `v'` to `v`. -/
theorem IsGammaDeltaDomainBetween.neg (hD : Q.IsGammaDeltaDomainBetween v v' D) :
    Q.IsGammaDeltaDomainBetween v' v (-D) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_neg, hDα, neg_zero]
  · rw [map_neg, hDβ, neg_zero]
  · rw [map_neg, map_neg, hDγ]
    ext (p | p | p) <;> simp
  · rw [map_neg, map_neg, hDδ]
    ext (p | p | p) <;> simp

/-- Juxtaposing a domain from `u` to `u'` with one from `u'` to `u''` in `(Σ, α, δ)` gives a
domain from `u` to `u''`. -/
theorem IsAlphaDeltaDomainBetween.add {u'' : Q.alphaDelta.Generator}
    (hD : Q.IsAlphaDeltaDomainBetween u u' D) (hE : Q.IsAlphaDeltaDomainBetween u' u'' E) :
    Q.IsAlphaDeltaDomainBetween u u'' (D + E) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  obtain ⟨hEα, hEβ, hEγ, hEδ⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_add, map_add, hDα, hEα]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.zero_apply] <;> ring
  · rw [map_add, hDβ, hEβ, add_zero]
  · rw [map_add, hDγ, hEγ, add_zero]
  · rw [map_add, map_add, hDδ, hEδ]
    ext (p | p | p) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Pi.zero_apply] <;> ring

/-- Reversing a domain from `u` to `u'` in `(Σ, α, δ)` gives a domain from `u'` to `u`. -/
theorem IsAlphaDeltaDomainBetween.neg (hD : Q.IsAlphaDeltaDomainBetween u u' D) :
    Q.IsAlphaDeltaDomainBetween u' u (-D) := by
  obtain ⟨hDα, hDβ, hDγ, hDδ⟩ := hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_neg, map_neg, hDα]
    ext (p | p | p) <;> simp
  · rw [map_neg, hDβ, neg_zero]
  · rw [map_neg, hDγ, neg_zero]
  · rw [map_neg, map_neg, hDδ]
    ext (p | p | p) <;> simp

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

end HeegaardQuadrupleRegionSystem

end TauCeti
