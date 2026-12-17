/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Quadruple.Intersection
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Maslov index of a rectangle domain

The associativity of the holomorphic triangle maps of Heegaard Floer homology is proved by
counting Whitney rectangles in a Heegaard quadruple diagram `(Σ, α, β, γ, δ, z)`. The rectangles
of Maslov index `-1` give the homotopy between the two composites of triangle maps, and the ends of
the one-dimensional moduli spaces of rectangles of index `0` are pairs of triangles of index `0` and
juxtapositions of a disk of index `1` with a rectangle of index `-1`. Both rest on the additivity
of the Maslov index under these degenerations. Sarkar computes the Maslov index of a Whitney
polygon from its domain alone. This file defines his expression for rectangle domains and for the
triangle domains of the four triples of the quadruple, for the abstract incidence data
`TauCeti.HeegaardQuadrupleRegionSystem`, and proves its additivity.

For a rectangle domain `D` with corners `x ∈ T_α ∩ T_β`, `y ∈ T_β ∩ T_γ`, `v ∈ T_γ ∩ T_δ` and
`u ∈ T_α ∩ T_δ` (`TauCeti.HeegaardQuadrupleRegionSystem.IsRectangleDomain`), whose boundary runs
along `α` from `x` to `u`, along `δ` from `u` to `v`, along `γ` from `v` to `y` and along `β`
from `y` to `x`, the index is

`μ(D) = e(D) + n_x(D) + n_u(D) + ∂_β D · ∂_γ D + ∂_β D · ∂_δ D + ∂_γ D · ∂_δ D - n`

(`TauCeti.HeegaardQuadrupleRegionSystem.rectangleMaslovIndex`), with the point measures and
intersection numbers of `TauCeti.LowDimTopology.Heegaard.Quadruple.Intersection` and the Euler
measure `e(D)`, in which every corner at each of the six kinds of intersection points contributes a
quarter. The corners `y` and `v` enter only through the corner conditions on `D`. The triangle
indices are the same expression for three-sided domains, with `n / 2` in place of `n`; for the
triple `(α, β, γ)` it is the formula of `TauCeti.HeegaardTripleRegionSystem.maslovIndex`, read in
the regions of the quadruple, which are also cut by the `δ`-curves.

The proofs combine Sarkar's point measure identity (Theorem 3.1) along the edges of the polygons,
proved below for rectangle, triangle and disk domains from
`TauCeti.HeegaardQuadrupleRegionSystem.sum_alphaArcBoundary_mul` and its counterparts, with the
vanishing of the intersection number of the full boundaries of two domains
(`TauCeti.HeegaardQuadrupleRegionSystem.sum_intersection_comm`). The Euler characteristics `χ(R)`
of the regions are not determined by the incidence data, so they are an explicit argument, as for
disks and triangles. The identification of `μ(D)` with the expected dimension of the moduli space
of holomorphic rectangles with fixed conformal structure in the class with domain `D` is Sarkar's
Theorem 4.1, and is not formalized here.

## Main definitions

In the namespace `TauCeti.HeegaardQuadrupleRegionSystem`:

* `eulerMeasure`: the Euler measure `e(D)`.
* `rectangleMaslovIndex`: Sarkar's Maslov index of a rectangle domain.
* `alphaBetaGammaMaslovIndex`, `alphaGammaDeltaMaslovIndex`, `alphaBetaDeltaMaslovIndex` and
  `betaGammaDeltaMaslovIndex`: Sarkar's Maslov index of a triangle domain of each of the four
  triples of the quadruple.

## Main results

In the namespace `TauCeti.HeegaardQuadrupleRegionSystem`:

* `IsRectangleDomain.alphaDeltaGeneratorPointMeasure_sub` and its three counterparts: Sarkar's
  point measure identity along the four edges of a rectangle domain.
* `IsAlphaBetaGammaTriangleDomain.alphaGammaGeneratorPointMeasure_sub` and its eleven
  counterparts: the same identity along the three edges of the triangle domains of the four
  triples.
* `IsAlphaBetaDomainBetween.alphaBetaGeneratorPointMeasure_sub` and its three counterparts: the
  same identity for the disk domains of the four Heegaard diagrams at the corners of a rectangle.
* `IsAlphaBetaGammaTriangleDomain.rectangleMaslovIndex_add` and
  `IsBetaGammaDeltaTriangleDomain.rectangleMaslovIndex_add`: the Maslov index of a rectangle
  domain that degenerates into a pair of triangle domains is the sum of their Maslov indices.
* `IsAlphaBetaDomainBetween.rectangleMaslovIndex_add`,
  `IsBetaGammaDomainBetween.rectangleMaslovIndex_add`,
  `IsGammaDeltaDomainBetween.rectangleMaslovIndex_add` and
  `IsRectangleDomain.rectangleMaslovIndex_add`: additivity under juxtaposition with a disk domain
  at each of the four corners.
* `IsRectangleDomain.rectangleMaslovIndex_add_zsmul_one` and
  `IsRectangleDomain.rectangleMaslovIndex_add_one`: adding `k` copies of the whole surface adds
  `2 k` to the Maslov index of a rectangle domain on a closed surface of genus `n`.

## References

* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673): the formula
  `μ(D) = e(D) + n_{p^{k,1}}(D) + n_{p^{1,2}}(D) + ∑_{k ≥ j > l > 1} ∂_j D · ∂_l D - g(k - 2) / 2`
  for a `k`-gon in a genus-`g` diagram (§2), the point measure identity (Theorem 3.1) and
  additivity (Theorem 3.3). For rectangles, with the tori ordered `T_α, T_δ, T_γ, T_β` so that
  `p^{4,1} = x` and `p^{1,2} = u`, this is the formula above.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8.4, the associativity of the
  triangle maps by counting rectangles.
-/

public section

open Finset

namespace TauCeti

namespace HeegaardQuadrupleRegionSystem

universe u₁ u₂ u₃ u₄ u₅ u₆ v w

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointCD : Type u₃} {PointAD : Type u₄}
  {PointAC : Type u₅} {PointBD : Type u₆} {Region : Type v} {Basepoint : Type w}
  {Q : HeegaardQuadrupleRegionSystem n PointAB PointBC PointCD PointAD PointAC PointBD Region
    Basepoint}
  {x x' : Q.alphaBeta.Generator} {y y' : Q.betaGamma.Generator}
  {v v' : Q.gammaDelta.Generator} {u u' : Q.alphaDelta.Generator} {w : Q.alphaGamma.Generator}
  {t : Q.betaDelta.Generator} {D E : Region → ℤ}

section PointMeasureIdentity

/-- Sarkar's point measure identity along the `α`-edge of a rectangle domain: the boundary of the
`α`-part of `∂D` runs from `x` to `u`, so for every domain `Y`,
`n_u(Y) - n_x(Y) = ∂Y · ∂_α D = -∂_α D · ∂_β Y - ∂_α D · ∂_γ Y - ∂_α D · ∂_δ Y`. -/
theorem IsRectangleDomain.alphaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsRectangleDomain x y v u D) (Y : Region → ℤ) :
    Q.alphaDeltaGeneratorPointMeasure u Y - Q.alphaBetaGeneratorPointMeasure x Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_alphaArcBoundary_mul D Y, (isRectangleDomain_iff.mp hD).1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, alphaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `β`-edge of a rectangle domain: the boundary of the
`β`-part of `∂D` runs from `y` to `x`, so for every domain `Y`,
`n_x(Y) - n_y(Y) = ∂Y · ∂_β D = ∂_α Y · ∂_β D - ∂_β D · ∂_γ Y - ∂_β D · ∂_δ Y`. -/
theorem IsRectangleDomain.alphaBetaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsRectangleDomain x y v u D) (Y : Region → ℤ) :
    Q.alphaBetaGeneratorPointMeasure x Y - Q.betaGammaGeneratorPointMeasure y Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_betaArcBoundary_mul D Y, (isRectangleDomain_iff.mp hD).2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `γ`-edge of a rectangle domain: the boundary of the
`γ`-part of `∂D` runs from `v` to `y`, so for every domain `Y`,
`n_y(Y) - n_v(Y) = ∂Y · ∂_γ D = ∂_α Y · ∂_γ D + ∂_β Y · ∂_γ D - ∂_γ D · ∂_δ Y`. -/
theorem IsRectangleDomain.betaGammaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsRectangleDomain x y v u D) (Y : Region → ℤ) :
    Q.betaGammaGeneratorPointMeasure y Y - Q.gammaDeltaGeneratorPointMeasure v Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_gammaArcBoundary_mul D Y, (isRectangleDomain_iff.mp hD).2.2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaGammaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `δ`-edge of a rectangle domain: the boundary of the
`δ`-part of `∂D` runs from `u` to `v`, so for every domain `Y`,
`n_v(Y) - n_u(Y) = ∂Y · ∂_δ D = ∂_α Y · ∂_δ D + ∂_β Y · ∂_δ D + ∂_γ Y · ∂_δ D`. -/
theorem IsRectangleDomain.gammaDeltaGeneratorPointMeasure_sub
    [Fintype PointAD] [Fintype PointBD] [Fintype PointCD]
    (hD : Q.IsRectangleDomain x y v u D) (Y : Region → ℤ) :
    Q.gammaDeltaGeneratorPointMeasure v Y - Q.alphaDeltaGeneratorPointMeasure u Y =
      Q.alphaDeltaIntersection Y D + Q.betaDeltaIntersection Y D +
        Q.gammaDeltaIntersection Y D := by
  rw [← Q.sum_deltaArcBoundary_mul D Y, (isRectangleDomain_iff.mp hD).2.2.2,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `α`-edge of a triangle domain of `(α, β, γ)`: the
boundary of the `α`-part of `∂D` runs from `x` to `w`, so for every domain `Y`,
`n_w(Y) - n_x(Y) = ∂Y · ∂_α D = -∂_α D · ∂_β Y - ∂_α D · ∂_γ Y - ∂_α D · ∂_δ Y`. -/
theorem IsAlphaBetaGammaTriangleDomain.alphaGammaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsAlphaBetaGammaTriangleDomain x y w D) (Y : Region → ℤ) :
    Q.alphaGammaGeneratorPointMeasure w Y - Q.alphaBetaGeneratorPointMeasure x Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_alphaArcBoundary_mul D Y, (isAlphaBetaGammaTriangleDomain_iff.mp hD).1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, alphaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `β`-edge of a triangle domain of `(α, β, γ)`: the
boundary of the `β`-part of `∂D` runs from `y` to `x`, so for every domain `Y`,
`n_x(Y) - n_y(Y) = ∂Y · ∂_β D = ∂_α Y · ∂_β D - ∂_β D · ∂_γ Y - ∂_β D · ∂_δ Y`. -/
theorem IsAlphaBetaGammaTriangleDomain.alphaBetaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsAlphaBetaGammaTriangleDomain x y w D) (Y : Region → ℤ) :
    Q.alphaBetaGeneratorPointMeasure x Y - Q.betaGammaGeneratorPointMeasure y Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_betaArcBoundary_mul D Y, (isAlphaBetaGammaTriangleDomain_iff.mp hD).2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `γ`-edge of a triangle domain of `(α, β, γ)`: the
boundary of the `γ`-part of `∂D` runs from `w` to `y`, so for every domain `Y`,
`n_y(Y) - n_w(Y) = ∂Y · ∂_γ D = ∂_α Y · ∂_γ D + ∂_β Y · ∂_γ D - ∂_γ D · ∂_δ Y`. -/
theorem IsAlphaBetaGammaTriangleDomain.betaGammaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsAlphaBetaGammaTriangleDomain x y w D) (Y : Region → ℤ) :
    Q.betaGammaGeneratorPointMeasure y Y - Q.alphaGammaGeneratorPointMeasure w Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_gammaArcBoundary_mul D Y, (isAlphaBetaGammaTriangleDomain_iff.mp hD).2.2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaGammaGeneratorPointMeasure_apply, betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `α`-edge of a triangle domain of `(α, γ, δ)`: the
boundary of the `α`-part of `∂D` runs from `w` to `u`, so for every domain `Y`,
`n_u(Y) - n_w(Y) = ∂Y · ∂_α D = -∂_α D · ∂_β Y - ∂_α D · ∂_γ Y - ∂_α D · ∂_δ Y`. -/
theorem IsAlphaGammaDeltaTriangleDomain.alphaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsAlphaGammaDeltaTriangleDomain w v u D) (Y : Region → ℤ) :
    Q.alphaDeltaGeneratorPointMeasure u Y - Q.alphaGammaGeneratorPointMeasure w Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_alphaArcBoundary_mul D Y, (isAlphaGammaDeltaTriangleDomain_iff.mp hD).1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply, alphaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `γ`-edge of a triangle domain of `(α, γ, δ)`: the
boundary of the `γ`-part of `∂D` runs from `v` to `w`, so for every domain `Y`,
`n_w(Y) - n_v(Y) = ∂Y · ∂_γ D = ∂_α Y · ∂_γ D + ∂_β Y · ∂_γ D - ∂_γ D · ∂_δ Y`. -/
theorem IsAlphaGammaDeltaTriangleDomain.alphaGammaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsAlphaGammaDeltaTriangleDomain w v u D) (Y : Region → ℤ) :
    Q.alphaGammaGeneratorPointMeasure w Y - Q.gammaDeltaGeneratorPointMeasure v Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_gammaArcBoundary_mul D Y, (isAlphaGammaDeltaTriangleDomain_iff.mp hD).2.2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaGammaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `δ`-edge of a triangle domain of `(α, γ, δ)`: the
boundary of the `δ`-part of `∂D` runs from `u` to `v`, so for every domain `Y`,
`n_v(Y) - n_u(Y) = ∂Y · ∂_δ D = ∂_α Y · ∂_δ D + ∂_β Y · ∂_δ D + ∂_γ Y · ∂_δ D`. -/
theorem IsAlphaGammaDeltaTriangleDomain.gammaDeltaGeneratorPointMeasure_sub
    [Fintype PointAD] [Fintype PointBD] [Fintype PointCD]
    (hD : Q.IsAlphaGammaDeltaTriangleDomain w v u D) (Y : Region → ℤ) :
    Q.gammaDeltaGeneratorPointMeasure v Y - Q.alphaDeltaGeneratorPointMeasure u Y =
      Q.alphaDeltaIntersection Y D + Q.betaDeltaIntersection Y D +
        Q.gammaDeltaIntersection Y D := by
  rw [← Q.sum_deltaArcBoundary_mul D Y, (isAlphaGammaDeltaTriangleDomain_iff.mp hD).2.2.2,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `α`-edge of a triangle domain of `(α, β, δ)`: the
boundary of the `α`-part of `∂D` runs from `x` to `u`, so for every domain `Y`,
`n_u(Y) - n_x(Y) = ∂Y · ∂_α D = -∂_α D · ∂_β Y - ∂_α D · ∂_γ Y - ∂_α D · ∂_δ Y`. -/
theorem IsAlphaBetaDeltaTriangleDomain.alphaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsAlphaBetaDeltaTriangleDomain x t u D) (Y : Region → ℤ) :
    Q.alphaDeltaGeneratorPointMeasure u Y - Q.alphaBetaGeneratorPointMeasure x Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_alphaArcBoundary_mul D Y, (isAlphaBetaDeltaTriangleDomain_iff.mp hD).1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, alphaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `β`-edge of a triangle domain of `(α, β, δ)`: the
boundary of the `β`-part of `∂D` runs from `t` to `x`, so for every domain `Y`,
`n_x(Y) - n_t(Y) = ∂Y · ∂_β D = ∂_α Y · ∂_β D - ∂_β D · ∂_γ Y - ∂_β D · ∂_δ Y`. -/
theorem IsAlphaBetaDeltaTriangleDomain.alphaBetaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsAlphaBetaDeltaTriangleDomain x t u D) (Y : Region → ℤ) :
    Q.alphaBetaGeneratorPointMeasure x Y - Q.betaDeltaGeneratorPointMeasure t Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_betaArcBoundary_mul D Y, (isAlphaBetaDeltaTriangleDomain_iff.mp hD).2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply, betaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `δ`-edge of a triangle domain of `(α, β, δ)`: the
boundary of the `δ`-part of `∂D` runs from `u` to `t`, so for every domain `Y`,
`n_t(Y) - n_u(Y) = ∂Y · ∂_δ D = ∂_α Y · ∂_δ D + ∂_β Y · ∂_δ D + ∂_γ Y · ∂_δ D`. -/
theorem IsAlphaBetaDeltaTriangleDomain.betaDeltaGeneratorPointMeasure_sub
    [Fintype PointAD] [Fintype PointBD] [Fintype PointCD]
    (hD : Q.IsAlphaBetaDeltaTriangleDomain x t u D) (Y : Region → ℤ) :
    Q.betaDeltaGeneratorPointMeasure t Y - Q.alphaDeltaGeneratorPointMeasure u Y =
      Q.alphaDeltaIntersection Y D + Q.betaDeltaIntersection Y D +
        Q.gammaDeltaIntersection Y D := by
  rw [← Q.sum_deltaArcBoundary_mul D Y, (isAlphaBetaDeltaTriangleDomain_iff.mp hD).2.2.2,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply, betaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `β`-edge of a triangle domain of `(β, γ, δ)`: the
boundary of the `β`-part of `∂D` runs from `y` to `t`, so for every domain `Y`,
`n_t(Y) - n_y(Y) = ∂Y · ∂_β D = ∂_α Y · ∂_β D - ∂_β D · ∂_γ Y - ∂_β D · ∂_δ Y`. -/
theorem IsBetaGammaDeltaTriangleDomain.betaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsBetaGammaDeltaTriangleDomain y v t D) (Y : Region → ℤ) :
    Q.betaDeltaGeneratorPointMeasure t Y - Q.betaGammaGeneratorPointMeasure y Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_betaArcBoundary_mul D Y, (isBetaGammaDeltaTriangleDomain_iff.mp hD).2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaDeltaGeneratorPointMeasure_apply, betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `γ`-edge of a triangle domain of `(β, γ, δ)`: the
boundary of the `γ`-part of `∂D` runs from `v` to `y`, so for every domain `Y`,
`n_y(Y) - n_v(Y) = ∂Y · ∂_γ D = ∂_α Y · ∂_γ D + ∂_β Y · ∂_γ D - ∂_γ D · ∂_δ Y`. -/
theorem IsBetaGammaDeltaTriangleDomain.betaGammaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsBetaGammaDeltaTriangleDomain y v t D) (Y : Region → ℤ) :
    Q.betaGammaGeneratorPointMeasure y Y - Q.gammaDeltaGeneratorPointMeasure v Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_gammaArcBoundary_mul D Y, (isBetaGammaDeltaTriangleDomain_iff.mp hD).2.2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaGammaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity along the `δ`-edge of a triangle domain of `(β, γ, δ)`: the
boundary of the `δ`-part of `∂D` runs from `t` to `v`, so for every domain `Y`,
`n_v(Y) - n_t(Y) = ∂Y · ∂_δ D = ∂_α Y · ∂_δ D + ∂_β Y · ∂_δ D + ∂_γ Y · ∂_δ D`. -/
theorem IsBetaGammaDeltaTriangleDomain.gammaDeltaGeneratorPointMeasure_sub
    [Fintype PointAD] [Fintype PointBD] [Fintype PointCD]
    (hD : Q.IsBetaGammaDeltaTriangleDomain y v t D) (Y : Region → ℤ) :
    Q.gammaDeltaGeneratorPointMeasure v Y - Q.betaDeltaGeneratorPointMeasure t Y =
      Q.alphaDeltaIntersection Y D + Q.betaDeltaIntersection Y D +
        Q.gammaDeltaIntersection Y D := by
  rw [← Q.sum_deltaArcBoundary_mul D Y, (isBetaGammaDeltaTriangleDomain_iff.mp hD).2.2.2,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, Int.cast_zero,
    neg_mul, zero_mul, sum_neg_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaDeltaGeneratorPointMeasure_apply, gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity for a disk domain `D` from `x` to `x'` in `(Σ, α, β)`: the
boundary of the `β`-part of `∂D` runs from `x'` to `x`, so for every domain `Y`,
`n_x(Y) - n_{x'}(Y) = ∂Y · ∂_β D = ∂_α Y · ∂_β D - ∂_β D · ∂_γ Y - ∂_β D · ∂_δ Y`. -/
theorem IsAlphaBetaDomainBetween.alphaBetaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsAlphaBetaDomainBetween x x' D) (Y : Region → ℤ) :
    Q.alphaBetaGeneratorPointMeasure x Y - Q.alphaBetaGeneratorPointMeasure x' Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_betaArcBoundary_mul D Y, (isAlphaBetaDomainBetween_iff.mp hD).2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero,
    sub_mul, zero_mul, sum_sub_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaBetaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity for a disk domain `D` from `y` to `y'` in `(Σ, β, γ)`: the
boundary of the `β`-part of `∂D` runs from `y` to `y'`, so for every domain `Y`,
`n_{y'}(Y) - n_y(Y) = ∂Y · ∂_β D = ∂_α Y · ∂_β D - ∂_β D · ∂_γ Y - ∂_β D · ∂_δ Y`. -/
theorem IsBetaGammaDomainBetween.betaGammaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (hD : Q.IsBetaGammaDomainBetween y y' D) (Y : Region → ℤ) :
    Q.betaGammaGeneratorPointMeasure y' Y - Q.betaGammaGeneratorPointMeasure y Y =
      Q.alphaBetaIntersection Y D - Q.betaGammaIntersection D Y -
        Q.betaDeltaIntersection D Y := by
  rw [← Q.sum_betaArcBoundary_mul D Y, (isBetaGammaDomainBetween_iff.mp hD).2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero,
    sub_mul, zero_mul, sum_sub_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    betaGammaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity for a disk domain `D` from `v` to `v'` in `(Σ, γ, δ)`: the
boundary of the `γ`-part of `∂D` runs from `v` to `v'`, so for every domain `Y`,
`n_{v'}(Y) - n_v(Y) = ∂Y · ∂_γ D = ∂_α Y · ∂_γ D + ∂_β Y · ∂_γ D - ∂_γ D · ∂_δ Y`. -/
theorem IsGammaDeltaDomainBetween.gammaDeltaGeneratorPointMeasure_sub
    [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (hD : Q.IsGammaDeltaDomainBetween v v' D) (Y : Region → ℤ) :
    Q.gammaDeltaGeneratorPointMeasure v' Y - Q.gammaDeltaGeneratorPointMeasure v Y =
      Q.alphaGammaIntersection Y D + Q.betaGammaIntersection Y D -
        Q.gammaDeltaIntersection D Y := by
  rw [← Q.sum_gammaArcBoundary_mul D Y, (isGammaDeltaDomainBetween_iff.mp hD).2.2.1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero,
    sub_mul, zero_mul, sum_sub_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    gammaDeltaGeneratorPointMeasure_apply]
  ring

/-- Sarkar's point measure identity for a disk domain `D` from `u` to `u'` in `(Σ, α, δ)`: the
boundary of the `α`-part of `∂D` runs from `u` to `u'`, so for every domain `Y`,
`n_{u'}(Y) - n_u(Y) = ∂Y · ∂_α D = -∂_α D · ∂_β Y - ∂_α D · ∂_γ Y - ∂_α D · ∂_δ Y`. -/
theorem IsAlphaDeltaDomainBetween.alphaDeltaGeneratorPointMeasure_sub
    [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (hD : Q.IsAlphaDeltaDomainBetween u u' D) (Y : Region → ℤ) :
    Q.alphaDeltaGeneratorPointMeasure u' Y - Q.alphaDeltaGeneratorPointMeasure u Y =
      -Q.alphaBetaIntersection D Y - Q.alphaGammaIntersection D Y -
        Q.alphaDeltaIntersection D Y := by
  rw [← Q.sum_alphaArcBoundary_mul D Y, (isAlphaDeltaDomainBetween_iff.mp hD).1,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.zero_apply, Int.cast_sub, Int.cast_zero,
    sub_mul, zero_mul, sum_sub_distrib, sum_const_zero,
    HeegaardIntersectionSystem.sum_generatorChain_mul,
    alphaDeltaGeneratorPointMeasure_apply]
  ring

end PointMeasureIdentity

section MaslovIndex

variable [Fintype PointAB] [Fintype PointBC] [Fintype PointCD] [Fintype PointAD]
  [Fintype PointAC] [Fintype PointBD] [Fintype Region]

variable (Q) in
/-- The Euler measure `e(D) = ∑ χ(R) D(R) - ∑ₚ n_p(D)` of a domain, the second sum running over the
intersection points of all six kinds, where `χ(R)` is the Euler characteristic of the region `R`,
supplied as `χ`. Each of the four corners at a point contributes a quarter of the multiplicity of
its region to the point measure there, so this is `∑ D(R) (χ(R) - k(R) / 4)`, where `k(R)` is the
number of corners of `R`. -/
def eulerMeasure (χ : Region → ℤ) : (Region → ℤ) →+ ℚ where
  toFun D := ∑ r, (χ r : ℚ) * D r - ∑ p, Q.alphaBetaPointMeasure D p -
    ∑ p, Q.betaGammaPointMeasure D p - ∑ p, Q.gammaDeltaPointMeasure D p -
    ∑ p, Q.alphaDeltaPointMeasure D p - ∑ p, Q.alphaGammaPointMeasure D p -
    ∑ p, Q.betaDeltaPointMeasure D p
  map_zero' := by simp
  map_add' D E := by
    simp only [map_add, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]
    ring

variable (Q) in
@[simp]
theorem eulerMeasure_apply (χ : Region → ℤ) (D : Region → ℤ) :
    Q.eulerMeasure χ D = ∑ r, (χ r : ℚ) * D r - ∑ p, Q.alphaBetaPointMeasure D p -
      ∑ p, Q.betaGammaPointMeasure D p - ∑ p, Q.gammaDeltaPointMeasure D p -
      ∑ p, Q.alphaDeltaPointMeasure D p - ∑ p, Q.alphaGammaPointMeasure D p -
      ∑ p, Q.betaDeltaPointMeasure D p :=
  (rfl)

variable (Q) in
/-- The Euler measure of the whole surface is `∑ χ(R)` minus the number of intersection points of
all six kinds, the Euler characteristic of the surface assembled from the regions, the arcs and the
intersection points. -/
theorem eulerMeasure_one (χ : Region → ℤ) :
    Q.eulerMeasure χ 1 = ∑ r, (χ r : ℚ) - Fintype.card PointAB - Fintype.card PointBC -
      Fintype.card PointCD - Fintype.card PointAD - Fintype.card PointAC -
      Fintype.card PointBD := by
  simp [eulerMeasure_apply]

variable (Q) in
/-- Sarkar's Maslov index
`μ(D) = e(D) + n_x(D) + n_u(D) + ∂_β D · ∂_γ D + ∂_β D · ∂_δ D + ∂_γ D · ∂_δ D - n` of a domain `D`
of a rectangle with corners `x ∈ T_α ∩ T_β`, `y ∈ T_β ∩ T_γ`, `v ∈ T_γ ∩ T_δ` and `u ∈ T_α ∩ T_δ`,
for the Euler characteristics `χ` of the regions. The corners `y` and `v` enter only through the
corner conditions on `D`. -/
def rectangleMaslovIndex (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
    Q.alphaDeltaGeneratorPointMeasure u D + Q.betaGammaIntersection D D +
    Q.betaDeltaIntersection D D + Q.gammaDeltaIntersection D D - n

variable (Q) in
@[simp]
theorem rectangleMaslovIndex_apply (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) :
    Q.rectangleMaslovIndex χ x u D = Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
      Q.alphaDeltaGeneratorPointMeasure u D + Q.betaGammaIntersection D D +
      Q.betaDeltaIntersection D D + Q.gammaDeltaIntersection D D - n :=
  (rfl)

variable (Q) in
/-- Sarkar's Maslov index `μ(D) = e(D) + n_x(D) + n_w(D) + ∂_β D · ∂_γ D - n / 2` of a domain `D` of
a triangle of the triple `(α, β, γ)` with corners `x ∈ T_α ∩ T_β`, `y ∈ T_β ∩ T_γ` and
`w ∈ T_α ∩ T_γ`, read in the regions of the quadruple, as
`TauCeti.HeegaardTripleRegionSystem.maslovIndex` is for a triple. -/
def alphaBetaGammaMaslovIndex (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (w : Q.alphaGamma.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
    Q.alphaGammaGeneratorPointMeasure w D + Q.betaGammaIntersection D D - n / 2

variable (Q) in
/-- Sarkar's Maslov index `μ(D) = e(D) + n_w(D) + n_u(D) + ∂_γ D · ∂_δ D - n / 2` of a domain `D` of
a triangle of the triple `(α, γ, δ)` with corners `w ∈ T_α ∩ T_γ`, `v ∈ T_γ ∩ T_δ` and
`u ∈ T_α ∩ T_δ`, whose boundary runs along `α` from `w` to `u`, along `δ` from `u` to `v` and along
`γ` from `v` to `w`. -/
def alphaGammaDeltaMaslovIndex (χ : Region → ℤ) (w : Q.alphaGamma.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.alphaGammaGeneratorPointMeasure w D +
    Q.alphaDeltaGeneratorPointMeasure u D + Q.gammaDeltaIntersection D D - n / 2

variable (Q) in
/-- Sarkar's Maslov index `μ(D) = e(D) + n_x(D) + n_u(D) + ∂_β D · ∂_δ D - n / 2` of a domain `D` of
a triangle of the triple `(α, β, δ)` with corners `x ∈ T_α ∩ T_β`, `t ∈ T_β ∩ T_δ` and
`u ∈ T_α ∩ T_δ`, whose boundary runs along `α` from `x` to `u`, along `δ` from `u` to `t` and along
`β` from `t` to `x`. -/
def alphaBetaDeltaMaslovIndex (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
    Q.alphaDeltaGeneratorPointMeasure u D + Q.betaDeltaIntersection D D - n / 2

variable (Q) in
/-- Sarkar's Maslov index `μ(D) = e(D) + n_y(D) + n_t(D) + ∂_γ D · ∂_δ D - n / 2` of a domain `D` of
a triangle of the triple `(β, γ, δ)` with corners `y ∈ T_β ∩ T_γ`, `v ∈ T_γ ∩ T_δ` and
`t ∈ T_β ∩ T_δ`, whose boundary runs along `β` from `y` to `t`, along `δ` from `t` to `v` and along
`γ` from `v` to `y`. -/
def betaGammaDeltaMaslovIndex (χ : Region → ℤ) (y : Q.betaGamma.Generator)
    (t : Q.betaDelta.Generator) (D : Region → ℤ) : ℚ :=
  Q.eulerMeasure χ D + Q.betaGammaGeneratorPointMeasure y D +
    Q.betaDeltaGeneratorPointMeasure t D + Q.gammaDeltaIntersection D D - n / 2

variable (Q) in
@[simp]
theorem alphaBetaGammaMaslovIndex_apply (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (w : Q.alphaGamma.Generator) (D : Region → ℤ) :
    Q.alphaBetaGammaMaslovIndex χ x w D = Q.eulerMeasure χ D +
      Q.alphaBetaGeneratorPointMeasure x D + Q.alphaGammaGeneratorPointMeasure w D +
        Q.betaGammaIntersection D D - n / 2 :=
  (rfl)

variable (Q) in
@[simp]
theorem alphaGammaDeltaMaslovIndex_apply (χ : Region → ℤ) (w : Q.alphaGamma.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) :
    Q.alphaGammaDeltaMaslovIndex χ w u D = Q.eulerMeasure χ D +
      Q.alphaGammaGeneratorPointMeasure w D + Q.alphaDeltaGeneratorPointMeasure u D +
        Q.gammaDeltaIntersection D D - n / 2 :=
  (rfl)

variable (Q) in
@[simp]
theorem alphaBetaDeltaMaslovIndex_apply (χ : Region → ℤ) (x : Q.alphaBeta.Generator)
    (u : Q.alphaDelta.Generator) (D : Region → ℤ) :
    Q.alphaBetaDeltaMaslovIndex χ x u D = Q.eulerMeasure χ D +
      Q.alphaBetaGeneratorPointMeasure x D + Q.alphaDeltaGeneratorPointMeasure u D +
        Q.betaDeltaIntersection D D - n / 2 :=
  (rfl)

variable (Q) in
@[simp]
theorem betaGammaDeltaMaslovIndex_apply (χ : Region → ℤ) (y : Q.betaGamma.Generator)
    (t : Q.betaDelta.Generator) (D : Region → ℤ) :
    Q.betaGammaDeltaMaslovIndex χ y t D = Q.eulerMeasure χ D +
      Q.betaGammaGeneratorPointMeasure y D + Q.betaDeltaGeneratorPointMeasure t D +
        Q.gammaDeltaIntersection D D - n / 2 :=
  (rfl)

/-- **Additivity at the first degeneration of a rectangle.** The Maslov index of the rectangle
domain obtained by juxtaposing a triangle domain `D` of `(α, β, γ)` with corners `x`, `y`, `w` and a
triangle domain `E` of `(α, γ, δ)` with corners `w`, `v`, `u` is the sum of their Maslov indices. -/
theorem IsAlphaBetaGammaTriangleDomain.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsAlphaBetaGammaTriangleDomain x y w D)
    (hE : Q.IsAlphaGammaDeltaTriangleDomain w v u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.alphaBetaGammaMaslovIndex χ x w D + Q.alphaGammaDeltaMaslovIndex χ w u E := by
  obtain ⟨-, -, -, hDδ⟩ := isAlphaBetaGammaTriangleDomain_iff.mp hD
  obtain ⟨-, hEβ, -, -⟩ := isAlphaGammaDeltaTriangleDomain_iff.mp hE
  have hα := hD.alphaGammaGeneratorPointMeasure_sub E
  have hα' := hE.alphaDeltaGeneratorPointMeasure_sub D
  have hcomm := Q.sum_intersection_comm D E
  -- `D` has no `δ`-boundary and `E` no `β`-boundary, so these intersection numbers vanish.
  have h₁ : ∀ X, Q.alphaDeltaIntersection X D = 0 := fun X => by
    rw [alphaDeltaIntersection_apply, hDδ]; simp
  have h₂ : ∀ X, Q.betaDeltaIntersection X D = 0 := fun X => by
    rw [betaDeltaIntersection_apply, hDδ]; simp
  have h₃ : ∀ X, Q.gammaDeltaIntersection X D = 0 := fun X => by
    rw [gammaDeltaIntersection_apply, hDδ]; simp
  have h₄ : ∀ X, Q.alphaBetaIntersection X E = 0 := fun X => by
    rw [alphaBetaIntersection_apply, hEβ]; simp
  have h₅ : ∀ X, Q.betaGammaIntersection E X = 0 := fun X => by
    rw [betaGammaIntersection_apply_beta, hEβ]; simp
  have h₆ : ∀ X, Q.betaDeltaIntersection E X = 0 := fun X => by
    rw [betaDeltaIntersection_apply_beta, hEβ]; simp
  simp only [rectangleMaslovIndex_apply, alphaBetaGammaMaslovIndex_apply,
    alphaGammaDeltaMaslovIndex_apply, map_add, AddMonoidHom.add_apply, h₁, h₂, h₃, h₄, h₅,
    h₆] at hα hα' hcomm ⊢
  linarith

/-- **Additivity at the second degeneration of a rectangle.** The Maslov index of the rectangle
domain obtained by juxtaposing a triangle domain `D` of `(β, γ, δ)` with corners `y`, `v`, `t` and a
triangle domain `E` of `(α, β, δ)` with corners `x`, `t`, `u` is the sum of their Maslov indices. -/
theorem IsBetaGammaDeltaTriangleDomain.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsBetaGammaDeltaTriangleDomain y v t D)
    (hE : Q.IsAlphaBetaDeltaTriangleDomain x t u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.betaGammaDeltaMaslovIndex χ y t D + Q.alphaBetaDeltaMaslovIndex χ x u E := by
  obtain ⟨hDα, -, -, -⟩ := isBetaGammaDeltaTriangleDomain_iff.mp hD
  obtain ⟨-, -, hEγ, -⟩ := isAlphaBetaDeltaTriangleDomain_iff.mp hE
  have hβ := hD.betaDeltaGeneratorPointMeasure_sub D
  have hβ' := hE.alphaBetaGeneratorPointMeasure_sub D
  have hδ' := hE.betaDeltaGeneratorPointMeasure_sub D
  -- `D` has no `α`-boundary and `E` no `γ`-boundary, so these intersection numbers vanish.
  have h₁ : ∀ X, Q.alphaBetaIntersection D X = 0 := fun X => by
    rw [alphaBetaIntersection_apply_alpha, hDα]; simp
  have h₂ : ∀ X, Q.alphaDeltaIntersection D X = 0 := fun X => by
    rw [alphaDeltaIntersection_apply_alpha, hDα]; simp
  have h₃ : ∀ X, Q.betaGammaIntersection X E = 0 := fun X => by
    rw [betaGammaIntersection_apply, hEγ]; simp
  have h₄ : ∀ X, Q.gammaDeltaIntersection E X = 0 := fun X => by
    rw [gammaDeltaIntersection_apply_gamma, hEγ]; simp
  simp only [rectangleMaslovIndex_apply, betaGammaDeltaMaslovIndex_apply,
    alphaBetaDeltaMaslovIndex_apply, map_add, AddMonoidHom.add_apply, h₁, h₂, h₃,
    h₄] at hβ hβ' hδ' ⊢
  linarith

/-- Additivity at the corner `x`: juxtaposing a disk domain `D` from `x` to `x'` in `(Σ, α, β)` with
a rectangle domain `E` at the corner `x'` adds the Lipshitz index `e(D) + n_x(D) + n_{x'}(D)` of `D`
to the Maslov index. -/
theorem IsAlphaBetaDomainBetween.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsAlphaBetaDomainBetween x x' D) (hE : Q.IsRectangleDomain x' y v u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.eulerMeasure χ D + Q.alphaBetaGeneratorPointMeasure x D +
        Q.alphaBetaGeneratorPointMeasure x' D + Q.rectangleMaslovIndex χ x' u E := by
  obtain ⟨-, -, hDγ, hDδ⟩ := isAlphaBetaDomainBetween_iff.mp hD
  have hβ := hD.alphaBetaGeneratorPointMeasure_sub E
  have hα := hE.alphaDeltaGeneratorPointMeasure_sub D
  -- `D` has no `γ`- or `δ`-boundary, so these intersection numbers vanish.
  have h₁ : ∀ X, Q.alphaGammaIntersection X D = 0 := fun X => by
    rw [alphaGammaIntersection_apply, hDγ]; simp
  have h₂ : ∀ X, Q.betaGammaIntersection X D = 0 := fun X => by
    rw [betaGammaIntersection_apply, hDγ]; simp
  have h₃ : ∀ X, Q.gammaDeltaIntersection D X = 0 := fun X => by
    rw [gammaDeltaIntersection_apply_gamma, hDγ]; simp
  have h₄ : ∀ X, Q.alphaDeltaIntersection X D = 0 := fun X => by
    rw [alphaDeltaIntersection_apply, hDδ]; simp
  have h₅ : ∀ X, Q.betaDeltaIntersection X D = 0 := fun X => by
    rw [betaDeltaIntersection_apply, hDδ]; simp
  have h₆ : ∀ X, Q.gammaDeltaIntersection X D = 0 := fun X => by
    rw [gammaDeltaIntersection_apply, hDδ]; simp
  simp only [rectangleMaslovIndex_apply, map_add, AddMonoidHom.add_apply, h₁, h₂, h₃, h₄, h₅,
    h₆] at hβ hα ⊢
  linarith

/-- Additivity at the corner `y`: juxtaposing a disk domain `D` from `y` to `y'` in `(Σ, β, γ)` with
a rectangle domain `E` at the corner `y'` adds the Lipshitz index `e(D) + n_y(D) + n_{y'}(D)` of `D`
to the Maslov index. -/
theorem IsBetaGammaDomainBetween.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsBetaGammaDomainBetween y y' D) (hE : Q.IsRectangleDomain x y' v u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.eulerMeasure χ D + Q.betaGammaGeneratorPointMeasure y D +
        Q.betaGammaGeneratorPointMeasure y' D + Q.rectangleMaslovIndex χ x u E := by
  obtain ⟨hDα, -, -, hDδ⟩ := isBetaGammaDomainBetween_iff.mp hD
  have hβ := hD.betaGammaGeneratorPointMeasure_sub D
  have hEβ := hE.alphaBetaGeneratorPointMeasure_sub D
  have hEα := hE.alphaDeltaGeneratorPointMeasure_sub D
  have hcomm := Q.sum_intersection_comm D E
  -- `D` has no `α`- or `δ`-boundary, so these intersection numbers vanish.
  have h₁ : ∀ X, Q.alphaBetaIntersection D X = 0 := fun X => by
    rw [alphaBetaIntersection_apply_alpha, hDα]; simp
  have h₂ : ∀ X, Q.alphaGammaIntersection D X = 0 := fun X => by
    rw [alphaGammaIntersection_apply_alpha, hDα]; simp
  have h₃ : ∀ X, Q.alphaDeltaIntersection D X = 0 := fun X => by
    rw [alphaDeltaIntersection_apply_alpha, hDα]; simp
  have h₄ : ∀ X, Q.alphaDeltaIntersection X D = 0 := fun X => by
    rw [alphaDeltaIntersection_apply, hDδ]; simp
  have h₅ : ∀ X, Q.betaDeltaIntersection X D = 0 := fun X => by
    rw [betaDeltaIntersection_apply, hDδ]; simp
  have h₆ : ∀ X, Q.gammaDeltaIntersection X D = 0 := fun X => by
    rw [gammaDeltaIntersection_apply, hDδ]; simp
  simp only [rectangleMaslovIndex_apply, map_add, AddMonoidHom.add_apply, h₁, h₂, h₃, h₄, h₅,
    h₆] at hβ hEβ hEα hcomm ⊢
  linarith

/-- Additivity at the corner `v`: juxtaposing a disk domain `D` from `v` to `v'` in `(Σ, γ, δ)` with
a rectangle domain `E` at the corner `v'` adds the Lipshitz index `e(D) + n_v(D) + n_{v'}(D)` of `D`
to the Maslov index. -/
theorem IsGammaDeltaDomainBetween.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hD : Q.IsGammaDeltaDomainBetween v v' D) (hE : Q.IsRectangleDomain x y v' u E) :
    Q.rectangleMaslovIndex χ x u (D + E) =
      Q.eulerMeasure χ D + Q.gammaDeltaGeneratorPointMeasure v D +
        Q.gammaDeltaGeneratorPointMeasure v' D + Q.rectangleMaslovIndex χ x u E := by
  obtain ⟨hDα, hDβ, -, -⟩ := isGammaDeltaDomainBetween_iff.mp hD
  have hγ := hD.gammaDeltaGeneratorPointMeasure_sub D
  have hEγ := hE.betaGammaGeneratorPointMeasure_sub D
  have hEβ := hE.alphaBetaGeneratorPointMeasure_sub D
  have hEα := hE.alphaDeltaGeneratorPointMeasure_sub D
  have hcomm := Q.sum_intersection_comm D E
  -- `D` has no `α`- or `β`-boundary, so these intersection numbers vanish.
  have h₁ : ∀ X, Q.alphaBetaIntersection D X = 0 := fun X => by
    rw [alphaBetaIntersection_apply_alpha, hDα]; simp
  have h₂ : ∀ X, Q.alphaGammaIntersection D X = 0 := fun X => by
    rw [alphaGammaIntersection_apply_alpha, hDα]; simp
  have h₃ : ∀ X, Q.alphaDeltaIntersection D X = 0 := fun X => by
    rw [alphaDeltaIntersection_apply_alpha, hDα]; simp
  have h₄ : ∀ X, Q.alphaBetaIntersection X D = 0 := fun X => by
    rw [alphaBetaIntersection_apply, hDβ]; simp
  have h₅ : ∀ X, Q.betaGammaIntersection D X = 0 := fun X => by
    rw [betaGammaIntersection_apply_beta, hDβ]; simp
  have h₆ : ∀ X, Q.betaDeltaIntersection D X = 0 := fun X => by
    rw [betaDeltaIntersection_apply_beta, hDβ]; simp
  simp only [rectangleMaslovIndex_apply, map_add, AddMonoidHom.add_apply, h₁, h₂, h₃, h₄, h₅,
    h₆] at hγ hEγ hEβ hEα hcomm ⊢
  linarith

/-- Additivity at the corner `u`: juxtaposing a rectangle domain `E` at the corner `u` with a disk
domain `D` from `u` to `u'` in `(Σ, α, δ)` adds the Lipshitz index `e(D) + n_u(D) + n_{u'}(D)` of
`D` to the Maslov index. -/
theorem IsRectangleDomain.rectangleMaslovIndex_add (χ : Region → ℤ)
    (hE : Q.IsRectangleDomain x y v u E) (hD : Q.IsAlphaDeltaDomainBetween u u' D) :
    Q.rectangleMaslovIndex χ x u' (E + D) =
      Q.rectangleMaslovIndex χ x u E + (Q.eulerMeasure χ D +
        Q.alphaDeltaGeneratorPointMeasure u D + Q.alphaDeltaGeneratorPointMeasure u' D) := by
  obtain ⟨-, hDβ, hDγ, -⟩ := isAlphaDeltaDomainBetween_iff.mp hD
  have hα := hD.alphaDeltaGeneratorPointMeasure_sub E
  have hEα := hE.alphaDeltaGeneratorPointMeasure_sub D
  have hcomm := Q.sum_intersection_comm D E
  -- `D` has no `β`- or `γ`-boundary, so these intersection numbers vanish.
  have h₁ : ∀ X, Q.alphaBetaIntersection X D = 0 := fun X => by
    rw [alphaBetaIntersection_apply, hDβ]; simp
  have h₂ : ∀ X, Q.betaGammaIntersection D X = 0 := fun X => by
    rw [betaGammaIntersection_apply_beta, hDβ]; simp
  have h₃ : ∀ X, Q.betaDeltaIntersection D X = 0 := fun X => by
    rw [betaDeltaIntersection_apply_beta, hDβ]; simp
  have h₄ : ∀ X, Q.alphaGammaIntersection X D = 0 := fun X => by
    rw [alphaGammaIntersection_apply, hDγ]; simp
  have h₅ : ∀ X, Q.betaGammaIntersection X D = 0 := fun X => by
    rw [betaGammaIntersection_apply, hDγ]; simp
  have h₆ : ∀ X, Q.gammaDeltaIntersection D X = 0 := fun X => by
    rw [gammaDeltaIntersection_apply_gamma, hDγ]; simp
  simp only [rectangleMaslovIndex_apply, map_add, AddMonoidHom.add_apply, h₁, h₂, h₃, h₄, h₅,
    h₆] at hα hEα hcomm ⊢
  linarith

/-- Adding `k` copies of the whole surface to a rectangle domain adds `2 k` to its Maslov index,
when the region Euler characteristics are those of a closed surface of genus `n`. -/
theorem IsRectangleDomain.rectangleMaslovIndex_add_zsmul_one {χ : Region → ℤ}
    (hχ : ∑ r, χ r - Fintype.card PointAB - Fintype.card PointBC - Fintype.card PointCD -
      Fintype.card PointAD - Fintype.card PointAC - Fintype.card PointBD = 2 - 2 * (n : ℤ))
    (hE : Q.IsRectangleDomain x y v u E) (k : ℤ) :
    Q.rectangleMaslovIndex χ x u (E + k • 1) = Q.rectangleMaslovIndex χ x u E + 2 * k := by
  have hD : Q.IsAlphaDeltaDomainBetween u u (k • 1) := by
    simp only [isAlphaDeltaDomainBetween_iff, map_zsmul, alphaBoundary_one, betaBoundary_one,
      gammaBoundary_one, deltaBoundary_one, smul_zero, map_zero, sub_self, Sum.elim_zero_zero,
      and_self]
  have hχ' : ∑ r, (χ r : ℚ) - Fintype.card PointAB - Fintype.card PointBC -
      Fintype.card PointCD - Fintype.card PointAD - Fintype.card PointAC -
      Fintype.card PointBD = 2 - 2 * n := by exact_mod_cast hχ
  rw [hE.rectangleMaslovIndex_add χ hD, map_zsmul, map_zsmul, eulerMeasure_one,
    alphaDeltaGeneratorPointMeasure_one, zsmul_eq_mul, zsmul_eq_mul]
  linear_combination (k : ℚ) * hχ'

/-- Adding the whole surface to a rectangle domain adds two to its Maslov index, when the region
Euler characteristics are those of a closed surface of genus `n`, that is when `∑ χ(R)` minus the
number of intersection points of all six kinds is `2 - 2n`. -/
theorem IsRectangleDomain.rectangleMaslovIndex_add_one {χ : Region → ℤ}
    (hχ : ∑ r, χ r - Fintype.card PointAB - Fintype.card PointBC - Fintype.card PointCD -
      Fintype.card PointAD - Fintype.card PointAC - Fintype.card PointBD = 2 - 2 * (n : ℤ))
    (hE : Q.IsRectangleDomain x y v u E) :
    Q.rectangleMaslovIndex χ x u (E + 1) = Q.rectangleMaslovIndex χ x u E + 2 := by
  simpa using hE.rectangleMaslovIndex_add_zsmul_one hχ 1

end MaslovIndex

end HeegaardQuadrupleRegionSystem

end TauCeti
