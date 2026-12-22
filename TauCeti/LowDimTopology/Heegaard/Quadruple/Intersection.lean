/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CrossingPairing
public import TauCeti.LowDimTopology.Heegaard.Quadruple.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Point measures and intersection numbers of a Heegaard quadruple diagram

Sarkar's formula for the Maslov index of a Whitney rectangle in a Heegaard quadruple diagram
`(Σ, α, β, γ, δ, z)` is built from three kinds of local quantities of its domain `D`: the Euler
measure, the point measures `n_p(D)` at the corners, and the intersection numbers `∂_a D · ∂_b D`
of the parts of the boundary of `D` on two of the four curve families. This file defines the last
two for the abstract incidence data `TauCeti.HeegaardQuadrupleRegionSystem`, as
`TauCeti.LowDimTopology.Heegaard.Triple.MaslovIndex` does for triples, and proves the identities
relating them. The index itself is in `TauCeti.LowDimTopology.Heegaard.Quadruple.MaslovIndex`.

The point measure `n_p(D)` is the average multiplicity of `D` at the four corners at an
intersection point `p`, summed over the points of a generator. The intersection number
`∂_a D · ∂_b E` is Sarkar's average over the four diagonal translates of the first chain,
computed from the region labels along `b` (`TauCeti.HeegaardRegionSystem.crossingPairing`); each
of the six can also be read along `a`. For a pair `a`, `b` of families with `a` before `b` in the
order `α, β, γ, δ`, the intersection numbers `∂_b D · ∂_a E` are `-∂_a E · ∂_b D`, so the six
pairings below determine all of them.

The key identity is Sarkar's Theorem 3.1: if the part of `∂D` on the family `a` runs from a
generator `p` to a generator `q`, then for every domain `Y`, `n_q(Y) - n_p(Y) = ∂Y · ∂_a D`, the
sum over the other three families `b` of `∂_b Y · ∂_a D`. It follows by summation by parts along
the curves of `a`. Summed over all four families, the corner terms cancel at every crossing, so
the full boundaries of any two domains have intersection number zero
(`TauCeti.HeegaardQuadrupleRegionSystem.sum_intersection_comm`).

## Main definitions

In the namespace `TauCeti.HeegaardQuadrupleRegionSystem`:

* `alphaBetaPointMeasure` and its five counterparts: the point measures at the six kinds of
  intersection points.
* `alphaBetaGeneratorPointMeasure` and its five counterparts: the point measures of generators.
* `alphaBetaIntersection`, `alphaGammaIntersection`, `alphaDeltaIntersection`,
  `betaGammaIntersection`, `betaDeltaIntersection` and `gammaDeltaIntersection`: the
  intersection numbers `∂_a D · ∂_b E` for `a` before `b` in the order `α, β, γ, δ`.

## Main results

In the namespace `TauCeti.HeegaardQuadrupleRegionSystem`:

* `alphaBetaIntersection_apply_alpha` and its five counterparts: each intersection number read
  along its first family.
* `alphaBetaIntersection_eq_zero_of_alphaBoundary_eq_zero`,
  `alphaBetaIntersection_eq_zero_of_betaBoundary_eq_zero` and their counterparts: an intersection
  number vanishes when either boundary part is zero.
* `sum_alphaArcBoundary_mul`, `sum_betaArcBoundary_mul`, `sum_gammaArcBoundary_mul` and
  `sum_deltaArcBoundary_mul`: Sarkar's point measure identity along each family, for arbitrary
  domains.
* `sum_mul_pointMeasure_of_alphaArcBoundary_eq` and its three counterparts: the same identity
  split over the three kinds of intersection points on the family. Its instances for the edges of
  rectangle, triangle and disk domains are in
  `TauCeti.LowDimTopology.Heegaard.Quadruple.MaslovIndex`.
* `sum_intersection_comm`: the full boundaries of two domains have intersection number zero.

## References

* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673): point measures and corner-averaged
  intersection numbers (§2) and the point measure identity (Theorem 3.1).
-/

public section

open Finset
open TauCeti.HeegaardRegionSystem (crossingPairing crossingPairing_apply crossingPairing_eq_neg
  crossingPairing_eq_zero_of_left crossingPairing_eq_zero_of_right crossingPointMeasure
  crossingPointMeasure_apply sumPointMeasure sumPointMeasure_apply sumPointMeasure_one
  sum_mul_cornerSum_div_four)

namespace TauCeti

namespace HeegaardQuadrupleRegionSystem

universe u₁ u₂ u₃ u₄ u₅ u₆ v w

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointCD : Type u₃} {PointAD : Type u₄}
  {PointAC : Type u₅} {PointBD : Type u₆} {Region : Type v} {Basepoint : Type w}
  (Q : HeegaardQuadrupleRegionSystem n PointAB PointBC PointCD PointAD PointAC PointBD Region
    Basepoint)

section PointMeasure

/-- The point measure `n_p(D)` at a point `p` of `α ∩ β`: the average multiplicity of `D` at the
four corners at `p`, read along the `α`-arcs ending and starting at `p`
(`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def alphaBetaPointMeasure : (Region → ℤ) →+ PointAB → ℚ :=
  crossingPointMeasure Q.alphaNext Q.alphaLeft Q.alphaRight (Sum.inl)

/-- The point measure `n_p(D)` at a point `p` of `α ∩ γ`: the average multiplicity of `D` at the
four corners at `p`, read along the `α`-arcs ending and starting at `p`
(`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def alphaGammaPointMeasure : (Region → ℤ) →+ PointAC → ℚ :=
  crossingPointMeasure Q.alphaNext Q.alphaLeft Q.alphaRight (fun p => .inr (.inl p))

/-- The point measure `n_p(D)` at a point `p` of `α ∩ δ`: the average multiplicity of `D` at the
four corners at `p`, read along the `α`-arcs ending and starting at `p`
(`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def alphaDeltaPointMeasure : (Region → ℤ) →+ PointAD → ℚ :=
  crossingPointMeasure Q.alphaNext Q.alphaLeft Q.alphaRight (fun p => .inr (.inr p))

/-- The point measure `n_p(D)` at a point `p` of `β ∩ γ`: the average multiplicity of `D` at the
four corners at `p`, read along the `β`-arcs ending and starting at `p`
(`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def betaGammaPointMeasure : (Region → ℤ) →+ PointBC → ℚ :=
  crossingPointMeasure Q.betaNext Q.betaLeft Q.betaRight (fun p => .inr (.inl p))

/-- The point measure `n_p(D)` at a point `p` of `β ∩ δ`: the average multiplicity of `D` at the
four corners at `p`, read along the `β`-arcs ending and starting at `p`
(`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def betaDeltaPointMeasure : (Region → ℤ) →+ PointBD → ℚ :=
  crossingPointMeasure Q.betaNext Q.betaLeft Q.betaRight (fun p => .inr (.inr p))

/-- The point measure `n_p(D)` at a point `p` of `γ ∩ δ`: the average multiplicity of `D` at the
four corners at `p`, read along the `γ`-arcs ending and starting at `p`
(`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def gammaDeltaPointMeasure : (Region → ℤ) →+ PointCD → ℚ :=
  crossingPointMeasure Q.gammaNext Q.gammaLeft Q.gammaRight (fun p => .inr (.inr p))

@[simp]
theorem alphaBetaPointMeasure_apply (D : Region → ℤ) (p : PointAB) :
    Q.alphaBetaPointMeasure D p = ((D (Q.alphaLeft (Q.alphaNext.symm (.inl p))) +
      D (Q.alphaRight (Q.alphaNext.symm (.inl p))) + (D (Q.alphaLeft (.inl p)) +
        D (Q.alphaRight (.inl p))) : ℤ) : ℚ) / 4 := by
  simp only [alphaBetaPointMeasure, crossingPointMeasure_apply]

@[simp]
theorem alphaGammaPointMeasure_apply (D : Region → ℤ) (p : PointAC) :
    Q.alphaGammaPointMeasure D p = ((D (Q.alphaLeft (Q.alphaNext.symm (.inr (.inl p)))) +
      D (Q.alphaRight (Q.alphaNext.symm (.inr (.inl p)))) + (D (Q.alphaLeft (.inr (.inl p))) +
        D (Q.alphaRight (.inr (.inl p)))) : ℤ) : ℚ) / 4 := by
  simp only [alphaGammaPointMeasure, crossingPointMeasure_apply]

@[simp]
theorem alphaDeltaPointMeasure_apply (D : Region → ℤ) (p : PointAD) :
    Q.alphaDeltaPointMeasure D p = ((D (Q.alphaLeft (Q.alphaNext.symm (.inr (.inr p)))) +
      D (Q.alphaRight (Q.alphaNext.symm (.inr (.inr p)))) + (D (Q.alphaLeft (.inr (.inr p))) +
        D (Q.alphaRight (.inr (.inr p)))) : ℤ) : ℚ) / 4 := by
  simp only [alphaDeltaPointMeasure, crossingPointMeasure_apply]

@[simp]
theorem betaGammaPointMeasure_apply (D : Region → ℤ) (p : PointBC) :
    Q.betaGammaPointMeasure D p = ((D (Q.betaLeft (Q.betaNext.symm (.inr (.inl p)))) +
      D (Q.betaRight (Q.betaNext.symm (.inr (.inl p)))) + (D (Q.betaLeft (.inr (.inl p))) +
        D (Q.betaRight (.inr (.inl p)))) : ℤ) : ℚ) / 4 := by
  simp only [betaGammaPointMeasure, crossingPointMeasure_apply]

@[simp]
theorem betaDeltaPointMeasure_apply (D : Region → ℤ) (p : PointBD) :
    Q.betaDeltaPointMeasure D p = ((D (Q.betaLeft (Q.betaNext.symm (.inr (.inr p)))) +
      D (Q.betaRight (Q.betaNext.symm (.inr (.inr p)))) + (D (Q.betaLeft (.inr (.inr p))) +
        D (Q.betaRight (.inr (.inr p)))) : ℤ) : ℚ) / 4 := by
  simp only [betaDeltaPointMeasure, crossingPointMeasure_apply]

@[simp]
theorem gammaDeltaPointMeasure_apply (D : Region → ℤ) (p : PointCD) :
    Q.gammaDeltaPointMeasure D p = ((D (Q.gammaLeft (Q.gammaNext.symm (.inr (.inr p)))) +
      D (Q.gammaRight (Q.gammaNext.symm (.inr (.inr p)))) + (D (Q.gammaLeft (.inr (.inr p))) +
        D (Q.gammaRight (.inr (.inr p)))) : ℤ) : ℚ) / 4 := by
  simp only [gammaDeltaPointMeasure, crossingPointMeasure_apply]

/-- The point measure at a point of `α ∩ β` can also be read along the `β`-arcs. -/
theorem alphaBetaPointMeasure_apply_beta (D : Region → ℤ) (p : PointAB) :
    Q.alphaBetaPointMeasure D p = ((D (Q.betaLeft (Q.betaNext.symm (.inl p))) +
      D (Q.betaRight (Q.betaNext.symm (.inl p))) + (D (Q.betaLeft (.inl p)) +
        D (Q.betaRight (.inl p))) : ℤ) : ℚ) / 4 := by
  rw [alphaBetaPointMeasure_apply, (Q.crossing_alphaBeta p).corner_sum_eq D]

/-- The point measure at a point of `α ∩ γ` can also be read along the `γ`-arcs. -/
theorem alphaGammaPointMeasure_apply_gamma (D : Region → ℤ) (p : PointAC) :
    Q.alphaGammaPointMeasure D p = ((D (Q.gammaLeft (Q.gammaNext.symm (.inl p))) +
      D (Q.gammaRight (Q.gammaNext.symm (.inl p))) + (D (Q.gammaLeft (.inl p)) +
        D (Q.gammaRight (.inl p))) : ℤ) : ℚ) / 4 := by
  rw [alphaGammaPointMeasure_apply, (Q.crossing_alphaGamma p).corner_sum_eq D]

/-- The point measure at a point of `α ∩ δ` can also be read along the `δ`-arcs. -/
theorem alphaDeltaPointMeasure_apply_delta (D : Region → ℤ) (p : PointAD) :
    Q.alphaDeltaPointMeasure D p = ((D (Q.deltaLeft (Q.deltaNext.symm (.inl p))) +
      D (Q.deltaRight (Q.deltaNext.symm (.inl p))) + (D (Q.deltaLeft (.inl p)) +
        D (Q.deltaRight (.inl p))) : ℤ) : ℚ) / 4 := by
  rw [alphaDeltaPointMeasure_apply, (Q.crossing_alphaDelta p).corner_sum_eq D]

/-- The point measure at a point of `β ∩ γ` can also be read along the `γ`-arcs. -/
theorem betaGammaPointMeasure_apply_gamma (D : Region → ℤ) (p : PointBC) :
    Q.betaGammaPointMeasure D p = ((D (Q.gammaLeft (Q.gammaNext.symm (.inr (.inl p)))) +
      D (Q.gammaRight (Q.gammaNext.symm (.inr (.inl p)))) + (D (Q.gammaLeft (.inr (.inl p))) +
        D (Q.gammaRight (.inr (.inl p)))) : ℤ) : ℚ) / 4 := by
  rw [betaGammaPointMeasure_apply, (Q.crossing_betaGamma p).corner_sum_eq D]

/-- The point measure at a point of `β ∩ δ` can also be read along the `δ`-arcs. -/
theorem betaDeltaPointMeasure_apply_delta (D : Region → ℤ) (p : PointBD) :
    Q.betaDeltaPointMeasure D p = ((D (Q.deltaLeft (Q.deltaNext.symm (.inr (.inl p)))) +
      D (Q.deltaRight (Q.deltaNext.symm (.inr (.inl p)))) + (D (Q.deltaLeft (.inr (.inl p))) +
        D (Q.deltaRight (.inr (.inl p)))) : ℤ) : ℚ) / 4 := by
  rw [betaDeltaPointMeasure_apply, (Q.crossing_betaDelta p).corner_sum_eq D]

/-- The point measure at a point of `γ ∩ δ` can also be read along the `δ`-arcs. -/
theorem gammaDeltaPointMeasure_apply_delta (D : Region → ℤ) (p : PointCD) :
    Q.gammaDeltaPointMeasure D p = ((D (Q.deltaLeft (Q.deltaNext.symm (.inr (.inr p)))) +
      D (Q.deltaRight (Q.deltaNext.symm (.inr (.inr p)))) + (D (Q.deltaLeft (.inr (.inr p))) +
        D (Q.deltaRight (.inr (.inr p)))) : ℤ) : ℚ) / 4 := by
  rw [gammaDeltaPointMeasure_apply, (Q.crossing_gammaDelta p).corner_sum_eq D]

/-- The whole surface has point measure one at every point of `α ∩ β`. -/
@[simp]
theorem alphaBetaPointMeasure_one : Q.alphaBetaPointMeasure 1 = 1 := by
  ext p
  simp only [alphaBetaPointMeasure_apply, Pi.one_apply]
  norm_num

/-- The whole surface has point measure one at every point of `α ∩ γ`. -/
@[simp]
theorem alphaGammaPointMeasure_one : Q.alphaGammaPointMeasure 1 = 1 := by
  ext p
  simp only [alphaGammaPointMeasure_apply, Pi.one_apply]
  norm_num

/-- The whole surface has point measure one at every point of `α ∩ δ`. -/
@[simp]
theorem alphaDeltaPointMeasure_one : Q.alphaDeltaPointMeasure 1 = 1 := by
  ext p
  simp only [alphaDeltaPointMeasure_apply, Pi.one_apply]
  norm_num

/-- The whole surface has point measure one at every point of `β ∩ γ`. -/
@[simp]
theorem betaGammaPointMeasure_one : Q.betaGammaPointMeasure 1 = 1 := by
  ext p
  simp only [betaGammaPointMeasure_apply, Pi.one_apply]
  norm_num

/-- The whole surface has point measure one at every point of `β ∩ δ`. -/
@[simp]
theorem betaDeltaPointMeasure_one : Q.betaDeltaPointMeasure 1 = 1 := by
  ext p
  simp only [betaDeltaPointMeasure_apply, Pi.one_apply]
  norm_num

/-- The whole surface has point measure one at every point of `γ ∩ δ`. -/
@[simp]
theorem gammaDeltaPointMeasure_one : Q.gammaDeltaPointMeasure 1 = 1 := by
  ext p
  simp only [gammaDeltaPointMeasure_apply, Pi.one_apply]
  norm_num

/-- The point measure `n_x(D) = ∑ᵢ n_{xᵢ}(D)` of a generator `x` of `(Σ, α, β)`
(`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def alphaBetaGeneratorPointMeasure (x : Q.alphaBeta.Generator) : (Region → ℤ) →+ ℚ :=
  sumPointMeasure Q.alphaBetaPointMeasure (Q.alphaBeta.point x)

/-- The point measure `n_w(D) = ∑ᵢ n_{wᵢ}(D)` of a generator `w` of `(Σ, α, γ)`
(`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def alphaGammaGeneratorPointMeasure (w : Q.alphaGamma.Generator) : (Region → ℤ) →+ ℚ :=
  sumPointMeasure Q.alphaGammaPointMeasure (Q.alphaGamma.point w)

/-- The point measure `n_u(D) = ∑ᵢ n_{uᵢ}(D)` of a generator `u` of `(Σ, α, δ)`
(`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def alphaDeltaGeneratorPointMeasure (u : Q.alphaDelta.Generator) : (Region → ℤ) →+ ℚ :=
  sumPointMeasure Q.alphaDeltaPointMeasure (Q.alphaDelta.point u)

/-- The point measure `n_y(D) = ∑ᵢ n_{yᵢ}(D)` of a generator `y` of `(Σ, β, γ)`
(`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def betaGammaGeneratorPointMeasure (y : Q.betaGamma.Generator) : (Region → ℤ) →+ ℚ :=
  sumPointMeasure Q.betaGammaPointMeasure (Q.betaGamma.point y)

/-- The point measure `n_t(D) = ∑ᵢ n_{tᵢ}(D)` of a generator `t` of `(Σ, β, δ)`
(`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def betaDeltaGeneratorPointMeasure (t : Q.betaDelta.Generator) : (Region → ℤ) →+ ℚ :=
  sumPointMeasure Q.betaDeltaPointMeasure (Q.betaDelta.point t)

/-- The point measure `n_v(D) = ∑ᵢ n_{vᵢ}(D)` of a generator `v` of `(Σ, γ, δ)`
(`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def gammaDeltaGeneratorPointMeasure (v : Q.gammaDelta.Generator) : (Region → ℤ) →+ ℚ :=
  sumPointMeasure Q.gammaDeltaPointMeasure (Q.gammaDelta.point v)

@[simp]
theorem alphaBetaGeneratorPointMeasure_apply (x : Q.alphaBeta.Generator) (D : Region → ℤ) :
    Q.alphaBetaGeneratorPointMeasure x D = ∑ i, Q.alphaBetaPointMeasure D (Q.alphaBeta.point x i) :=
  sumPointMeasure_apply _ _ D

@[simp]
theorem alphaGammaGeneratorPointMeasure_apply (w : Q.alphaGamma.Generator) (D : Region → ℤ) :
    Q.alphaGammaGeneratorPointMeasure w D =
      ∑ i, Q.alphaGammaPointMeasure D (Q.alphaGamma.point w i) :=
  sumPointMeasure_apply _ _ D

@[simp]
theorem alphaDeltaGeneratorPointMeasure_apply (u : Q.alphaDelta.Generator) (D : Region → ℤ) :
    Q.alphaDeltaGeneratorPointMeasure u D =
      ∑ i, Q.alphaDeltaPointMeasure D (Q.alphaDelta.point u i) :=
  sumPointMeasure_apply _ _ D

@[simp]
theorem betaGammaGeneratorPointMeasure_apply (y : Q.betaGamma.Generator) (D : Region → ℤ) :
    Q.betaGammaGeneratorPointMeasure y D = ∑ i, Q.betaGammaPointMeasure D (Q.betaGamma.point y i) :=
  sumPointMeasure_apply _ _ D

@[simp]
theorem betaDeltaGeneratorPointMeasure_apply (t : Q.betaDelta.Generator) (D : Region → ℤ) :
    Q.betaDeltaGeneratorPointMeasure t D = ∑ i, Q.betaDeltaPointMeasure D (Q.betaDelta.point t i) :=
  sumPointMeasure_apply _ _ D

@[simp]
theorem gammaDeltaGeneratorPointMeasure_apply (v : Q.gammaDelta.Generator) (D : Region → ℤ) :
    Q.gammaDeltaGeneratorPointMeasure v D =
      ∑ i, Q.gammaDeltaPointMeasure D (Q.gammaDelta.point v i) :=
  sumPointMeasure_apply _ _ D

/-- The point measure of the whole surface at a generator of `(Σ, α, β)` is `n`. -/
theorem alphaBetaGeneratorPointMeasure_one (x : Q.alphaBeta.Generator) :
    Q.alphaBetaGeneratorPointMeasure x 1 = n :=
  sumPointMeasure_one Q.alphaBetaPointMeasure_one _

/-- The point measure of the whole surface at a generator of `(Σ, α, γ)` is `n`. -/
theorem alphaGammaGeneratorPointMeasure_one (w : Q.alphaGamma.Generator) :
    Q.alphaGammaGeneratorPointMeasure w 1 = n :=
  sumPointMeasure_one Q.alphaGammaPointMeasure_one _

/-- The point measure of the whole surface at a generator of `(Σ, α, δ)` is `n`. -/
theorem alphaDeltaGeneratorPointMeasure_one (u : Q.alphaDelta.Generator) :
    Q.alphaDeltaGeneratorPointMeasure u 1 = n :=
  sumPointMeasure_one Q.alphaDeltaPointMeasure_one _

/-- The point measure of the whole surface at a generator of `(Σ, β, γ)` is `n`. -/
theorem betaGammaGeneratorPointMeasure_one (y : Q.betaGamma.Generator) :
    Q.betaGammaGeneratorPointMeasure y 1 = n :=
  sumPointMeasure_one Q.betaGammaPointMeasure_one _

/-- The point measure of the whole surface at a generator of `(Σ, β, δ)` is `n`. -/
theorem betaDeltaGeneratorPointMeasure_one (t : Q.betaDelta.Generator) :
    Q.betaDeltaGeneratorPointMeasure t 1 = n :=
  sumPointMeasure_one Q.betaDeltaPointMeasure_one _

/-- The point measure of the whole surface at a generator of `(Σ, γ, δ)` is `n`. -/
theorem gammaDeltaGeneratorPointMeasure_one (v : Q.gammaDelta.Generator) :
    Q.gammaDeltaGeneratorPointMeasure v 1 = n :=
  sumPointMeasure_one Q.gammaDeltaPointMeasure_one _

end PointMeasure

section Intersection

/-- The intersection number `∂_α D · ∂_β E` of the `α`-part of the boundary of `D` with the `β`-part
of the boundary of `E`, in Sarkar's convention averaging over the four diagonal translates of the
first chain, computed along the `β`-arcs at the points of `α ∩ β`
(`TauCeti.HeegaardRegionSystem.crossingPairing`).
`TauCeti.HeegaardQuadrupleRegionSystem.alphaBetaIntersection_apply_alpha` computes it along the
`α`-arcs. -/
def alphaBetaIntersection [Fintype PointAB] : (Region → ℤ) →+ (Region → ℤ) →+ ℚ :=
  crossingPairing Q.betaNext Q.betaLeft Q.betaRight (Sum.inl)

/-- The intersection number `∂_α D · ∂_γ E` of the `α`-part of the boundary of `D` with the `γ`-part
of the boundary of `E`, in Sarkar's convention averaging over the four diagonal translates of the
first chain, computed along the `γ`-arcs at the points of `α ∩ γ`
(`TauCeti.HeegaardRegionSystem.crossingPairing`).
`TauCeti.HeegaardQuadrupleRegionSystem.alphaGammaIntersection_apply_alpha` computes it along the
`α`-arcs. -/
def alphaGammaIntersection [Fintype PointAC] : (Region → ℤ) →+ (Region → ℤ) →+ ℚ :=
  crossingPairing Q.gammaNext Q.gammaLeft Q.gammaRight (Sum.inl)

/-- The intersection number `∂_α D · ∂_δ E` of the `α`-part of the boundary of `D` with the `δ`-part
of the boundary of `E`, in Sarkar's convention averaging over the four diagonal translates of the
first chain, computed along the `δ`-arcs at the points of `α ∩ δ`
(`TauCeti.HeegaardRegionSystem.crossingPairing`).
`TauCeti.HeegaardQuadrupleRegionSystem.alphaDeltaIntersection_apply_alpha` computes it along the
`α`-arcs. -/
def alphaDeltaIntersection [Fintype PointAD] : (Region → ℤ) →+ (Region → ℤ) →+ ℚ :=
  crossingPairing Q.deltaNext Q.deltaLeft Q.deltaRight (Sum.inl)

/-- The intersection number `∂_β D · ∂_γ E` of the `β`-part of the boundary of `D` with the `γ`-part
of the boundary of `E`, in Sarkar's convention averaging over the four diagonal translates of the
first chain, computed along the `γ`-arcs at the points of `β ∩ γ`
(`TauCeti.HeegaardRegionSystem.crossingPairing`).
`TauCeti.HeegaardQuadrupleRegionSystem.betaGammaIntersection_apply_beta` computes it along the
`β`-arcs. -/
def betaGammaIntersection [Fintype PointBC] : (Region → ℤ) →+ (Region → ℤ) →+ ℚ :=
  crossingPairing Q.gammaNext Q.gammaLeft Q.gammaRight (fun p => .inr (.inl p))

/-- The intersection number `∂_β D · ∂_δ E` of the `β`-part of the boundary of `D` with the `δ`-part
of the boundary of `E`, in Sarkar's convention averaging over the four diagonal translates of the
first chain, computed along the `δ`-arcs at the points of `β ∩ δ`
(`TauCeti.HeegaardRegionSystem.crossingPairing`).
`TauCeti.HeegaardQuadrupleRegionSystem.betaDeltaIntersection_apply_beta` computes it along the
`β`-arcs. -/
def betaDeltaIntersection [Fintype PointBD] : (Region → ℤ) →+ (Region → ℤ) →+ ℚ :=
  crossingPairing Q.deltaNext Q.deltaLeft Q.deltaRight (fun p => .inr (.inl p))

/-- The intersection number `∂_γ D · ∂_δ E` of the `γ`-part of the boundary of `D` with the `δ`-part
of the boundary of `E`, in Sarkar's convention averaging over the four diagonal translates of the
first chain, computed along the `δ`-arcs at the points of `γ ∩ δ`
(`TauCeti.HeegaardRegionSystem.crossingPairing`).
`TauCeti.HeegaardQuadrupleRegionSystem.gammaDeltaIntersection_apply_gamma` computes it along the
`γ`-arcs. -/
def gammaDeltaIntersection [Fintype PointCD] : (Region → ℤ) →+ (Region → ℤ) →+ ℚ :=
  crossingPairing Q.deltaNext Q.deltaLeft Q.deltaRight (fun p => .inr (.inr p))

theorem alphaBetaIntersection_apply [Fintype PointAB] (D E : Region → ℤ) :
    Q.alphaBetaIntersection D E =
      ((∑ p : PointAB,
        (Q.betaBoundary E (Q.betaNext.symm (.inl p)) + Q.betaBoundary E (.inl p)) *
          (D (Q.betaLeft (.inl p)) + D (Q.betaRight (.inl p)) -
            (D (Q.betaLeft (Q.betaNext.symm (.inl p))) +
              D (Q.betaRight (Q.betaNext.symm (.inl p))))) : ℤ) : ℚ) / 4 := by
  simp only [alphaBetaIntersection, crossingPairing_apply, betaBoundary_apply]

theorem alphaGammaIntersection_apply [Fintype PointAC] (D E : Region → ℤ) :
    Q.alphaGammaIntersection D E =
      ((∑ p : PointAC,
        (Q.gammaBoundary E (Q.gammaNext.symm (.inl p)) + Q.gammaBoundary E (.inl p)) *
          (D (Q.gammaLeft (.inl p)) + D (Q.gammaRight (.inl p)) -
            (D (Q.gammaLeft (Q.gammaNext.symm (.inl p))) +
              D (Q.gammaRight (Q.gammaNext.symm (.inl p))))) : ℤ) : ℚ) / 4 := by
  simp only [alphaGammaIntersection, crossingPairing_apply, gammaBoundary_apply]

theorem alphaDeltaIntersection_apply [Fintype PointAD] (D E : Region → ℤ) :
    Q.alphaDeltaIntersection D E =
      ((∑ p : PointAD,
        (Q.deltaBoundary E (Q.deltaNext.symm (.inl p)) + Q.deltaBoundary E (.inl p)) *
          (D (Q.deltaLeft (.inl p)) + D (Q.deltaRight (.inl p)) -
            (D (Q.deltaLeft (Q.deltaNext.symm (.inl p))) +
              D (Q.deltaRight (Q.deltaNext.symm (.inl p))))) : ℤ) : ℚ) / 4 := by
  simp only [alphaDeltaIntersection, crossingPairing_apply, deltaBoundary_apply]

theorem betaGammaIntersection_apply [Fintype PointBC] (D E : Region → ℤ) :
    Q.betaGammaIntersection D E =
      ((∑ p : PointBC,
        (Q.gammaBoundary E (Q.gammaNext.symm (.inr (.inl p))) + Q.gammaBoundary E (.inr (.inl p))) *
          (D (Q.gammaLeft (.inr (.inl p))) + D (Q.gammaRight (.inr (.inl p))) -
            (D (Q.gammaLeft (Q.gammaNext.symm (.inr (.inl p)))) +
              D (Q.gammaRight (Q.gammaNext.symm (.inr (.inl p)))))) : ℤ) : ℚ) / 4 := by
  simp only [betaGammaIntersection, crossingPairing_apply, gammaBoundary_apply]

theorem betaDeltaIntersection_apply [Fintype PointBD] (D E : Region → ℤ) :
    Q.betaDeltaIntersection D E =
      ((∑ p : PointBD,
        (Q.deltaBoundary E (Q.deltaNext.symm (.inr (.inl p))) + Q.deltaBoundary E (.inr (.inl p))) *
          (D (Q.deltaLeft (.inr (.inl p))) + D (Q.deltaRight (.inr (.inl p))) -
            (D (Q.deltaLeft (Q.deltaNext.symm (.inr (.inl p)))) +
              D (Q.deltaRight (Q.deltaNext.symm (.inr (.inl p)))))) : ℤ) : ℚ) / 4 := by
  simp only [betaDeltaIntersection, crossingPairing_apply, deltaBoundary_apply]

theorem gammaDeltaIntersection_apply [Fintype PointCD] (D E : Region → ℤ) :
    Q.gammaDeltaIntersection D E =
      ((∑ p : PointCD,
        (Q.deltaBoundary E (Q.deltaNext.symm (.inr (.inr p))) + Q.deltaBoundary E (.inr (.inr p))) *
          (D (Q.deltaLeft (.inr (.inr p))) + D (Q.deltaRight (.inr (.inr p))) -
            (D (Q.deltaLeft (Q.deltaNext.symm (.inr (.inr p)))) +
              D (Q.deltaRight (Q.deltaNext.symm (.inr (.inr p)))))) : ℤ) : ℚ) / 4 := by
  simp only [gammaDeltaIntersection, crossingPairing_apply, deltaBoundary_apply]

/-- The intersection number `∂_α D · ∂_β E` computed along the `α`-arcs: it is minus the sum, over
the points of `α ∩ β`, of the coefficients of `∂_α D` on the two `α`-arcs there times the change
across `β` of the sum of the multiplicities of `E` on the two sides of `α`, divided by four. -/
theorem alphaBetaIntersection_apply_alpha [Fintype PointAB] (D E : Region → ℤ) :
    Q.alphaBetaIntersection D E =
      -((∑ p : PointAB,
        (Q.alphaBoundary D (Q.alphaNext.symm (.inl p)) + Q.alphaBoundary D (.inl p)) *
          (E (Q.alphaLeft (.inl p)) + E (Q.alphaRight (.inl p)) -
            (E (Q.alphaLeft (Q.alphaNext.symm (.inl p))) +
              E (Q.alphaRight (Q.alphaNext.symm (.inl p))))) : ℤ) : ℚ) / 4 := by
  rw [alphaBetaIntersection, crossingPairing_eq_neg Q.crossing_alphaBeta,
    crossingPairing_apply]
  simp only [alphaBoundary_apply, neg_div]

/-- The intersection number `∂_α D · ∂_γ E` computed along the `α`-arcs: it is minus the sum, over
the points of `α ∩ γ`, of the coefficients of `∂_α D` on the two `α`-arcs there times the change
across `γ` of the sum of the multiplicities of `E` on the two sides of `α`, divided by four. -/
theorem alphaGammaIntersection_apply_alpha [Fintype PointAC] (D E : Region → ℤ) :
    Q.alphaGammaIntersection D E =
      -((∑ p : PointAC,
        (Q.alphaBoundary D (Q.alphaNext.symm (.inr (.inl p))) + Q.alphaBoundary D (.inr (.inl p))) *
          (E (Q.alphaLeft (.inr (.inl p))) + E (Q.alphaRight (.inr (.inl p))) -
            (E (Q.alphaLeft (Q.alphaNext.symm (.inr (.inl p)))) +
              E (Q.alphaRight (Q.alphaNext.symm (.inr (.inl p)))))) : ℤ) : ℚ) / 4 := by
  rw [alphaGammaIntersection, crossingPairing_eq_neg Q.crossing_alphaGamma,
    crossingPairing_apply]
  simp only [alphaBoundary_apply, neg_div]

/-- The intersection number `∂_α D · ∂_δ E` computed along the `α`-arcs: it is minus the sum, over
the points of `α ∩ δ`, of the coefficients of `∂_α D` on the two `α`-arcs there times the change
across `δ` of the sum of the multiplicities of `E` on the two sides of `α`, divided by four. -/
theorem alphaDeltaIntersection_apply_alpha [Fintype PointAD] (D E : Region → ℤ) :
    Q.alphaDeltaIntersection D E =
      -((∑ p : PointAD,
        (Q.alphaBoundary D (Q.alphaNext.symm (.inr (.inr p))) + Q.alphaBoundary D (.inr (.inr p))) *
          (E (Q.alphaLeft (.inr (.inr p))) + E (Q.alphaRight (.inr (.inr p))) -
            (E (Q.alphaLeft (Q.alphaNext.symm (.inr (.inr p)))) +
              E (Q.alphaRight (Q.alphaNext.symm (.inr (.inr p)))))) : ℤ) : ℚ) / 4 := by
  rw [alphaDeltaIntersection, crossingPairing_eq_neg Q.crossing_alphaDelta,
    crossingPairing_apply]
  simp only [alphaBoundary_apply, neg_div]

/-- The intersection number `∂_β D · ∂_γ E` computed along the `β`-arcs: it is minus the sum, over
the points of `β ∩ γ`, of the coefficients of `∂_β D` on the two `β`-arcs there times the change
across `γ` of the sum of the multiplicities of `E` on the two sides of `β`, divided by four. -/
theorem betaGammaIntersection_apply_beta [Fintype PointBC] (D E : Region → ℤ) :
    Q.betaGammaIntersection D E =
      -((∑ p : PointBC,
        (Q.betaBoundary D (Q.betaNext.symm (.inr (.inl p))) + Q.betaBoundary D (.inr (.inl p))) *
          (E (Q.betaLeft (.inr (.inl p))) + E (Q.betaRight (.inr (.inl p))) -
            (E (Q.betaLeft (Q.betaNext.symm (.inr (.inl p)))) +
              E (Q.betaRight (Q.betaNext.symm (.inr (.inl p)))))) : ℤ) : ℚ) / 4 := by
  rw [betaGammaIntersection, crossingPairing_eq_neg Q.crossing_betaGamma,
    crossingPairing_apply]
  simp only [betaBoundary_apply, neg_div]

/-- The intersection number `∂_β D · ∂_δ E` computed along the `β`-arcs: it is minus the sum, over
the points of `β ∩ δ`, of the coefficients of `∂_β D` on the two `β`-arcs there times the change
across `δ` of the sum of the multiplicities of `E` on the two sides of `β`, divided by four. -/
theorem betaDeltaIntersection_apply_beta [Fintype PointBD] (D E : Region → ℤ) :
    Q.betaDeltaIntersection D E =
      -((∑ p : PointBD,
        (Q.betaBoundary D (Q.betaNext.symm (.inr (.inr p))) + Q.betaBoundary D (.inr (.inr p))) *
          (E (Q.betaLeft (.inr (.inr p))) + E (Q.betaRight (.inr (.inr p))) -
            (E (Q.betaLeft (Q.betaNext.symm (.inr (.inr p)))) +
              E (Q.betaRight (Q.betaNext.symm (.inr (.inr p)))))) : ℤ) : ℚ) / 4 := by
  rw [betaDeltaIntersection, crossingPairing_eq_neg Q.crossing_betaDelta,
    crossingPairing_apply]
  simp only [betaBoundary_apply, neg_div]

/-- The intersection number `∂_γ D · ∂_δ E` computed along the `γ`-arcs: it is minus the sum, over
the points of `γ ∩ δ`, of the coefficients of `∂_γ D` on the two `γ`-arcs there times the change
across `δ` of the sum of the multiplicities of `E` on the two sides of `γ`, divided by four. -/
theorem gammaDeltaIntersection_apply_gamma [Fintype PointCD] (D E : Region → ℤ) :
    Q.gammaDeltaIntersection D E =
      -((∑ p : PointCD,
        (Q.gammaBoundary D (Q.gammaNext.symm (.inr (.inr p))) + Q.gammaBoundary D (.inr (.inr p))) *
          (E (Q.gammaLeft (.inr (.inr p))) + E (Q.gammaRight (.inr (.inr p))) -
            (E (Q.gammaLeft (Q.gammaNext.symm (.inr (.inr p)))) +
              E (Q.gammaRight (Q.gammaNext.symm (.inr (.inr p)))))) : ℤ) : ℚ) / 4 := by
  rw [gammaDeltaIntersection, crossingPairing_eq_neg Q.crossing_gammaDelta,
    crossingPairing_apply]
  simp only [gammaBoundary_apply, neg_div]

/-- The intersection number `∂_α D · ∂_β E` vanishes when `D` has no `α`-boundary. -/
theorem alphaBetaIntersection_eq_zero_of_alphaBoundary_eq_zero [Fintype PointAB] {D : Region → ℤ}
    (h : Q.alphaBoundary D = 0) (E : Region → ℤ) : Q.alphaBetaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_left Q.crossing_alphaBeta
    (fun c => by rw [← sub_eq_zero, ← alphaBoundary_apply, h, Pi.zero_apply]) E

/-- The intersection number `∂_α D · ∂_β E` vanishes when `E` has no `β`-boundary. -/
theorem alphaBetaIntersection_eq_zero_of_betaBoundary_eq_zero [Fintype PointAB] {E : Region → ℤ}
    (h : Q.betaBoundary E = 0) (D : Region → ℤ) : Q.alphaBetaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_right _
    (fun c => by rw [← sub_eq_zero, ← betaBoundary_apply, h, Pi.zero_apply]) D

/-- The intersection number `∂_α D · ∂_γ E` vanishes when `D` has no `α`-boundary. -/
theorem alphaGammaIntersection_eq_zero_of_alphaBoundary_eq_zero [Fintype PointAC] {D : Region → ℤ}
    (h : Q.alphaBoundary D = 0) (E : Region → ℤ) : Q.alphaGammaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_left Q.crossing_alphaGamma
    (fun c => by rw [← sub_eq_zero, ← alphaBoundary_apply, h, Pi.zero_apply]) E

/-- The intersection number `∂_α D · ∂_γ E` vanishes when `E` has no `γ`-boundary. -/
theorem alphaGammaIntersection_eq_zero_of_gammaBoundary_eq_zero [Fintype PointAC] {E : Region → ℤ}
    (h : Q.gammaBoundary E = 0) (D : Region → ℤ) : Q.alphaGammaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_right _
    (fun c => by rw [← sub_eq_zero, ← gammaBoundary_apply, h, Pi.zero_apply]) D

/-- The intersection number `∂_α D · ∂_δ E` vanishes when `D` has no `α`-boundary. -/
theorem alphaDeltaIntersection_eq_zero_of_alphaBoundary_eq_zero [Fintype PointAD] {D : Region → ℤ}
    (h : Q.alphaBoundary D = 0) (E : Region → ℤ) : Q.alphaDeltaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_left Q.crossing_alphaDelta
    (fun c => by rw [← sub_eq_zero, ← alphaBoundary_apply, h, Pi.zero_apply]) E

/-- The intersection number `∂_α D · ∂_δ E` vanishes when `E` has no `δ`-boundary. -/
theorem alphaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero [Fintype PointAD] {E : Region → ℤ}
    (h : Q.deltaBoundary E = 0) (D : Region → ℤ) : Q.alphaDeltaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_right _
    (fun c => by rw [← sub_eq_zero, ← deltaBoundary_apply, h, Pi.zero_apply]) D

/-- The intersection number `∂_β D · ∂_γ E` vanishes when `D` has no `β`-boundary. -/
theorem betaGammaIntersection_eq_zero_of_betaBoundary_eq_zero [Fintype PointBC] {D : Region → ℤ}
    (h : Q.betaBoundary D = 0) (E : Region → ℤ) : Q.betaGammaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_left Q.crossing_betaGamma
    (fun c => by rw [← sub_eq_zero, ← betaBoundary_apply, h, Pi.zero_apply]) E

/-- The intersection number `∂_β D · ∂_γ E` vanishes when `E` has no `γ`-boundary. -/
theorem betaGammaIntersection_eq_zero_of_gammaBoundary_eq_zero [Fintype PointBC] {E : Region → ℤ}
    (h : Q.gammaBoundary E = 0) (D : Region → ℤ) : Q.betaGammaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_right _
    (fun c => by rw [← sub_eq_zero, ← gammaBoundary_apply, h, Pi.zero_apply]) D

/-- The intersection number `∂_β D · ∂_δ E` vanishes when `D` has no `β`-boundary. -/
theorem betaDeltaIntersection_eq_zero_of_betaBoundary_eq_zero [Fintype PointBD] {D : Region → ℤ}
    (h : Q.betaBoundary D = 0) (E : Region → ℤ) : Q.betaDeltaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_left Q.crossing_betaDelta
    (fun c => by rw [← sub_eq_zero, ← betaBoundary_apply, h, Pi.zero_apply]) E

/-- The intersection number `∂_β D · ∂_δ E` vanishes when `E` has no `δ`-boundary. -/
theorem betaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero [Fintype PointBD] {E : Region → ℤ}
    (h : Q.deltaBoundary E = 0) (D : Region → ℤ) : Q.betaDeltaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_right _
    (fun c => by rw [← sub_eq_zero, ← deltaBoundary_apply, h, Pi.zero_apply]) D

/-- The intersection number `∂_γ D · ∂_δ E` vanishes when `D` has no `γ`-boundary. -/
theorem gammaDeltaIntersection_eq_zero_of_gammaBoundary_eq_zero [Fintype PointCD] {D : Region → ℤ}
    (h : Q.gammaBoundary D = 0) (E : Region → ℤ) : Q.gammaDeltaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_left Q.crossing_gammaDelta
    (fun c => by rw [← sub_eq_zero, ← gammaBoundary_apply, h, Pi.zero_apply]) E

/-- The intersection number `∂_γ D · ∂_δ E` vanishes when `E` has no `δ`-boundary. -/
theorem gammaDeltaIntersection_eq_zero_of_deltaBoundary_eq_zero [Fintype PointCD] {E : Region → ℤ}
    (h : Q.deltaBoundary E = 0) (D : Region → ℤ) : Q.gammaDeltaIntersection D E = 0 :=
  crossingPairing_eq_zero_of_right _
    (fun c => by rw [← sub_eq_zero, ← deltaBoundary_apply, h, Pi.zero_apply]) D

end Intersection

section Sarkar

/-- Sarkar's point measure identity along `α` for arbitrary domains, by summation by parts along the
`α`-curves: pairing the boundary of `∂_α X` with the point measures of `Y` gives
`∂Y · ∂_α X = -∂_α X · ∂_β Y - ∂_α X · ∂_γ Y - ∂_α X · ∂_δ Y`. -/
theorem sum_alphaArcBoundary_mul [Fintype PointAB] [Fintype PointAC] [Fintype PointAD]
    (X Y : Region → ℤ) :
    ∑ q, (Q.alphaArcBoundary (Q.alphaBoundary X) q : ℚ) *
        Sum.elim (Q.alphaBetaPointMeasure Y)
          (Sum.elim (Q.alphaGammaPointMeasure Y) (Q.alphaDeltaPointMeasure Y)) q =
      -Q.alphaBetaIntersection X Y - Q.alphaGammaIntersection X Y -
        Q.alphaDeltaIntersection X Y := by
  rw [sum_mul_cornerSum_div_four Q.alphaNext Q.alphaLeft Q.alphaRight X Y _ _
      (fun q => by simp only [alphaArcBoundary_apply, alphaBoundary_apply])
      (by rintro (p | p | p) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, alphaBetaPointMeasure_apply,
          alphaGammaPointMeasure_apply, alphaDeltaPointMeasure_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, alphaBetaIntersection_apply_alpha,
    alphaGammaIntersection_apply_alpha, alphaDeltaIntersection_apply_alpha]
  simp only [alphaBoundary_apply]
  push_cast
  ring

/-- Sarkar's point measure identity along `β` for arbitrary domains, by summation by parts along the
`β`-curves: pairing the boundary of `∂_β X` with the point measures of `Y` gives
`∂Y · ∂_β X = ∂_α Y · ∂_β X - ∂_β X · ∂_γ Y - ∂_β X · ∂_δ Y`. -/
theorem sum_betaArcBoundary_mul [Fintype PointAB] [Fintype PointBC] [Fintype PointBD]
    (X Y : Region → ℤ) :
    ∑ q, (Q.betaArcBoundary (Q.betaBoundary X) q : ℚ) *
        Sum.elim (Q.alphaBetaPointMeasure Y)
          (Sum.elim (Q.betaGammaPointMeasure Y) (Q.betaDeltaPointMeasure Y)) q =
      Q.alphaBetaIntersection Y X - Q.betaGammaIntersection X Y -
        Q.betaDeltaIntersection X Y := by
  rw [sum_mul_cornerSum_div_four Q.betaNext Q.betaLeft Q.betaRight X Y _ _
      (fun q => by simp only [betaArcBoundary_apply, betaBoundary_apply])
      (by rintro (p | p | p) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, alphaBetaPointMeasure_apply_beta,
          betaGammaPointMeasure_apply, betaDeltaPointMeasure_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, alphaBetaIntersection_apply,
    betaGammaIntersection_apply_beta, betaDeltaIntersection_apply_beta]
  simp only [betaBoundary_apply]
  push_cast
  ring

/-- Sarkar's point measure identity along `γ` for arbitrary domains, by summation by parts along the
`γ`-curves: pairing the boundary of `∂_γ X` with the point measures of `Y` gives
`∂Y · ∂_γ X = ∂_α Y · ∂_γ X + ∂_β Y · ∂_γ X - ∂_γ X · ∂_δ Y`. -/
theorem sum_gammaArcBoundary_mul [Fintype PointAC] [Fintype PointBC] [Fintype PointCD]
    (X Y : Region → ℤ) :
    ∑ q, (Q.gammaArcBoundary (Q.gammaBoundary X) q : ℚ) *
        Sum.elim (Q.alphaGammaPointMeasure Y)
          (Sum.elim (Q.betaGammaPointMeasure Y) (Q.gammaDeltaPointMeasure Y)) q =
      Q.alphaGammaIntersection Y X + Q.betaGammaIntersection Y X -
        Q.gammaDeltaIntersection X Y := by
  rw [sum_mul_cornerSum_div_four Q.gammaNext Q.gammaLeft Q.gammaRight X Y _ _
      (fun q => by simp only [gammaArcBoundary_apply, gammaBoundary_apply])
      (by rintro (p | p | p) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, alphaGammaPointMeasure_apply_gamma,
          betaGammaPointMeasure_apply_gamma, gammaDeltaPointMeasure_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, alphaGammaIntersection_apply,
    betaGammaIntersection_apply, gammaDeltaIntersection_apply_gamma]
  simp only [gammaBoundary_apply]
  push_cast
  ring

/-- Sarkar's point measure identity along `δ` for arbitrary domains, by summation by parts along the
`δ`-curves: pairing the boundary of `∂_δ X` with the point measures of `Y` gives
`∂Y · ∂_δ X = ∂_α Y · ∂_δ X + ∂_β Y · ∂_δ X + ∂_γ Y · ∂_δ X`. -/
theorem sum_deltaArcBoundary_mul [Fintype PointAD] [Fintype PointBD] [Fintype PointCD]
    (X Y : Region → ℤ) :
    ∑ q, (Q.deltaArcBoundary (Q.deltaBoundary X) q : ℚ) *
        Sum.elim (Q.alphaDeltaPointMeasure Y)
          (Sum.elim (Q.betaDeltaPointMeasure Y) (Q.gammaDeltaPointMeasure Y)) q =
      Q.alphaDeltaIntersection Y X + Q.betaDeltaIntersection Y X +
        Q.gammaDeltaIntersection Y X := by
  rw [sum_mul_cornerSum_div_four Q.deltaNext Q.deltaLeft Q.deltaRight X Y _ _
      (fun q => by simp only [deltaArcBoundary_apply, deltaBoundary_apply])
      (by rintro (p | p | p) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, alphaDeltaPointMeasure_apply_delta,
          betaDeltaPointMeasure_apply_delta, gammaDeltaPointMeasure_apply_delta]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, alphaDeltaIntersection_apply,
    betaDeltaIntersection_apply, gammaDeltaIntersection_apply]
  simp only [deltaBoundary_apply]
  push_cast
  ring

/-- Sarkar's point measure identity along `α` for a domain `X` whose `α`-boundary has boundary
the chains `a`, `b` and `c` at the points of `α ∩ β`, `α ∩ γ` and `α ∩ δ`: pairing them with
the point measures of a domain `Y` gives
`-∂_α X · ∂_β Y - ∂_α X · ∂_γ Y - ∂_α X · ∂_δ Y`. When the boundary of `∂_α X` runs from a
generator `p` to a generator `q`, the left side is `n_q(Y) - n_p(Y)`. -/
theorem sum_mul_pointMeasure_of_alphaArcBoundary_eq [Fintype PointAB] [Fintype PointAC]
    [Fintype PointAD] {X : Region → ℤ} {a : PointAB → ℤ} {b : PointAC → ℤ}
    {c : PointAD → ℤ}
    (h : Q.alphaArcBoundary (Q.alphaBoundary X) = Sum.elim a (Sum.elim b c)) (Y : Region → ℤ) :
    ∑ p, (a p : ℚ) * Q.alphaBetaPointMeasure Y p + ∑ p, (b p : ℚ) * Q.alphaGammaPointMeasure Y p +
        ∑ p, (c p : ℚ) * Q.alphaDeltaPointMeasure Y p =
      -Q.alphaBetaIntersection X Y - Q.alphaGammaIntersection X Y -
        Q.alphaDeltaIntersection X Y := by
  rw [← Q.sum_alphaArcBoundary_mul X Y, h, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Sarkar's point measure identity along `β` for a domain `X` whose `β`-boundary has boundary
the chains `a`, `b` and `c` at the points of `β ∩ α`, `β ∩ γ` and `β ∩ δ`: pairing them with
the point measures of a domain `Y` gives
`∂_α Y · ∂_β X - ∂_β X · ∂_γ Y - ∂_β X · ∂_δ Y`. When the boundary of `∂_β X` runs from a
generator `p` to a generator `q`, the left side is `n_q(Y) - n_p(Y)`. -/
theorem sum_mul_pointMeasure_of_betaArcBoundary_eq [Fintype PointAB] [Fintype PointBC]
    [Fintype PointBD] {X : Region → ℤ} {a : PointAB → ℤ} {b : PointBC → ℤ}
    {c : PointBD → ℤ}
    (h : Q.betaArcBoundary (Q.betaBoundary X) = Sum.elim a (Sum.elim b c)) (Y : Region → ℤ) :
    ∑ p, (a p : ℚ) * Q.alphaBetaPointMeasure Y p + ∑ p, (b p : ℚ) * Q.betaGammaPointMeasure Y p +
        ∑ p, (c p : ℚ) * Q.betaDeltaPointMeasure Y p =
      Q.alphaBetaIntersection Y X - Q.betaGammaIntersection X Y -
        Q.betaDeltaIntersection X Y := by
  rw [← Q.sum_betaArcBoundary_mul X Y, h, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Sarkar's point measure identity along `γ` for a domain `X` whose `γ`-boundary has boundary
the chains `a`, `b` and `c` at the points of `γ ∩ α`, `γ ∩ β` and `γ ∩ δ`: pairing them with
the point measures of a domain `Y` gives
`∂_α Y · ∂_γ X + ∂_β Y · ∂_γ X - ∂_γ X · ∂_δ Y`. When the boundary of `∂_γ X` runs from a
generator `p` to a generator `q`, the left side is `n_q(Y) - n_p(Y)`. -/
theorem sum_mul_pointMeasure_of_gammaArcBoundary_eq [Fintype PointAC] [Fintype PointBC]
    [Fintype PointCD] {X : Region → ℤ} {a : PointAC → ℤ} {b : PointBC → ℤ}
    {c : PointCD → ℤ}
    (h : Q.gammaArcBoundary (Q.gammaBoundary X) = Sum.elim a (Sum.elim b c)) (Y : Region → ℤ) :
    ∑ p, (a p : ℚ) * Q.alphaGammaPointMeasure Y p + ∑ p, (b p : ℚ) * Q.betaGammaPointMeasure Y p +
        ∑ p, (c p : ℚ) * Q.gammaDeltaPointMeasure Y p =
      Q.alphaGammaIntersection Y X + Q.betaGammaIntersection Y X -
        Q.gammaDeltaIntersection X Y := by
  rw [← Q.sum_gammaArcBoundary_mul X Y, h, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Sarkar's point measure identity along `δ` for a domain `X` whose `δ`-boundary has boundary
the chains `a`, `b` and `c` at the points of `δ ∩ α`, `δ ∩ β` and `δ ∩ γ`: pairing them with
the point measures of a domain `Y` gives
`∂_α Y · ∂_δ X + ∂_β Y · ∂_δ X + ∂_γ Y · ∂_δ X`. When the boundary of `∂_δ X` runs from a
generator `p` to a generator `q`, the left side is `n_q(Y) - n_p(Y)`. -/
theorem sum_mul_pointMeasure_of_deltaArcBoundary_eq [Fintype PointAD] [Fintype PointBD]
    [Fintype PointCD] {X : Region → ℤ} {a : PointAD → ℤ} {b : PointBD → ℤ}
    {c : PointCD → ℤ}
    (h : Q.deltaArcBoundary (Q.deltaBoundary X) = Sum.elim a (Sum.elim b c)) (Y : Region → ℤ) :
    ∑ p, (a p : ℚ) * Q.alphaDeltaPointMeasure Y p + ∑ p, (b p : ℚ) * Q.betaDeltaPointMeasure Y p +
        ∑ p, (c p : ℚ) * Q.gammaDeltaPointMeasure Y p =
      Q.alphaDeltaIntersection Y X + Q.betaDeltaIntersection Y X +
        Q.gammaDeltaIntersection Y X := by
  rw [← Q.sum_deltaArcBoundary_mul X Y, h, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- The full boundaries of two domains have intersection number zero: the sum of the six
intersection numbers `∂_a X · ∂_b Y`, for `a` before `b` in the order `α, β, γ, δ`, is unchanged by
exchanging `X` and `Y`. Equivalently `∂X · ∂Y = ∑_{a, b} ∂_a X · ∂_b Y = 0`, as for two cycles on a
closed surface which bound. -/
theorem sum_intersection_comm [Fintype PointAB] [Fintype PointBC] [Fintype PointCD]
    [Fintype PointAD] [Fintype PointAC] [Fintype PointBD] (X Y : Region → ℤ) :
    Q.alphaBetaIntersection X Y + Q.alphaGammaIntersection X Y + Q.alphaDeltaIntersection X Y +
        Q.betaGammaIntersection X Y + Q.betaDeltaIntersection X Y +
          Q.gammaDeltaIntersection X Y =
      Q.alphaBetaIntersection Y X + Q.alphaGammaIntersection Y X + Q.alphaDeltaIntersection Y X +
        Q.betaGammaIntersection Y X + Q.betaDeltaIntersection Y X +
          Q.gammaDeltaIntersection Y X := by
  have hα := Q.sum_alphaArcBoundary_mul X Y
  have hβ := Q.sum_betaArcBoundary_mul X Y
  have hγ := Q.sum_gammaArcBoundary_mul X Y
  have hδ := Q.sum_deltaArcBoundary_mul X Y
  -- At each crossing the corners of the two boundary parts through it cancel.
  have hAB p := eq_neg_of_add_eq_zero_right (Q.boundary_boundary_alphaBeta_eq_zero X p)
  have hAC p := eq_neg_of_add_eq_zero_right (Q.boundary_boundary_alphaGamma_eq_zero X p)
  have hAD p := eq_neg_of_add_eq_zero_right (Q.boundary_boundary_alphaDelta_eq_zero X p)
  have hBC p := eq_neg_of_add_eq_zero_right (Q.boundary_boundary_betaGamma_eq_zero X p)
  have hBD p := eq_neg_of_add_eq_zero_right (Q.boundary_boundary_betaDelta_eq_zero X p)
  have hCD p := eq_neg_of_add_eq_zero_right (Q.boundary_boundary_gammaDelta_eq_zero X p)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hα hβ hγ hδ
  simp only [hAB, hAC, hAD, hBC, hBD, hCD, Int.cast_neg, neg_mul, sum_neg_distrib] at hβ hγ hδ
  linarith

end Sarkar

end HeegaardQuadrupleRegionSystem

end TauCeti
