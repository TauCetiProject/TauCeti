/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.LowDimTopology.Bordered.Domain
public import TauCeti.LowDimTopology.Heegaard.CrossingPairing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Data.Int.MulPred

/-!
# The grading of domains in bordered Heegaard diagrams

The bordered invariants of Lipshitz, Ozsváth and Thurston are graded by the nonabelian group
`G'(4k)` of the strands algebra, through a grading of domains. In Tau Ceti `G'(n)` is the
subgroup `TauCeti.StrandGradingGroup.gPrime` of the ambient central extension
`TauCeti.StrandGradingGroup (Fin n)`; the grading `g'` below is defined in this ambient group,
and the grading of every domain connecting two generators lies in `G'(n)`. For a domain `B`
connecting the generator `x` to the generator `y` of a bordered Heegaard diagram,

  `g'(B) = (-e(B) - n_x(B) - n_y(B), ∂^∂ B)`,

where `e(B)` is the Euler measure of `B`, `n_x(B)` and `n_y(B)` are its point measures at the two
generators, and `∂^∂ B` is the part of its boundary along `∂Σ`, recorded by its border class
(`TauCeti.BorderedHeegaardRegionSystem.borderClass`). This file defines these quantities for the
incidence data `TauCeti.BorderedHeegaardRegionSystem` and proves that `g'` is multiplicative under
juxtaposition of domains, `g'(B₁ * B₂) = g'(B₁) g'(B₂)`
(`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.domainGrading_add`). This is the input for
the grading sets of the type `A` module and the type `D` structure of the diagram: the images of
the periodic domains at a generator `x₀` form a subgroup `P(x₀)`
(`TauCeti.BorderedHeegaardRegionSystem.periodicGradings`), and the grading of a generator `x` is
the coset `P(x₀) g'(B)` for any domain `B` from `x₀` to `x` with basepoint multiplicity zero,
which does not depend on the choice of `B`
(`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.rightRel_domainGrading`). The same holds
for the gradings `P_S(x₀)` of the domains of any subgroup `S` of the periodic domains
(`TauCeti.BorderedHeegaardRegionSystem.periodicGradingsOf`), with the domains `B` restricted so
that their differences lie in `S`
(`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.rightRel_periodicGradingsOf_domainGrading`).
These cosets lie in `G'(n)`: the grading of a domain does
(`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.domainGrading_mem_gPrime`), so `P(x₀)` is a
subgroup of `G'(n)` (`TauCeti.BorderedHeegaardRegionSystem.periodicGradings_le_gPrime`).

The point measure `n_p(B)` at an intersection point `p` is the average multiplicity of `B` at the
four corners at `p`, as for closed diagrams (`TauCeti.HeegaardRegionSystem.pointMeasure`). The
regions along the boundary have further corners, where the `α`-arcs meet `∂Σ` at a right angle:
each end `i` of an arc is a corner of the regions beside the two intervals of `∂Σ` at `i`. With
every corner contributing one quarter, the Euler measure of a region `R` with `k` corners is
`χ(R) - k / 4`, the Euler characteristics `χ(R)` being an explicit argument as they are not
determined by the incidence data.

Multiplicativity rests on a bordered form of the reciprocity of point measures. For two domains
`D` and `E`, pairing `∂(∂D ∩ α)` with the point measures of `E` and `∂(∂E ∩ β)` with the point
measures of `D` no longer gives opposite values: summation by parts along an `α`-arc leaves a
contribution at its two ends, and in total the two pairings add up to `∑ᵢ (∂^∂ D)(i) m_E(i)`, where
`m_E(i)` is the multiplicity of `E` at the boundary point `i`, the average of its multiplicities
at the two adjacent intervals. When `E` has basepoint multiplicity `n_z(E)`, this multiplicity is
`n_z(E) + m(∂^∂ E, i)` (`TauCeti.StrandGradingGroup.pointMultiplicity`), and since `∂^∂ D` has
total sum zero the boundary contribution is the linking `L(∂^∂ D, ∂^∂ E)` of
`TauCeti.StrandGradingGroup.linking`. For `D` from `x` to `y` and `E` from `y` to `w` this gives

  `n_x(E) + n_w(D) = n_y(D) + n_y(E) - L(∂^∂ D, ∂^∂ E)`,

which is exactly the correction term `L` in the product of `TauCeti.StrandGradingGroup`.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.pointMeasure`: the point measure `n_p(D)`.
* `TauCeti.BorderedHeegaardRegionSystem.generatorPointMeasure`: the point measure `n_x(D)` of a
  generator.
* `TauCeti.BorderedHeegaardRegionSystem.borderPointMultiplicity`: the multiplicity of a domain at
  a point of the boundary.
* `TauCeti.BorderedHeegaardRegionSystem.cornerCount`: the number of corners of a region, at the
  intersection points and at the ends of the arcs.
* `TauCeti.BorderedHeegaardRegionSystem.eulerMeasure`: the Euler measure `e(D)`.
* `TauCeti.BorderedHeegaardRegionSystem.domainGrading`: the grading
  `g'(D) = (-e(D) - n_x(D) - n_y(D), ∂^∂ D)`.
* `TauCeti.BorderedHeegaardRegionSystem.periodicGrading`,
  `TauCeti.BorderedHeegaardRegionSystem.periodicGradings`: the grading of periodic domains at a
  generator, as a homomorphism, and its image `P(x)`.
* `TauCeti.BorderedHeegaardRegionSystem.periodicGradingsOf`: the image `P_S(x)` of a subgroup `S`
  of the periodic domains, monotone in `S` (`periodicGradingsOf_mono`).

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.borderPointMultiplicity_eq_add_pointMultiplicity`: the
  multiplicity at a boundary point is the basepoint multiplicity plus the multiplicity of the
  border class.
* `TauCeti.BorderedHeegaardRegionSystem.eulerMeasure_eq_sub_sum_pointMeasure`: the Euler measure
  is `∑ χ(R) D(R) - ∑ₚ n_p(D) - ∑ᵢ m_D(i) / 2`.
* `sum_alphaArcBoundary_mul_pointMeasure_add_sum_betaArcBoundary_mul_pointMeasure`: the bordered
  reciprocity of point measures, and its form
  `sum_alphaArcBoundary_mul_pointMeasure_add_sum_betaArcBoundary_mul_pointMeasure_eq_linking`
  with the linking of the border classes.
* `IsDomainBetween.generatorPointMeasure_add_generatorPointMeasure`, in the namespace
  `TauCeti.BorderedHeegaardRegionSystem`: `n_x(E) + n_w(D) = n_y(D) + n_y(E) - L(∂^∂ D, ∂^∂ E)`.
* `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.domainGrading_add`: the grading is
  multiplicative under juxtaposition, and
  `TauCeti.BorderedHeegaardRegionSystem.domainGrading_neg`: reversing a domain inverts its grading.
* `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.domainGrading_eq_inv_mul_mul`,
  `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.periodicGradingsOf_eq` and
  `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.periodicGradings_eq`: a domain `D` from
  `x` to `y` conjugates the grading of a periodic domain at `x` into its grading at `y`, and so
  `P(x)` into `P(y)`, `P(y) = g'(D)⁻¹ P(x) g'(D)`, and likewise `P_S(x)` into `P_S(y)`.
* `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.rightRel_periodicGradingsOf_domainGrading`
  and `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.rightRel_domainGrading`: two domains
  from `x₀` to `x` whose difference lies in `S` have gradings in the same coset of `P_S(x₀)`, so
  two such domains with the same basepoint multiplicity have gradings in the same coset of
  `P(x₀)`.
* `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.domainGrading_mem_gPrime`: the grading
  of a domain lies in `G'(n)`, its Maslov component being congruent modulo one to a quarter of the
  number of points at which `∂^∂ D` is odd. This is the bordered counterpart of the integrality of
  the Maslov index of a domain in a closed diagram, and
  `TauCeti.BorderedHeegaardRegionSystem.periodicGradings_le_gPrime`: `P(x)` is a subgroup of
  `G'(n)`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 10:
  the grading `g'` of domains, its multiplicativity, and the grading sets of the bordered
  invariants as cosets of the gradings of periodic domains.
* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Topol. **4** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), for the combinatorial proof of the
  reciprocity of point measures in closed diagrams.
-/

public section

open Finset

open scoped Pointwise

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

/-! ### Point measures -/

section PointMeasure

/-- The four regions with a corner at the intersection point `p`, with repetition: the regions
to the left and to the right of the `α`-segment ending at `p`, then those of the `α`-segment
starting at `p`. -/
def cornerRegion (p : Point) : Fin 4 → Region :=
  ![H.alphaLeft (H.alphaNext.symm (.inl p)), H.alphaRight (H.alphaNext.symm (.inl p)),
    H.alphaLeft (.inl p), H.alphaRight (.inl p)]

theorem cornerRegion_eq (p : Point) :
    H.cornerRegion p =
      ![H.alphaLeft (H.alphaNext.symm (.inl p)), H.alphaRight (H.alphaNext.symm (.inl p)),
        H.alphaLeft (.inl p), H.alphaRight (.inl p)] :=
  (rfl)

/-- The two regions with a corner at the end `i` of an `α`-arc on the boundary: the regions
beside the intervals of `∂Σ` below and above `i`. -/
def borderCornerRegion (i : Fin n) : Fin 2 → Region :=
  ![H.borderRegion i.castSucc, H.borderRegion i.succ]

@[simp]
theorem borderCornerRegion_zero (i : Fin n) :
    H.borderCornerRegion i 0 = H.borderRegion i.castSucc :=
  (rfl)

@[simp]
theorem borderCornerRegion_one (i : Fin n) : H.borderCornerRegion i 1 = H.borderRegion i.succ :=
  (rfl)

/-- The point measure `n_p(D)`: the average multiplicity of the domain `D` at the four corners
at the intersection point `p`, read along the `α`-segments ending and starting at `p`
(`TauCeti.HeegaardRegionSystem.crossingPointMeasure`). -/
def pointMeasure : (Region → ℤ) →+ Point → ℚ :=
  HeegaardRegionSystem.crossingPointMeasure H.alphaNext H.alphaLeft H.alphaRight Sum.inl

@[simp]
theorem pointMeasure_apply (D : Region → ℤ) (p : Point) :
    H.pointMeasure D p =
      ((D (H.alphaLeft (H.alphaNext.symm (.inl p))) : ℚ) +
        D (H.alphaRight (H.alphaNext.symm (.inl p))) + D (H.alphaLeft (.inl p)) +
          D (H.alphaRight (.inl p))) / 4 := by
  rw [pointMeasure, HeegaardRegionSystem.crossingPointMeasure_apply]
  push_cast
  ring

theorem pointMeasure_apply_eq_sum (D : Region → ℤ) (p : Point) :
    H.pointMeasure D p = (∑ i, (D (H.cornerRegion p i) : ℚ)) / 4 := by
  rw [pointMeasure_apply, cornerRegion_eq, Fin.sum_univ_four]
  rfl

/-- The four corners at a crossing are also the regions on the two sides of the `β`-segment
ending there and of the `β`-segment starting there, so the point measure can be read off along
`β`. -/
theorem pointMeasure_apply_beta (D : Region → ℤ) (p : Point) :
    H.pointMeasure D p =
      ((D (H.betaLeft (H.betaNext.symm p)) : ℚ) + D (H.betaRight (H.betaNext.symm p)) +
        D (H.betaLeft p) + D (H.betaRight p)) / 4 := by
  rw [pointMeasure_apply]
  congr 1
  norm_cast
  linear_combination (H.crossingCompatible p).corner_sum_eq D

/-- The point measure `n_x(D) = ∑ᵢ n_{xᵢ}(D)` of a domain `D` at a generator `x`
(`TauCeti.HeegaardRegionSystem.sumPointMeasure`). -/
def generatorPointMeasure (x : H.Generator) : (Region → ℤ) →+ ℚ :=
  HeegaardRegionSystem.sumPointMeasure H.pointMeasure x.point

@[simp]
theorem generatorPointMeasure_apply (x : H.Generator) (D : Region → ℤ) :
    H.generatorPointMeasure x D = ∑ j, H.pointMeasure D (x.point j) :=
  HeegaardRegionSystem.sumPointMeasure_apply _ _ D

/-- The point measure of a generator is the pairing of its `0`-chain with the point measures. -/
theorem generatorPointMeasure_eq_sum_generatorChain [Fintype Point] (x : H.Generator)
    (D : Region → ℤ) :
    H.generatorPointMeasure x D = ∑ q, (H.generatorChain x q : ℚ) * H.pointMeasure D q := by
  rw [generatorPointMeasure_apply]
  exact (H.sum_generatorChain_mul x (H.pointMeasure D)).symm

/-- The multiplicity `m_D(i)` of a domain at the point `i` of the boundary: the average of its
multiplicities at the two intervals of `∂Σ` on either side of `i`. -/
def borderPointMultiplicity : (Region → ℤ) →+ Fin n → ℚ where
  toFun D i := ((D (H.borderRegion i.castSucc) : ℚ) + D (H.borderRegion i.succ)) / 2
  map_zero' := by ext; simp
  map_add' D E := by ext; simp only [Pi.add_apply, Int.cast_add]; ring

@[simp]
theorem borderPointMultiplicity_apply (D : Region → ℤ) (i : Fin n) :
    H.borderPointMultiplicity D i =
      ((D (H.borderRegion i.castSucc) : ℚ) + D (H.borderRegion i.succ)) / 2 :=
  (rfl)

/-- **The multiplicity at a boundary point and the border class.** The multiplicity of a domain
at the boundary point `i` is its basepoint multiplicity plus the multiplicity `m(∂^∂ D, i)` of the
class of `∂^∂ D` at `i`. -/
theorem borderPointMultiplicity_eq_add_pointMultiplicity (D : Region → ℤ) (i : Fin n) :
    H.borderPointMultiplicity D i =
      D (H.borderRegion 0) + StrandGradingGroup.pointMultiplicity i (H.borderClass D) := by
  have h₁ := H.apply_borderRegion_castSucc D i
  have h₂ : D (H.borderRegion i.succ) = D (H.borderRegion i.castSucc) - H.borderClass D i := by
    rw [borderClass_apply]
    ring
  rw [borderPointMultiplicity_apply, StrandGradingGroup.pointMultiplicity_apply, h₂, h₁]
  push_cast
  ring

/-- The multiplicities of a domain at the points of the boundary add up to its multiplicities at
the intervals `i < n` of `∂Σ - z`: every other interval lies beside two boundary points, and the
two outer intervals `0` and `n` both lie in the region of the basepoint. -/
theorem sum_borderPointMultiplicity (D : Region → ℤ) :
    ∑ i, H.borderPointMultiplicity D i = ∑ i : Fin n, (D (H.borderRegion i.castSucc) : ℚ) := by
  -- The border class sums to zero, so the intervals above the points carry the same total
  -- multiplicity as those below them.
  have h : ∑ i : Fin n, (D (H.borderRegion i.succ) : ℚ) =
      ∑ i : Fin n, (D (H.borderRegion i.castSucc) : ℚ) := by
    have := H.sum_borderClass D
    simp only [borderClass_apply, sum_sub_distrib, sub_eq_zero] at this
    exact_mod_cast this.symm
  simp only [borderPointMultiplicity_apply, ← sum_div, sum_add_distrib, h]
  ring

end PointMeasure

/-! ### Reciprocity of point measures -/

section Reciprocity

/-- The corner sum of `E` at a node of the `α`-curves, divided by four: the point measure at an
intersection point, and at the boundary node of an arc the corners at its two ends. -/
private def nodeMeasure (E : Region → ℤ) (v : Point ⊕ Arc) : ℚ :=
  ((E (H.alphaLeft (H.alphaNext.symm v)) + E (H.alphaRight (H.alphaNext.symm v)) +
    (E (H.alphaLeft v) + E (H.alphaRight v)) : ℤ) : ℚ) / 4

/-- At the boundary node of an arc, the boundary term of summation by parts along the arc is the
multiplicity-weighted border class at its two ends. -/
private theorem boundary_term_eq (D E : Region → ℤ) (a : Arc) :
    (((D (H.alphaLeft (H.alphaNext.symm (.inr a))) - D (H.alphaRight (H.alphaNext.symm (.inr a))) +
          (D (H.alphaLeft (.inr a)) - D (H.alphaRight (.inr a)))) *
        (E (H.alphaLeft (.inr a)) + E (H.alphaRight (.inr a)) -
          (E (H.alphaLeft (H.alphaNext.symm (.inr a))) +
            E (H.alphaRight (H.alphaNext.symm (.inr a))))) : ℤ) : ℚ) / 4 -
        (H.alphaArcBoundary (H.alphaBoundary D) (.inr a) : ℚ) * H.nodeMeasure E (.inr a) =
      (H.borderClass D (H.arcEnd (.inl a)) : ℚ) * H.borderPointMultiplicity E (H.arcEnd (.inl a)) +
        (H.borderClass D (H.arcEnd (.inr a)) : ℚ) *
          H.borderPointMultiplicity E (H.arcEnd (.inr a)) := by
  simp only [nodeMeasure, alphaArcBoundary_apply, alphaBoundary_apply, borderClass_apply,
    borderPointMultiplicity_apply, H.alphaLeft_inr, H.alphaRight_inr, H.alphaLeft_symm_inr,
    H.alphaRight_symm_inr]
  push_cast
  ring

variable [Fintype Point]

/-- **Reciprocity of point measures in a bordered diagram.** For any two domains `D` and `E`,
pairing `∂(∂D ∩ α)` with the point measures of `E` and `∂(∂E ∩ β)` with those of `D` adds up to
the border class of `D` paired with the multiplicities of `E` at the boundary points. In a closed
diagram the two pairings cancel; here summation by parts along each `α`-arc leaves a contribution
at its two ends. -/
theorem sum_alphaArcBoundary_mul_pointMeasure_add_sum_betaArcBoundary_mul_pointMeasure
    (D E : Region → ℤ) :
    ∑ q, (H.alphaArcBoundary (H.alphaBoundary D) (.inl q) : ℚ) * H.pointMeasure E q +
      ∑ q, (H.betaArcBoundary (H.betaBoundary E) q : ℚ) * H.pointMeasure D q =
      ∑ i, (H.borderClass D i : ℚ) * H.borderPointMultiplicity E i := by
  have := H.finite_arc
  have := Fintype.ofFinite Arc
  -- Summation by parts along the `α`-curves, including the boundary nodes, and along the
  -- `β`-circles.
  have hα := HeegaardRegionSystem.sum_mul_cornerSum_div_four H.alphaNext H.alphaLeft
    H.alphaRight D E (H.alphaArcBoundary (H.alphaBoundary D)) (H.nodeMeasure E)
    (fun v => by simp only [alphaArcBoundary_apply, alphaBoundary_apply]) fun v => rfl
  have hβ := HeegaardRegionSystem.sum_mul_cornerSum_div_four H.betaNext H.betaLeft
    H.betaRight E D (H.betaArcBoundary (H.betaBoundary E)) (H.pointMeasure D)
    (fun q => by simp only [betaArcBoundary_apply, betaBoundary_apply])
    (fun q => by rw [pointMeasure_apply_beta]; push_cast; ring)
  have hnode (q : Point) : H.nodeMeasure E (.inl q) = H.pointMeasure E q := by
    rw [nodeMeasure, pointMeasure_apply]
    push_cast
    ring
  simp only [Fintype.sum_sum_type, Int.cast_add, hnode] at hα
  -- The cross terms at the intersection points cancel.
  have hcross := congrArg (Int.cast : ℤ → ℚ)
    (sum_eq_zero fun q (_ : q ∈ univ) => (H.crossingCompatible q).cross_add_cross_eq_zero D E)
  rw [sum_add_distrib, Int.cast_add, Int.cast_zero] at hcross
  -- The boundary terms at the ends of the arcs give the border class paired with the
  -- multiplicities at the boundary points.
  have hbd := sum_congr rfl fun a (_ : a ∈ univ) => H.boundary_term_eq D E a
  rw [sum_sub_distrib, ← sum_div, ← Int.cast_sum, sum_add_distrib] at hbd
  have hends (f : Fin n → ℚ) :
      ∑ a, f (H.arcEnd (.inl a)) + ∑ a, f (H.arcEnd (.inr a)) = ∑ i, f i := by
    rw [← H.arcEnd.sum_comp, Fintype.sum_sum_type]
  rw [hends fun i => (H.borderClass D i : ℚ) * H.borderPointMultiplicity E i] at hbd
  linear_combination hα + hβ + hcross / 4 + hbd

/-- **Reciprocity of point measures and the linking form.** For any two domains `D` and `E`,
pairing `∂(∂D ∩ α)` with the point measures of `E` and `∂(∂E ∩ β)` with those of `D` adds up to
the linking `L(∂^∂ D, ∂^∂ E)` of their border classes. -/
theorem sum_alphaArcBoundary_mul_pointMeasure_add_sum_betaArcBoundary_mul_pointMeasure_eq_linking
    (D E : Region → ℤ) :
    ∑ q, (H.alphaArcBoundary (H.alphaBoundary D) (.inl q) : ℚ) * H.pointMeasure E q +
      ∑ q, (H.betaArcBoundary (H.betaBoundary E) q : ℚ) * H.pointMeasure D q =
      StrandGradingGroup.linking (H.borderClass D) (H.borderClass E) := by
  have hsum : ∑ i, (H.borderClass D i : ℚ) = 0 := by exact_mod_cast H.sum_borderClass D
  rw [sum_alphaArcBoundary_mul_pointMeasure_add_sum_betaArcBoundary_mul_pointMeasure,
    StrandGradingGroup.linking_apply]
  simp only [borderPointMultiplicity_eq_add_pointMultiplicity, mul_add, sum_add_distrib,
    ← sum_mul, hsum, zero_mul, zero_add]

variable {H} {x y w : H.Generator} {D E : Region → ℤ}

omit [Fintype Point] in
/-- **The point measures of juxtaposable domains.** When `D` connects `x` to `y` and `E`
connects `y` to `w`, `n_x(E) + n_w(D) = n_y(D) + n_y(E) - L(∂^∂ D, ∂^∂ E)`. In a closed diagram
the linking term is absent. -/
theorem IsDomainBetween.generatorPointMeasure_add_generatorPointMeasure [Finite Point]
    (hD : H.IsDomainBetween x y D) (hE : H.IsDomainBetween y w E) :
    H.generatorPointMeasure x E + H.generatorPointMeasure w D =
      H.generatorPointMeasure y D + H.generatorPointMeasure y E -
        StrandGradingGroup.linking (H.borderClass D) (H.borderClass E) := by
  have := Fintype.ofFinite Point
  -- `∂(∂D ∩ α) = y - x` at the intersection points and `∂(∂E ∩ β) = y - w`, so the two pairings
  -- are `n_y(E) - n_x(E)` and `n_y(D) - n_w(D)`.
  have h :=
    H.sum_alphaArcBoundary_mul_pointMeasure_add_sum_betaArcBoundary_mul_pointMeasure_eq_linking D E
  simp only [isDomainBetween_iff.mp hD |>.1, (isDomainBetween_iff.mp hE).2, Pi.sub_apply,
    Int.cast_sub, sub_mul, sum_sub_distrib, ← generatorPointMeasure_eq_sum_generatorChain] at h
  linarith

end Reciprocity

/-! ### The Euler measure -/

section EulerMeasure

variable [Fintype Point] [DecidableEq Region]

/-- The number of corners of the region `r`: the corners at the intersection points, counted
with multiplicity over the four corners at each point, and the corners at the ends of the arcs on
the boundary, two at each end. -/
def cornerCount (r : Region) : ℕ :=
  #{c : Point × Fin 4 | H.cornerRegion c.1 c.2 = r} +
    #{c : Fin n × Fin 2 | H.borderCornerRegion c.1 c.2 = r}

theorem cornerCount_eq_card (r : Region) :
    H.cornerCount r = #{c : Point × Fin 4 | H.cornerRegion c.1 c.2 = r} +
      #{c : Fin n × Fin 2 | H.borderCornerRegion c.1 c.2 = r} :=
  (rfl)

/-- The number of corners of a region is the number of corner positions it labels, written as a
double sum over the intersection points and their four corners plus a sum over the ends of the
arcs on the boundary, each with the intervals of `∂Σ` below and above it. -/
theorem cornerCount_eq_sum_sum_add_sum (r : Region) :
    H.cornerCount r = (∑ p, ∑ k, if H.cornerRegion p k = r then 1 else 0) +
      ∑ i : Fin n, ((if H.borderRegion i.castSucc = r then 1 else 0) +
        if H.borderRegion i.succ = r then 1 else 0) := by
  rw [cornerCount_eq_card, card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, borderCornerRegion_zero, borderCornerRegion_one]

variable [Fintype Region]

/-- The Euler measure `e(D) = ∑ D(R) (χ(R) - k(R) / 4)` of a domain, where `χ(R)` is the Euler
characteristic of the region `R`, supplied as `χ`, and `k(R)` is its number of corners, at the
intersection points and at the ends of the arcs. -/
def eulerMeasure (χ : Region → ℤ) : (Region → ℤ) →+ ℚ where
  toFun D := ∑ r, (D r : ℚ) * (χ r - H.cornerCount r / 4)
  map_zero' := by simp
  map_add' D E := by simp [add_mul, sum_add_distrib]

@[simp]
theorem eulerMeasure_apply (χ : Region → ℤ) (D : Region → ℤ) :
    H.eulerMeasure χ D = ∑ r, (D r : ℚ) * (χ r - H.cornerCount r / 4) :=
  (rfl)

/-- The Euler measure of a single region `R` is `χ(R) - k(R) / 4`. -/
theorem eulerMeasure_single (χ : Region → ℤ) (r : Region) :
    H.eulerMeasure χ (Pi.single r 1) = χ r - H.cornerCount r / 4 := by
  simp [Pi.single_apply]

/-- Each corner contributes a quarter of the multiplicity at its region to the point measure at
its vertex, so the Euler measure is `∑ χ(R) D(R) - ∑ₚ n_p(D) - ∑ᵢ m_D(i) / 2`, the two corners at
the boundary point `i` contributing `m_D(i) / 2`. -/
theorem eulerMeasure_eq_sub_sum_pointMeasure (χ : Region → ℤ) (D : Region → ℤ) :
    H.eulerMeasure χ D = ∑ r, (χ r : ℚ) * D r - ∑ p, H.pointMeasure D p -
      (∑ i, H.borderPointMultiplicity D i) / 2 := by
  have hcorner : ∑ r, (D r : ℚ) * #{c : Point × Fin 4 | H.cornerRegion c.1 c.2 = r} =
      ∑ p, 4 * H.pointMeasure D p := by
    simp_rw [mul_comm (D _ : ℚ), ← nsmul_eq_mul]
    rw [sum_card_filter_nsmul_eq_sum_comp (g := fun c : Point × Fin 4 => H.cornerRegion c.1 c.2)
      (fun _ _ => mem_univ _), Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [pointMeasure_apply_eq_sum, mul_div_cancel₀ _ four_ne_zero]
  have hborder : ∑ r, (D r : ℚ) * #{c : Fin n × Fin 2 | H.borderCornerRegion c.1 c.2 = r} =
      ∑ i, 2 * H.borderPointMultiplicity D i := by
    simp_rw [mul_comm (D _ : ℚ), ← nsmul_eq_mul]
    rw [sum_card_filter_nsmul_eq_sum_comp
      (g := fun c : Fin n × Fin 2 => H.borderCornerRegion c.1 c.2) (fun _ _ => mem_univ _),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [borderPointMultiplicity_apply, mul_div_cancel₀ _ two_ne_zero, Fin.sum_univ_two,
      borderCornerRegion_zero, borderCornerRegion_one]
  have h (r : Region) : (D r : ℚ) * (χ r - H.cornerCount r / 4) =
      χ r * D r - D r * #{c : Point × Fin 4 | H.cornerRegion c.1 c.2 = r} / 4 -
        D r * #{c : Fin n × Fin 2 | H.borderCornerRegion c.1 c.2 = r} / 4 := by
    rw [cornerCount_eq_card]
    push_cast
    ring
  rw [eulerMeasure_apply, sum_congr rfl fun r _ => h r, sum_sub_distrib, sum_sub_distrib,
    ← sum_div, ← sum_div, hcorner, hborder, ← mul_sum, ← mul_sum]
  ring

end EulerMeasure

/-! ### The grading of domains -/

section Grading

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The grading `g'(D) = (-e(D) - n_x(D) - n_y(D), ∂^∂ D)` of a domain `D` from the generator
`x` to the generator `y` in the grading group of the strands algebra, for the Euler
characteristics `χ` of the regions. -/
def domainGrading (χ : Region → ℤ) (x y : H.Generator) (D : Region → ℤ) :
    StrandGradingGroup (Fin n) :=
  .mk (-(H.eulerMeasure χ D + H.generatorPointMeasure x D + H.generatorPointMeasure y D))
    (H.borderClass D)

@[simp]
theorem domainGrading_maslov (χ : Region → ℤ) (x y : H.Generator) (D : Region → ℤ) :
    (H.domainGrading χ x y D).maslov =
      -(H.eulerMeasure χ D + H.generatorPointMeasure x D + H.generatorPointMeasure y D) :=
  StrandGradingGroup.mk_maslov _ _

@[simp]
theorem domainGrading_boundary (χ : Region → ℤ) (x y : H.Generator) (D : Region → ℤ) :
    (H.domainGrading χ x y D).boundary = H.borderClass D :=
  StrandGradingGroup.mk_boundary _ _

/-- The zero domain has grading `1`. -/
@[simp]
theorem domainGrading_zero (χ : Region → ℤ) (x : H.Generator) : H.domainGrading χ x x 0 = 1 := by
  ext <;> simp

/-- Reversing a domain inverts its grading: the border class has total sum zero, so the linking
term of the inverse vanishes. -/
theorem domainGrading_neg (χ : Region → ℤ) (x y : H.Generator) (D : Region → ℤ) :
    H.domainGrading χ y x (-D) = (H.domainGrading χ x y D)⁻¹ := by
  have hsum : ∑ i, (H.borderClass D i : ℚ) = 0 := by exact_mod_cast H.sum_borderClass D
  ext
  · simp only [domainGrading_maslov, map_neg, StrandGradingGroup.inv_maslov,
      domainGrading_boundary, StrandGradingGroup.linking_self, hsum]
    ring
  · simp only [domainGrading_boundary, StrandGradingGroup.inv_boundary, map_neg]

variable {H} {x y w : H.Generator} {D E : Region → ℤ}

/-- **The grading of domains is multiplicative.** If `D` connects `x` to `y` and `E` connects
`y` to `w`, then `g'(D + E) = g'(D) g'(E)` in the grading group of the strands algebra. -/
theorem IsDomainBetween.domainGrading_add (χ : Region → ℤ) (hD : H.IsDomainBetween x y D)
    (hE : H.IsDomainBetween y w E) :
    H.domainGrading χ x w (D + E) = H.domainGrading χ x y D * H.domainGrading χ y w E := by
  have := hD.generatorPointMeasure_add_generatorPointMeasure hE
  ext
  · simp only [domainGrading_maslov, map_add, StrandGradingGroup.mul_maslov,
      domainGrading_boundary]
    linarith
  · simp only [domainGrading_boundary, StrandGradingGroup.mul_boundary, map_add]

variable (H) in
/-- The grading of the periodic domains at a generator `x`, as a homomorphism to the grading
group: periodic domains connect `x` to itself, so their gradings multiply. -/
def periodicGrading (χ : Region → ℤ) (x : H.Generator) :
    Multiplicative H.periodicDomains →* StrandGradingGroup (Fin n) where
  toFun P := H.domainGrading χ x x (P.toAdd : Region → ℤ)
  map_one' := by simp
  map_mul' P Q := by
    simp only [toAdd_mul, AddSubgroup.coe_add]
    exact (isDomainBetween_self_iff.mpr P.toAdd.property).1.domainGrading_add χ
      (isDomainBetween_self_iff.mpr Q.toAdd.property).1

@[simp]
theorem periodicGrading_apply (χ : Region → ℤ) (x : H.Generator)
    (P : Multiplicative H.periodicDomains) :
    H.periodicGrading χ x P = H.domainGrading χ x x (P.toAdd : Region → ℤ) :=
  (rfl)

variable (H) in
/-- The subgroup `P_S(x)` of the grading group formed by the gradings at the generator `x` of the
periodic domains in a subgroup `S` of the periodic domains. -/
def periodicGradingsOf (χ : Region → ℤ) (S : AddSubgroup (Region → ℤ))
    (hS : S ≤ H.periodicDomains) (x : H.Generator) : Subgroup (StrandGradingGroup (Fin n)) :=
  ((H.periodicGrading χ x).comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion hS))).range

theorem mem_periodicGradingsOf_iff {χ : Region → ℤ} {S : AddSubgroup (Region → ℤ)}
    {hS : S ≤ H.periodicDomains} {x : H.Generator} {a : StrandGradingGroup (Fin n)} :
    a ∈ H.periodicGradingsOf χ S hS x ↔ ∃ P ∈ S, H.domainGrading χ x x P = a := by
  simp only [periodicGradingsOf, MonoidHom.mem_range, MonoidHom.comp_apply,
    AddMonoidHom.toMultiplicative_apply_apply, periodicGrading_apply, toAdd_ofAdd,
    AddSubgroup.coe_inclusion]
  exact ⟨fun ⟨P, hP⟩ => ⟨_, P.toAdd.property, hP⟩, fun ⟨P, hP, h⟩ => ⟨.ofAdd ⟨P, hP⟩, h⟩⟩

/-- The gradings `P_S(x)` grow with the subgroup `S` of periodic domains. -/
theorem periodicGradingsOf_mono {χ : Region → ℤ} {S T : AddSubgroup (Region → ℤ)}
    {hS : S ≤ H.periodicDomains} {hT : T ≤ H.periodicDomains} (hST : S ≤ T) (x : H.Generator) :
    H.periodicGradingsOf χ S hS x ≤ H.periodicGradingsOf χ T hT x := fun _ ha =>
  have ⟨P, hP, h⟩ := mem_periodicGradingsOf_iff.1 ha
  mem_periodicGradingsOf_iff.2 ⟨P, hST hP, h⟩

variable (H) in
/-- The subgroup `P(x)` of the grading group formed by the gradings of the periodic domains at
the generator `x`. -/
@[expose]
def periodicGradings (χ : Region → ℤ) (x : H.Generator) : Subgroup (StrandGradingGroup (Fin n)) :=
  H.periodicGradingsOf χ H.periodicDomains le_rfl x

theorem mem_periodicGradings_iff {χ : Region → ℤ} {x : H.Generator}
    {a : StrandGradingGroup (Fin n)} :
    a ∈ H.periodicGradings χ x ↔ ∃ P ∈ H.periodicDomains, H.domainGrading χ x x P = a :=
  mem_periodicGradingsOf_iff

/-- For a domain `D` from `x` to `y`, the grading of a periodic domain `P` at `y` is its grading
at `x` conjugated by `g'(D)`: `P` is the juxtaposition `-D + P + D` through `x`. -/
theorem IsDomainBetween.domainGrading_eq_inv_mul_mul (χ : Region → ℤ)
    (hD : H.IsDomainBetween x y D) {P : Region → ℤ} (hP : P ∈ H.periodicDomains) :
    H.domainGrading χ y y P =
      (H.domainGrading χ x y D)⁻¹ * H.domainGrading χ x x P * H.domainGrading χ x y D := by
  rw [← domainGrading_neg, ← hD.neg.domainGrading_add χ (isDomainBetween_self_iff.mpr hP).1,
    ← (hD.neg.add (isDomainBetween_self_iff.mpr hP).1).domainGrading_add χ hD,
    neg_add_cancel_comm]

/-- **Changing the generator conjugates the gradings of a subgroup of the periodic domains.** For
a domain `D` from `x` to `y` and a subgroup `S` of the periodic domains, the grading of a domain
of `S` at `y` is that at `x` conjugated by `g'(D)`, so `P_S(y) = g'(D)⁻¹ P_S(x) g'(D)`. -/
theorem IsDomainBetween.periodicGradingsOf_eq (χ : Region → ℤ) {S : AddSubgroup (Region → ℤ)}
    {hS : S ≤ H.periodicDomains} (hD : H.IsDomainBetween x y D) :
    H.periodicGradingsOf χ S hS y =
      MulAut.conj (H.domainGrading χ x y D)⁻¹ • H.periodicGradingsOf χ S hS x := by
  ext a
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
    MulAut.conj_apply, mem_periodicGradingsOf_iff, mem_periodicGradingsOf_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, hP, by rw [hD.domainGrading_eq_inv_mul_mul χ (hS hP)]; group⟩
  · rintro ⟨P, hP, h⟩
    exact ⟨P, hP, by rw [hD.domainGrading_eq_inv_mul_mul χ (hS hP), h]; group⟩

/-- **Changing the generator conjugates the periodic gradings.** For a domain `D` from `x` to
`y`, the grading of a periodic domain at `y` is that at `x` conjugated by `g'(D)`, so
`P(y) = g'(D)⁻¹ P(x) g'(D)`. -/
theorem IsDomainBetween.periodicGradings_eq (χ : Region → ℤ) (hD : H.IsDomainBetween x y D) :
    H.periodicGradings χ y = MulAut.conj (H.domainGrading χ x y D)⁻¹ • H.periodicGradings χ x :=
  hD.periodicGradingsOf_eq χ

/-- Two domains `D` and `D'` from `x` to `y` whose difference lies in a subgroup `S` of the
periodic domains have gradings in the same right coset of `P_S(x)`. -/
theorem IsDomainBetween.rightRel_periodicGradingsOf_domainGrading (χ : Region → ℤ)
    {S : AddSubgroup (Region → ℤ)} {hS : S ≤ H.periodicDomains} {D' : Region → ℤ}
    (hD : H.IsDomainBetween x y D) (hP : D' - D ∈ S) :
    QuotientGroup.rightRel (H.periodicGradingsOf χ S hS x) (H.domainGrading χ x y D)
      (H.domainGrading χ x y D') := by
  rw [QuotientGroup.rightRel_apply, mem_periodicGradingsOf_iff]
  refine ⟨D' - D, hP, ?_⟩
  rw [eq_mul_inv_iff_mul_eq, ← ((isDomainBetween_self_iff.mpr (hS hP)).1.domainGrading_add χ hD),
    sub_add_cancel]

/-- **The relative grading is well defined.** Two domains from `x₀` to `x` with the same
basepoint multiplicity have gradings in the same right coset of the periodic gradings `P(x₀)`, so
the coset `P(x₀) g'(D)` does not depend on the domain `D` from `x₀` to `x` of a fixed basepoint
multiplicity. -/
theorem IsDomainBetween.rightRel_domainGrading (χ : Region → ℤ) {D' : Region → ℤ}
    (hD : H.IsDomainBetween x y D) (hD' : H.IsDomainBetween x y D')
    (h₀ : D' (H.borderRegion 0) = D (H.borderRegion 0)) :
    QuotientGroup.rightRel (H.periodicGradings χ x) (H.domainGrading χ x y D)
      (H.domainGrading χ x y D') :=
  hD.rightRel_periodicGradingsOf_domainGrading χ (hD.sub_mem_periodicDomains_iff.mpr ⟨hD', h₀⟩)

end Grading

/-! ### Membership in `G'(n)`

Write `N(p) = 4 n_p(D)` for the corner sum of `D` at the intersection point `p`, `A(p)` and `B(p)`
for the coefficients of `∂D ∩ α` and `∂D ∩ β` on the segments starting at `p`, `δ = ∂^∂ D` for the
border class and `M(i) = 2 m_D(i)` for the sum of the multiplicities beside the boundary point `i`.
For a domain `D` from `x` to `y`, four times `-e(D) - n_x(D) - n_y(D) - ∑ᵢ δ(i) ^ 2 / 4` is, up to a
multiple of four, `∑ₚ wₚ N(p) + ∑ᵢ M(i) - ∑ᵢ δ(i) ^ 2`, with weights `wₚ = 1` outside `x` and `y`,
`-1` at their common points and `0` where they differ. As for closed diagrams,
`N(p) ≡ 2 (A(p) + B(p))` modulo four where `wₚ ≠ 0`. Summation by parts along the curves, which
gives the evenness of `∑ₚ wₚ (A(p) + B(p))` in a closed diagram, here leaves contributions at the
ends of the `α`-arcs. Modulo four they cancel `∑ᵢ M(i) - ∑ᵢ δ(i) ^ 2`, because `δ` has total sum
zero. -/

section GPrime

variable [Fintype Point]

/-- Summing the multiplicities at the corners at all the intersection points, read along `α` and
along `β`: twice the sums of the multiplicities on the two sides of the `α`-segments and of the
`β`-segments starting at intersection points differ by the multiplicities at the ends of the
arcs. -/
private theorem two_mul_sum_alphaSides_add_sum_arcEnd [Fintype Arc] (D : Region → ℤ) :
    2 * ∑ p, (D (H.alphaLeft (.inl p)) + D (H.alphaRight (.inl p))) +
        ∑ a, (D (H.borderRegion (H.arcEnd (.inl a)).castSucc) +
          D (H.borderRegion (H.arcEnd (.inl a)).succ)) =
      2 * ∑ p, (D (H.betaLeft p) + D (H.betaRight p)) +
        ∑ a, (D (H.borderRegion (H.arcEnd (.inr a)).castSucc) +
          D (H.borderRegion (H.arcEnd (.inr a)).succ)) := by
  have h := sum_congr rfl fun p (_ : p ∈ univ) => (H.crossingCompatible p).corner_sum_eq D
  have hα := Equiv.sum_comp H.alphaNext.symm fun v => D (H.alphaLeft v) + D (H.alphaRight v)
  have hβ := Equiv.sum_comp H.betaNext.symm fun p => D (H.betaLeft p) + D (H.betaRight p)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hα
  simp only [H.alphaLeft_inr, H.alphaRight_inr, H.alphaLeft_symm_inr, H.alphaRight_symm_inr]
    at hα
  simp only [sum_add_distrib] at h hα hβ ⊢
  linarith

omit [Fintype Point] in
/-- The multiplicities beside the terminal ends of the arcs and the squares of the border class at
their initial ends have sums of the same parity: modulo two, each is the sum of the border class
over the ends of one kind, and the border class has total sum zero. -/
private theorem even_sum_arcEnd_inr_sub_sq [Fintype Arc] (D : Region → ℤ) :
    Even (∑ a, (D (H.borderRegion (H.arcEnd (.inr a)).castSucc) +
      D (H.borderRegion (H.arcEnd (.inr a)).succ) - H.borderClass D (H.arcEnd (.inl a)) ^ 2)) := by
  have hδ := H.sum_borderClass D
  rw [← H.arcEnd.sum_comp fun i => H.borderClass D i, Fintype.sum_sum_type] at hδ
  choose u hu using fun a : Arc => Int.even_mul_pred_self (H.borderClass D (H.arcEnd (.inl a)))
  have h : ∑ a, (D (H.borderRegion (H.arcEnd (.inr a)).castSucc) +
        D (H.borderRegion (H.arcEnd (.inr a)).succ) - H.borderClass D (H.arcEnd (.inl a)) ^ 2) =
      (∑ a, H.borderClass D (H.arcEnd (.inl a)) + ∑ a, H.borderClass D (H.arcEnd (.inr a))) +
        2 * ∑ a, (D (H.borderRegion (H.arcEnd (.inr a)).succ) -
          H.borderClass D (H.arcEnd (.inl a)) - u a) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have hua := hu a
    simp only [borderClass_apply] at hua ⊢
    linear_combination -hua
  rw [h, hδ, zero_add]
  exact even_two_mul _

variable {H} {x y : H.Generator} {D : Region → ℤ}

/-- For a domain `D` from `x` to `y` and the weights `wₚ`, the weighted sum of four times the point
measures of `D` is twice the weighted sum of the coefficients of `∂D ∩ α` and `∂D ∩ β`, modulo
four. -/
private theorem IsDomainBetween.four_dvd_sum_sub (hD : H.IsDomainBetween x y D) :
    (4 : ℤ) ∣ ∑ p, (1 - H.generatorChain x p - H.generatorChain y p) *
        (D (H.alphaLeft (H.alphaNext.symm (.inl p))) +
          D (H.alphaRight (H.alphaNext.symm (.inl p))) + D (H.alphaLeft (.inl p)) +
            D (H.alphaRight (.inl p))) -
      2 * ∑ p, (1 - H.generatorChain x p - H.generatorChain y p) *
        (H.alphaBoundary D (.inl p) + H.betaBoundary D p) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun p _ => ?_
  have hc := (isDomainBetween_iff.mp hD).1 p
  simp only [alphaArcBoundary_apply, alphaBoundary_apply] at hc
  simp only [alphaBoundary_apply, betaBoundary_apply]
  exact (H.crossingCompatible p).four_dvd_mul_cornerSum_sub D
    (H.generatorChain_eq_zero_or_eq_one x p) (H.generatorChain_eq_zero_or_eq_one y p) hc

/-- **Summation by parts along the `α`-curves of a bordered diagram.** For a domain `D` from `x`
to `y`, the boundary of `∂D ∩ α` is `y - x` at the intersection points and minus the border class
at the two ends of an arc at its boundary node, so twice the pairing of `y - x` with `∂D ∩ α` is
`-∑ₚ (y - x)(p) ^ 2` corrected by the squares of the border class at the ends of the arcs. -/
private theorem IsDomainBetween.two_mul_sum_mul_alphaBoundary [Fintype Arc]
    (hD : H.IsDomainBetween x y D) :
    2 * ∑ q, (H.generatorChain y q - H.generatorChain x q) * H.alphaBoundary D (.inl q) =
      -∑ q, (H.generatorChain y q - H.generatorChain x q) ^ 2 +
        ∑ a, (H.borderClass D (H.arcEnd (.inl a)) ^ 2 -
          H.borderClass D (H.arcEnd (.inr a)) ^ 2) := by
  have hq (q : Point) :
      H.alphaBoundary D (H.alphaNext.symm (.inl q)) - H.alphaBoundary D (.inl q) =
        H.generatorChain y q - H.generatorChain x q := by
    rw [← (isDomainBetween_iff.mp hD).1 q, alphaArcBoundary_apply]
  have hi (a : Arc) : H.alphaBoundary D (.inr a) = H.borderClass D (H.arcEnd (.inl a)) :=
    (H.borderClass_arcEnd_inl D a).symm
  have hj (a : Arc) : H.alphaBoundary D (H.alphaNext.symm (.inr a)) =
      -H.borderClass D (H.arcEnd (.inr a)) := by
    rw [borderClass_arcEnd_inr, neg_neg]
  have h := H.alphaNext.two_mul_sum_comp_symm_sub_mul_self (H.alphaBoundary D)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [hq, hi, hj] at h
  -- At the boundary node of the arc `a` with ends `i` and `j`, the summand is
  -- `-(δ(j) + δ(i)) δ(i)` and its square `(δ(j) + δ(i)) ^ 2`.
  have harc : ∑ a, (H.borderClass D (H.arcEnd (.inl a)) ^ 2 -
        H.borderClass D (H.arcEnd (.inr a)) ^ 2) +
      ∑ a, (-H.borderClass D (H.arcEnd (.inr a)) - H.borderClass D (H.arcEnd (.inl a))) ^ 2 +
      2 * ∑ a, (-H.borderClass D (H.arcEnd (.inr a)) - H.borderClass D (H.arcEnd (.inl a))) *
        H.borderClass D (H.arcEnd (.inl a)) = 0 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_eq_zero fun a _ => by ring
  linear_combination h - harc

/-- **Summation by parts along the `β`-circles.** For a domain `D` from `x` to `y`, the boundary
of `∂D ∩ β` is `x - y`, so twice the pairing of `y - x` with `∂D ∩ β` is `∑ₚ (y - x)(p) ^ 2`. -/
private theorem IsDomainBetween.two_mul_sum_mul_betaBoundary (hD : H.IsDomainBetween x y D) :
    2 * ∑ q, (H.generatorChain y q - H.generatorChain x q) * H.betaBoundary D q =
      ∑ q, (H.generatorChain y q - H.generatorChain x q) ^ 2 := by
  have hq (q : Point) : H.betaBoundary D (H.betaNext.symm q) - H.betaBoundary D q =
      -(H.generatorChain y q - H.generatorChain x q) := by
    rw [← betaArcBoundary_apply, (isDomainBetween_iff.mp hD).2]
    simp
  have h := H.betaNext.two_mul_sum_comp_symm_sub_mul_self (H.betaBoundary D)
  simpa only [hq, neg_mul, sum_neg_distrib, neg_sq, mul_neg, neg_inj] using h

/-- For a domain `D` from `x` to `y`, twice the weighted sum of the coefficients of `∂D ∩ α` and
`∂D ∩ β`, plus twice the multiplicities at the boundary points, is congruent modulo four to the sum
of the squares of the coefficients of the border class. -/
private theorem IsDomainBetween.four_dvd_two_mul_sum_add_sum_sub (hD : H.IsDomainBetween x y D) :
    (4 : ℤ) ∣ 2 * ∑ p, (1 - H.generatorChain x p - H.generatorChain y p) *
        (H.alphaBoundary D (.inl p) + H.betaBoundary D p) +
      ∑ i : Fin n, (D (H.borderRegion i.castSucc) + D (H.borderRegion i.succ)) -
        ∑ i, H.borderClass D i ^ 2 := by
  have := H.finite_arc
  have := Fintype.ofFinite Arc
  have hA := hD.two_mul_sum_mul_alphaBoundary
  have hB := hD.two_mul_sum_mul_betaBoundary
  -- `∑ₚ (y - x)(p) ^ 2 ≡ ∑ₚ (y - x)(p) = 0` modulo two, the total of `∂(∂D ∩ β)` being zero.
  have hsum : ∑ q, (H.generatorChain y q - H.generatorChain x q) = 0 := by
    have h := H.betaNext.sum_comp_symm_sub_eq_zero (H.betaBoundary D)
    rw [sum_congr rfl fun q _ => (betaArcBoundary_apply _ _ _).symm.trans
      (congrFun (isDomainBetween_iff.mp hD).2 q)] at h
    simp only [Pi.sub_apply, sum_sub_distrib] at h ⊢
    linarith
  obtain ⟨s, hs⟩ := (Int.even_sum_sq_iff univ fun p =>
    H.generatorChain y p - H.generatorChain x p).2 (by simp [hsum])
  obtain ⟨t, ht⟩ := H.even_sum_arcEnd_inr_sub_sq D
  -- The corner sums along `α` and along `β`, and the sums over the boundary points split over the
  -- two ends of the arcs.
  have hcorner := H.two_mul_sum_alphaSides_add_sum_arcEnd D
  rw [← H.arcEnd.sum_comp fun i => D (H.borderRegion i.castSucc) + D (H.borderRegion i.succ),
    ← H.arcEnd.sum_comp fun i => H.borderClass D i ^ 2, Fintype.sum_sum_type, Fintype.sum_sum_type]
  -- The weighted sum, expanded as for closed diagrams.
  have e : ∑ p, (1 - H.generatorChain x p - H.generatorChain y p) *
        (H.alphaBoundary D (.inl p) + H.betaBoundary D p) =
      ∑ p, (D (H.alphaLeft (.inl p)) + D (H.alphaRight (.inl p))) +
        ∑ p, (D (H.betaLeft p) + D (H.betaRight p)) -
          2 * ∑ p, (D (H.alphaRight (.inl p)) + D (H.betaRight p)) -
        ∑ p, (H.generatorChain y p - H.generatorChain x p) * H.alphaBoundary D (.inl p) +
        ∑ p, (H.generatorChain y p - H.generatorChain x p) * H.betaBoundary D p -
          2 * ∑ p, (H.generatorChain x p * H.alphaBoundary D (.inl p) +
            H.generatorChain y p * H.betaBoundary D p) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [alphaBoundary_apply, betaBoundary_apply]
    ring
  simp only [sum_sub_distrib] at ht hA
  refine ⟨∑ p, (D (H.betaLeft p) + D (H.betaRight p)) -
      ∑ p, (D (H.alphaRight (.inl p)) + D (H.betaRight p)) -
      ∑ p, (H.generatorChain x p * H.alphaBoundary D (.inl p) +
        H.generatorChain y p * H.betaBoundary D p) + s + t, ?_⟩
  linear_combination 2 * e + hcorner - hA + hB + 2 * hs + 2 * ht

variable [DecidableEq Region] [Fintype Region]

/-- **The grading of a domain lies in `G'(n)`.** For a domain `D` from `x` to `y`, the grading
`g'(D) = (-e(D) - n_x(D) - n_y(D), ∂^∂ D)` lies in the subgroup `G'(n)` of the grading group of the
strands algebra: its Maslov component is congruent modulo one to a quarter of the number of
points at which `∂^∂ D` is odd. In a closed diagram the corresponding statement is the integrality
of the Maslov index. -/
theorem IsDomainBetween.domainGrading_mem_gPrime (χ : Region → ℤ) (hD : H.IsDomainBetween x y D) :
    H.domainGrading χ x y D ∈ StrandGradingGroup.gPrime := by
  refine StrandGradingGroup.mem_gPrime_iff_sum_sq.2 ⟨?_, by simpa using H.sum_borderClass D⟩
  obtain ⟨k, hk⟩ := dvd_add hD.four_dvd_sum_sub hD.four_dvd_two_mul_sum_add_sum_sub
  refine ⟨-∑ r, χ r * D r + k, ?_⟩
  rw [domainGrading_maslov, domainGrading_boundary, eulerMeasure_eq_sub_sum_pointMeasure,
    generatorPointMeasure_eq_sum_generatorChain, generatorPointMeasure_eq_sum_generatorChain]
  have h := congrArg (fun m : ℤ => (m : ℚ) / 4) hk
  simp only [pointMeasure_apply, borderPointMultiplicity_apply]
  push_cast [sub_mul, one_mul, sub_div, add_div, sum_sub_distrib, sum_add_distrib, sum_div,
    mul_div_assoc] at h ⊢
  simp only [div_div, show (2 : ℚ) * 2 = 4 by norm_num] at ⊢
  linarith

/-- **The periodic gradings lie in `G'(n)`.** The gradings `P(x)` of the periodic domains at a
generator `x` form a subgroup of `G'(n)`. -/
theorem periodicGradings_le_gPrime (χ : Region → ℤ) (x : H.Generator) :
    H.periodicGradings χ x ≤ StrandGradingGroup.gPrime := by
  rintro _ ⟨P, rfl⟩
  exact (isDomainBetween_self_iff.mpr P.toAdd.property).1.domainGrading_mem_gPrime χ

end GPrime

end BorderedHeegaardRegionSystem

end TauCeti
