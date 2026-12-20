/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Matched
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.OneStrand

/-!
# The grading of the summands of the algebra of a matching

The strands algebra `A(n)` is graded by the grading group `StrandGradingGroup α` through the
gradings of its strand diagrams (`TauCeti.StrandsAlgebra.gradedPart`). This group is the ambient
extension containing the group `G'(n)` of Lipshitz, Ozsváth and Thurston as its subgroup
`TauCeti.StrandGradingGroup.gPrime`, and the grading of every strand diagram lies in `G'(n)`
(`TauCeti.StrandDiagram.grading_mem_gPrime`). The summand `A(M, k)` of the algebra of a matching
`M` with `k` strands (`TauCeti.StrandsAlgebra.matchedSummand`), which is the summand `A(Z, k - g)`
of the algebra of a pointed matched circle of genus `g`, inherits this grading: its part of
grading `g` (`TauCeti.StrandsAlgebra.matchedSummandGradedPart`) consists of the elements whose
image in the strands algebra has grading `g`. These are the graded parts over which modules and
type `D` structures over `A(M, k)` are graded by `StrandGradingGroup α`-sets. Products multiply
gradings, the differential has degree `λ⁻¹`, and the idempotents have grading `1`.

On the summand with one strand, which has the basis of the idempotents `I({p})` of the matched
pairs and the chords `ρ_uv`, the grading of the chord `ρ_uv` is the grading of the single strand
from `u` to `v` (`TauCeti.StrandsAlgebra.oneStrandChord_mem_matchedSummandGradedPart`), and the
coordinates of a homogeneous element see the grading: the coordinate of a chord vanishes on the
elements of any other grading, and so do the coordinates of the idempotents on the elements of
grading other than `1`
(`TauCeti.StrandsAlgebra.oneStrandChordCoord_eq_zero_of_mem_matchedSummandGradedPart`,
`TauCeti.StrandsAlgebra.oneStrandIdemCoord_eq_zero_of_mem_matchedSummandGradedPart`). This is
what grading a module whose operations read the coordinates of their inputs needs. In particular,
a homogeneous element of a grading `g ≠ 1` which only one chord has is a multiple of that chord
(`TauCeti.StrandsAlgebra.mem_span_singleton_oneStrandChord_of_mem_matchedSummandGradedPart`).

## Main definitions

* `TauCeti.StrandsAlgebra.matchedSummandGradedPart`: the part of grading `g` of the summand of the
  algebra of a matching with `k` strands.

## Main results

* `TauCeti.StrandsAlgebra.mul_mem_matchedSummandGradedPart`,
  `TauCeti.StrandsAlgebra.matchedSummandDifferential_mem_matchedSummandGradedPart`: products
  multiply gradings, and the differential has degree `λ⁻¹`.
* `TauCeti.StrandsAlgebra.oneStrandChord_mem_matchedSummandGradedPart`,
  `TauCeti.StrandsAlgebra.oneStrandIdem_mem_matchedSummandGradedPart`: the gradings of the
  chords and of the idempotents.
* `TauCeti.StrandsAlgebra.oneStrandChordCoord_eq_zero_of_mem_matchedSummandGradedPart`,
  `TauCeti.StrandsAlgebra.oneStrandIdemCoord_eq_zero_of_mem_matchedSummandGradedPart`: the
  coordinates of homogeneous elements.
* `TauCeti.StrandsAlgebra.mem_span_singleton_oneStrandChord_of_mem_matchedSummandGradedPart`: a
  homogeneous element of a grading which only one chord has is a multiple of it.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.3 (the
  grading of the strands algebra by `G'(n)`, inherited by the algebra of a pointed matched
  circle).
-/

public section

noncomputable section

namespace TauCeti

namespace StrandsAlgebra

open StrandDiagram StrandGradingGroup

variable {R α β : Type*} [CommSemiring R] [LinearOrder α] [Fintype α] (M : α → β)

/-! ### The graded parts of a summand -/

section Summand

variable {k : ℕ}

variable (R) in
/-- The part of grading `g` of the summand of the algebra of the matching `M` with `k` strands:
its elements whose image in the strands algebra has grading `g`. -/
def matchedSummandGradedPart (k : ℕ) (g : StrandGradingGroup α) :
    Submodule R (matchedSummand R M k) :=
  (gradedPart R g).comap (matchedSummand R M k).toSubmodule.subtype

variable {M}

@[simp]
theorem mem_matchedSummandGradedPart {g : StrandGradingGroup α} {x : matchedSummand R M k} :
    x ∈ matchedSummandGradedPart R M k g ↔ (x : StrandsAlgebra R α) ∈ gradedPart R g :=
  Iff.rfl

/-- **The summand is graded**: the product of elements of gradings `g` and `h` has grading
`g * h`. -/
theorem mul_mem_matchedSummandGradedPart {g h : StrandGradingGroup α}
    {x y : matchedSummand R M k} (hx : x ∈ matchedSummandGradedPart R M k g)
    (hy : y ∈ matchedSummandGradedPart R M k h) : x * y ∈ matchedSummandGradedPart R M k (g * h) :=
  mul_mem_gradedPart hx hy

/-- **The differential has degree `λ⁻¹`** on the summand. -/
theorem matchedSummandDifferential_mem_matchedSummandGradedPart {g : StrandGradingGroup α}
    {x : matchedSummand R M k} (hx : x ∈ matchedSummandGradedPart R M k g) :
    matchedSummandDifferential R M k x ∈ matchedSummandGradedPart R M k (lambda⁻¹ * g) := by
  rw [mem_matchedSummandGradedPart, coe_matchedSummandDifferential]
  exact differential_mem_gradedPart hx

end Summand

/-! ### The summand with one strand -/

section OneStrand

/-- The chord from `u` to `v` has the grading of the single strand from `u` to `v`. -/
theorem oneStrandChord_mem_matchedSummandGradedPart {u v : α} (h : u < v) :
    oneStrandChord R M h ∈ matchedSummandGradedPart R M 1 (single u v h.le).grading := by
  rw [mem_matchedSummandGradedPart, coe_oneStrandChord]
  exact of_mem_gradedPart _

variable {M} in
/-- **The coordinate of a chord sees the grading**: it vanishes on the elements of any grading
other than that of the chord. -/
theorem oneStrandChordCoord_eq_zero_of_mem_matchedSummandGradedPart {g : StrandGradingGroup α}
    {x : matchedSummand R M 1} (hx : x ∈ matchedSummandGradedPart R M 1 g) {u v : α} (h : u < v)
    (hg : (single u v h.le).grading ≠ g) : oneStrandChordCoord R M h x = 0 := by
  rw [oneStrandChordCoord_apply]
  by_contra hne
  exact hg (mem_gradedPart.1 hx _ (Finsupp.mem_support_iff.2 hne))

variable [DecidableEq β]

/-- The idempotents `I({p})` have grading `1`. -/
theorem oneStrandIdem_mem_matchedSummandGradedPart (p : Set.range M) :
    oneStrandIdem R M p ∈ matchedSummandGradedPart R M 1 1 := by
  rw [mem_matchedSummandGradedPart, coe_oneStrandIdem]
  exact matchedIdem_mem_gradedPart _

variable {M}

/-- **The coordinates of the idempotents see the grading**: they vanish on the elements of
grading other than `1`. -/
theorem oneStrandIdemCoord_eq_zero_of_mem_matchedSummandGradedPart {g : StrandGradingGroup α}
    {x : matchedSummand R M 1} (hx : x ∈ matchedSummandGradedPart R M 1 g) (hg : g ≠ 1)
    (p : Set.range M) : oneStrandIdemCoord R M p x = 0 := by
  obtain ⟨a, ha⟩ := p.property
  rw [← basis_repr_apply_idOn_singleton M ha x]
  by_contra hne
  exact hg ((mem_gradedPart.1 hx _ (Finsupp.mem_support_iff.2 hne)).symm.trans (grading_idOn _))

omit [DecidableEq β] in
/-- **A homogeneous element of a grading carried by a single chord is a multiple of that chord.**
If `g ≠ 1` and the chord from `a` to `b` is the only chord of grading `g`, then every element of
the summand with one strand of grading `g` is a multiple of this chord: its coordinates on the
idempotents and on the other chords vanish. -/
theorem mem_span_singleton_oneStrandChord_of_mem_matchedSummandGradedPart
    {g : StrandGradingGroup α} {x : matchedSummand R M 1}
    (hx : x ∈ matchedSummandGradedPart R M 1 g) (hg : g ≠ 1) {a b : α} (hab : a < b)
    (hchord : ∀ u v (huv : u < v), (single u v huv.le).grading = g → u = a ∧ v = b) :
    x ∈ R ∙ oneStrandChord R M hab := by
  classical
  rw [← (oneStrandSummandBasis R M).sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rcases i with p | ⟨⟨u, v⟩, huv⟩
  · rw [← Module.Basis.coord_apply, ← oneStrandIdemCoord_eq_coord,
      oneStrandIdemCoord_eq_zero_of_mem_matchedSummandGradedPart hx hg p, zero_smul]
    exact zero_mem _
  · by_cases hug : (single u v huv.le).grading = g
    · obtain ⟨rfl, rfl⟩ := hchord u v huv hug
      rw [oneStrandSummandBasis_inr]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [← Module.Basis.coord_apply, ← oneStrandChordCoord_eq_coord,
        oneStrandChordCoord_eq_zero_of_mem_matchedSummandGradedPart hx huv hug, zero_smul]
      exact zero_mem _

end OneStrand

end StrandsAlgebra

end TauCeti
