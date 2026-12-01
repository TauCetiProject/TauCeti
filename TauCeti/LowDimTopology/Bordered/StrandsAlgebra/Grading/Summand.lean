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

The strands algebra `A(n)` is graded by the group `G'(n)` through the gradings of its strand
diagrams (`TauCeti.StrandsAlgebra.gradedPart`), and the summand `A(M, k)` of the algebra of a
matching `M` with `k` strands (`TauCeti.StrandsAlgebra.matchedSummand`), which is the summand
`A(Z, k - g)` of the algebra of a pointed matched circle of genus `g`, inherits this grading: its
part of grading `g` (`TauCeti.StrandsAlgebra.matchedSummandGradedPart`) consists of the elements
whose image in the strands algebra has grading `g`. These are the graded parts over which modules
and type `D` structures over `A(M, k)` are graded by `G'(n)`-sets. Products multiply gradings, the
differential has degree `λ⁻¹`, and the idempotents have grading `1`.

On the summand with one strand, which has the basis of the idempotents `I({p})` of the matched
pairs and the chords `ρ_uv`, the grading of the chord `ρ_uv` is the grading of the single strand
from `u` to `v` (`TauCeti.StrandsAlgebra.oneStrandChord_mem_matchedSummandGradedPart`), and the
coordinates of a homogeneous element see the grading: the coordinate of a chord vanishes on the
elements of any other grading, and so do the coordinates of the idempotents on the elements of
grading other than `1`
(`TauCeti.StrandsAlgebra.oneStrandChordCoord_eq_zero_of_mem_matchedSummandGradedPart`,
`TauCeti.StrandsAlgebra.oneStrandIdemCoord_eq_zero_of_mem_matchedSummandGradedPart`). This is
what grading a module whose operations read the coordinates of their inputs needs.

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

/-- The coefficient of an element of the summand with one strand on the identity diagram of a
point `a` is its coordinate on the idempotent of the pair `p` of `a`. -/
theorem basis_repr_apply_idOn_singleton {a : α} {p : Set.range M} (hp : M a = p)
    (x : matchedSummand R M 1) :
    (basis R α).repr x (idOn {a}) = oneStrandIdemCoord R M p x := by
  -- The inclusion of the summand reads an element as itself.
  have hsub (y : matchedSummand R M 1) :
      (matchedSummand R M 1).toSubmodule.subtype y = (y : StrandsAlgebra R α) := rfl
  have := (oneStrandSummandBasis R M).ext (f₁ := ((basis R α).coord (idOn {a})).comp
      (matchedSummand R M 1).toSubmodule.subtype) (f₂ := oneStrandIdemCoord R M p)
    fun b ↦ by
      rcases b with q | ⟨⟨u, v⟩, huv⟩
      · simp [hsub, repr_matchedIdem_apply, Subtype.ext_iff, hp, eq_comm]
      · simp [hsub, basis_repr_of, (single_ne_idOn huv {a}).symm]
  exact LinearMap.congr_fun this x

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

end OneStrand

end StrandsAlgebra

end TauCeti
