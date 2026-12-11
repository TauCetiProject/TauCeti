/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.MinimalVectors
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.NormEightVectors
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Arf

/-!
# The order of the Conway groups

The isometry group `Co₀` of the Leech lattice `Λ` has order

`8315553613086720000 = 2²² · 3⁹ · 5⁴ · 7² · 11 · 13 · 23`,

and its quotient `Co₁` by negation has half that order, `4157776806543360000`. This file proves
both, and the order `42305421312000` of the stabilizer in `Co₁` of an antipodal pair of minimal
vectors, which is classically the second Conway group `Co₂`.

The monomial subgroup `2¹² : M₂₄`, of order `1002795171840`, is the stabilizer of the frame class
of `Λ / 2Λ`, so the order of `Co₀` is `1002795171840` times the length of the orbit of that class
(`TauCeti.Sporadic.Co0.natCard_eq_mul_ncard_orbit_leechFrameClass`). Because `Co₀` is transitive
on the vectors of norm `8`, the orbit consists of all the classes represented by such vectors
(`TauCeti.Sporadic.Co1.orbit_leechFrameClass`), and there are exactly `8292375` of them
(`TauCeti.ncard_normClassesModTwo_eight_leechLattice`). Hence

`|Co₀| = 1002795171840 · 8292375 = 8315553613086720000`.

The group `Co₁` is transitive on the `98280` antipodal pairs of minimal vectors, equivalently on
the `98280` classes of type 2 of `Λ / 2Λ`, so the stabilizer of a pair, or of a class of type 2,
has order `4157776806543360000 / 98280 = 42305421312000`.

## Main results

* `TauCeti.Sporadic.Co1.ncard_orbit_leechFrameClass` and
  `TauCeti.Sporadic.Co0.index_monomialSubgroup`: the orbit of the frame class has `8292375`
  elements, so the monomial subgroup has index `8292375` in `Co₀`.
* `TauCeti.Sporadic.Co0.natCard`: `Co₀` has `8315553613086720000` elements.
* `TauCeti.Sporadic.Co1.natCard`: `Co₁` has `4157776806543360000` elements.
* `TauCeti.Sporadic.Co1.natCard_stabilizer_antipodalPairs` and
  `TauCeti.Sporadic.Co1.natCard_stabilizer_of_mem_normClassesModTwo_four`: the stabilizer in `Co₁`
  of an antipodal pair of minimal vectors, or of a class of type 2 of `Λ / 2Λ`, has
  `42305421312000` elements.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.3
  (Theorems 27 and 28), for the transitivity and the classes of `Λ / 2Λ`.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice MulAction

/-- The orbit of the frame class of `Λ / 2Λ` under `Co₁` has `8292375` elements: it consists of
all the classes represented by vectors of norm `8`. -/
theorem Co1.ncard_orbit_leechFrameClass : (orbit Co1 leechFrameClass).ncard = 8292375 := by
  rw [Co1.orbit_leechFrameClass, ncard_normClassesModTwo_eight_leechLattice]

namespace Co0

/-- The monomial subgroup `2¹² : M₂₄` has index `8292375 = 3⁶ · 5³ · 7 · 13` in `Co₀`. -/
theorem index_monomialSubgroup : monomialSubgroup.index = 8292375 :=
  index_monomialSubgroup_eq_ncard_orbit_leechFrameClass.trans Co1.ncard_orbit_leechFrameClass

/-- **The order of `Co₀`.** The isometry group of the Leech lattice has
`8315553613086720000 = 2²² · 3⁹ · 5⁴ · 7² · 11 · 13 · 23` elements: the monomial subgroup
`2¹² : M₂₄`, of order `1002795171840`, is the stabilizer of the frame class of `Λ / 2Λ`, whose
orbit has `8292375` elements. -/
theorem natCard : Nat.card Co0 = 8315553613086720000 := by
  rw [natCard_eq_mul_ncard_orbit_leechFrameClass, Co1.ncard_orbit_leechFrameClass]

end Co0

namespace Co1

/-- **The order of `Co₁`.** The quotient of the isometry group of the Leech lattice by negation
has `4157776806543360000 = 2²¹ · 3⁹ · 5⁴ · 7² · 11 · 13 · 23` elements, half as many as that
group. -/
theorem natCard : Nat.card Co1 = 4157776806543360000 := by
  have h : 2 * Nat.card Co1 = Nat.card Co0 :=
    Isometry.two_mul_natCard_quotient_zpowers_neg leechLattice
  have h' := Co0.natCard
  omega

/-- **The stabilizer of a minimal pair in `Co₁` has order `42305421312000`**, which is
`2¹⁸ · 3⁶ · 5³ · 7 · 11 · 23`, the order of the second Conway group `Co₂`: the group `Co₁` is
transitive on the `98280` antipodal pairs of minimal vectors of the Leech lattice. -/
theorem natCard_stabilizer_antipodalPairs (p : leechLattice.antipodalPairs 4) :
    Nat.card (stabilizer Co1 p) = 42305421312000 := by
  have h := natCard_eq_mul_natCard_stabilizer_antipodalPairs p
  rw [natCard] at h
  omega

/-- **The stabilizer of a class of type 2 of `Λ / 2Λ` in `Co₁` has order `42305421312000`**, the
order of the second Conway group `Co₂`: the group `Co₁` is transitive on the `98280` classes of
the minimal vectors of the Leech lattice. -/
theorem natCard_stabilizer_of_mem_normClassesModTwo_four
    {c : QuotSMulTop (2 : ℤ) leechLattice} (hc : c ∈ leechLattice.normClassesModTwo 4) :
    Nat.card (stabilizer Co1 c) = 42305421312000 := by
  have h := (stabilizer Co1 c).index_mul_card
  rw [index_stabilizer_of_mem_normClassesModTwo_four hc, natCard] at h
  omega

end Co1

end TauCeti.Sporadic
