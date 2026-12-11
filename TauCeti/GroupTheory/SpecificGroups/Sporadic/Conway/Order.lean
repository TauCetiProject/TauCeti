/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Frame
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Arf

/-!
# An upper bound for the order of the Conway groups

The isometry group `Co₀` of the Leech lattice `Λ` has order

`8315553613086720000 = 2²² · 3⁹ · 5⁴ · 7² · 11 · 13 · 23`,

and its quotient `Co₁` by negation has half that order. This file proves the upper bounds.

The monomial subgroup `2¹² : M₂₄`, of order `1002795171840`, is the stabilizer of the frame class
of `Λ / 2Λ`, so the order of `Co₀` is `1002795171840` times the length of the orbit of that class
(`TauCeti.Sporadic.Co0.natCard_eq_mul_ncard_orbit_leechFrameClass`). The orbit consists of classes
represented by vectors of norm `8`. The quadratic form `B(x, x) / 2` modulo two vanishes at such
a class, at the zero class and at the `98280` classes of the minimal vectors, which are pairwise
distinct, and it has exactly `8390656` zeros because its Arf invariant is `0`. So there are
`8390656 - 1 - 98280 = 8292375` classes of vectors of norm `8`
(`TauCeti.ncard_normClassesModTwo_eight_leechLattice`), and

`|Co₀| ≤ 1002795171840 · 8292375 = 8315553613086720000`.

Equality holds exactly when the orbit of the frame class contains every class of vectors of norm
`8`, which is not proved here.

## Main results

* `TauCeti.Sporadic.Co1.ncard_orbit_leechFrameClass_le` and
  `TauCeti.Sporadic.Co0.index_monomialSubgroup_le`: the orbit of the frame class has at most
  `8292375` elements, so the monomial subgroup has index at most `8292375` in `Co₀`.
* `TauCeti.Sporadic.Co0.natCard_le`: `Co₀` has at most `8315553613086720000` elements.
* `TauCeti.Sporadic.Co1.natCard_le`: `Co₁` has at most `4157776806543360000` elements.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.3
  (Theorem 28), for the classes of `Λ / 2Λ`.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice

/-- The orbit of the frame class of `Λ / 2Λ` under `Co₁` has at most `8292375` elements: it
consists of classes represented by vectors of norm `8`. -/
theorem Co1.ncard_orbit_leechFrameClass_le :
    (MulAction.orbit Co1 leechFrameClass).ncard ≤ 8292375 :=
  (Set.ncard_le_ncard Co1.orbit_leechFrameClass_subset_normClassesModTwo (Set.toFinite _)).trans
    ncard_normClassesModTwo_eight_leechLattice.le

namespace Co0

/-- The monomial subgroup `2¹² : M₂₄` has index at most `8292375` in `Co₀`. -/
theorem index_monomialSubgroup_le : monomialSubgroup.index ≤ 8292375 :=
  index_monomialSubgroup.trans_le Co1.ncard_orbit_leechFrameClass_le

/-- **The order of `Co₀` is at most `8315553613086720000`.** The isometry group of the Leech
lattice has at most `1002795171840 · 8292375 = 2²² · 3⁹ · 5⁴ · 7² · 11 · 13 · 23` elements: the
monomial subgroup `2¹² : M₂₄` is the stabilizer of the frame class of `Λ / 2Λ`, whose orbit has at
most `8292375` elements. -/
theorem natCard_le : Nat.card Co0 ≤ 8315553613086720000 :=
  natCard_eq_mul_ncard_orbit_leechFrameClass.trans_le
    (Nat.mul_le_mul_left 1002795171840 Co1.ncard_orbit_leechFrameClass_le)

end Co0

/-- **The order of `Co₁` is at most `4157776806543360000`**, which is
`2²¹ · 3⁹ · 5⁴ · 7² · 11 · 13 · 23`: the quotient of the isometry group of the Leech lattice by
negation has half as many elements as that group. -/
theorem Co1.natCard_le : Nat.card Co1 ≤ 4157776806543360000 := by
  have h : 2 * Nat.card Co1 = Nat.card Co0 :=
    Isometry.two_mul_natCard_quotient_zpowers_neg leechLattice
  have h' := Co0.natCard_le
  omega

end TauCeti.Sporadic
