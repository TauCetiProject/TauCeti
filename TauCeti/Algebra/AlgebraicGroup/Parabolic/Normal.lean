/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Normal
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Constant
import TauCeti.Algebra.AlgebraicGroup.Parabolic.LinearlyReductive

/-!
# Normal subgroups containing a Borel subgroup

Let `G` be a reduced connected affine group of finite type over an algebraically closed field, and
let `N` be a normal closed subgroup that contains a Borel subgroup of `G`. Then `N = G`. Indeed the
quotient `G/N` is affine, represented by the spectrum of the algebra of `N`-invariant functions, and
these functions are constant because `N` contains a Borel subgroup. A normal subgroup with only
constant invariant functions is the whole group.

In Hopf coordinates the order is reversed: `I ≤ B` says that the subgroup cut out by `I` contains
the subgroup cut out by `B`, and `I = ⊥` says that it is the whole group.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isNormal`: a normal closed subgroup of a
  connected group that contains a Borel subgroup is the whole group.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced G]
  {I : HopfIdeal k G}

/-- **A normal closed subgroup of a connected group that contains a Borel subgroup is the whole
group.** Let `G` be a reduced connected affine group of finite type over an algebraically closed
field, and let `I` cut out a normal closed subgroup `N` that contains the Borel subgroup cut out by
`B`. Then `I = ⊥`, that is `N = G`. The subgroup `N` need not be reduced.

Connectedness is needed: the trivial subgroup of a nontrivial finite constant group is normal and is
a Borel subgroup. -/
theorem IsBorelOverAlgClosed.eq_bot_of_le_of_isNormal [ConnectedSpace (PrimeSpectrum G)]
    {B : HopfIdeal k G} (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B) (hI : I.IsNormal) :
    I = ⊥ := by
  have : IsIso (I.fppfHomogeneousQuotientToCoinvariantsPoints (H := G.obj)) :=
    IsNormal.isIso_fppfHomogeneousQuotientToCoinvariantsPoints (H := G.obj) hI
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  exact hI.eq_bot_of_coinvariants_eq_bot (IsNoetherian.noetherian _)
    (hB.coinvariants_eq_bot_of_le hIB)

end TauCeti.HopfIdeal
