/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Torus.Over

/-!
# Cocharacters whose centralizer is a torus

Let `λ` be a cocharacter of an affine group `G` of finite type over an integral domain `R`, and
suppose that its centralizer `Z(λ)` is a torus over `R`, that is, smooth with geometric fibres that
are tori. This happens if `G` is reductive and `P(λ)` is a Borel subgroup over `R`. This file shows
that the groups of points of `Z(λ)` are then commutative.

## Main results

* `TauCeti.Cocharacter.isMulCommutative_levi`: the groups of points of `Z(λ)` are commutative.
-/

public section

universe u w

namespace TauCeti.Cocharacter

/-- If the centralizer `Z(λ)` of a cocharacter `λ` is a torus over an integral domain `R`, then its
groups of points are commutative. -/
theorem isMulCommutative_levi {R H : Type u} [CommRing R] [IsDomain R] [CommRing H]
    [HopfAlgebra R H] [Algebra.FiniteType R H] {l : H →ₐc[R] LaurentPolynomial R}
    (hT : torusCommHopfAlgPropertyOver R (.quotient (.of R H) (leviDefiningHopfIdeal l)))
    (A : Type w) [CommRing A] [Algebra R A] : IsMulCommutative (levi A l) := by
  have : Coalgebra.IsCocomm R (CommHopfAlgCat.quotient (.of R H) (leviDefiningHopfIdeal l)) :=
    hT.isCocomm
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (.of R A)]
  -- The instance is for points of the bundled algebra `.of R H`, with values in the bundled algebra
  -- `.of R A`. Instance search does not find it, since the group of `levi A l` is unbundled.
  exact CommHopfAlgCat.instIsMulCommutativeQuotientPointsSubgroup (.of R H)
    (leviDefiningHopfIdeal l) (CommAlgCat.of R A)

end TauCeti.Cocharacter
