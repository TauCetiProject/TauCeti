/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Smooth connected unipotent normal subgroups

A unipotent radical candidate `I` in the coordinate algebra of an affine group `G` of finite type
cuts out a smooth connected unipotent normal subgroup `N`
(`TauCeti.HopfIdeal.IsUnipotentRadicalCandidate`). This file records what these conditions say about
the coordinate algebra of `N`: it is smooth and reduced, its spectrum is connected, every
representation of `N` has a nonzero fixed vector, and over a perfect field it is a domain.

## Main declarations

In the `TauCeti.HopfIdeal.IsUnipotentRadicalCandidate` namespace:

* `smooth`, `isReduced`, `connectedSpace` and `isDomain`: properties of the coordinate algebra.
* `unipotent`: the subgroup is unipotent in the comodule sense.
-/

public section

namespace TauCeti.HopfIdeal.IsUnipotentRadicalCandidate

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k G}

/-- The subgroup cut out by a unipotent radical candidate is smooth. -/
theorem smooth (hI : IsUnipotentRadicalCandidate G I) :
    Algebra.Smooth k (CommHopfAlgCat.quotient G.obj I) :=
  ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp hI.smoothUnipotent).1

/-- The subgroup cut out by a unipotent radical candidate is unipotent in the comodule sense. -/
theorem unipotent (hI : IsUnipotentRadicalCandidate G I) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj I) :=
  ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp hI.smoothUnipotent).2

/-- The subgroup cut out by a unipotent radical candidate is reduced. -/
theorem isReduced (hI : IsUnipotentRadicalCandidate G I) :
    IsReduced (CommHopfAlgCat.quotient G.obj I) :=
  have := hI.smooth
  isReduced_of_smooth k _

/-- The subgroup cut out by a unipotent radical candidate is connected. -/
theorem connectedSpace (hI : IsUnipotentRadicalCandidate G I) :
    ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient G.obj I)) :=
  hI.geometricallyConnected.connectedSpace

/-- Over a perfect field, the subgroup cut out by a unipotent radical candidate is integral. -/
theorem isDomain [PerfectField k] (hI : IsUnipotentRadicalCandidate G I) :
    IsDomain (CommHopfAlgCat.quotient G.obj I) :=
  have := hI.isReduced
  have := hI.connectedSpace
  have : Algebra.FiniteType k (CommHopfAlgCat.quotient G.obj I) :=
    (FiniteTypeCommHopfAlgCat.quotient G I).property
  CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k _

end TauCeti.HopfIdeal.IsUnipotentRadicalCandidate
