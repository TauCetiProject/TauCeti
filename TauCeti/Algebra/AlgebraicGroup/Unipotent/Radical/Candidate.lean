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
the coordinate algebra of `N`: it is smooth, reduced and a domain, its spectrum is connected, and
every representation of `N` has a nonzero fixed vector. It also gives a criterion for a closed
subgroup of `G` to be a candidate in a larger closed subgroup.

## Main declarations

In the `TauCeti.HopfIdeal.IsUnipotentRadicalCandidate` namespace:

* `smooth`, `isReduced`, `connectedSpace` and `isDomain`: properties of the coordinate algebra.
* `unipotent`: the subgroup is unipotent in the comodule sense.
* `of_isNormal_map_mkQuotient`: a connected smooth unipotent subgroup of a closed subgroup of `G` is
  a candidate in that closed subgroup if it is normal in it.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal.IsUnipotentRadicalCandidate

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {I J : HopfIdeal k G}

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

/-- The subgroup cut out by a unipotent radical candidate is integral. -/
theorem isDomain (hI : IsUnipotentRadicalCandidate G I) :
    IsDomain (CommHopfAlgCat.quotient G.obj I) :=
  have := hI.isReduced
  have := hI.connectedSpace
  have : Algebra.FiniteType k (CommHopfAlgCat.quotient G.obj I) :=
    (FiniteTypeCommHopfAlgCat.quotient G I).property
  CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k _

/-- Let `I ≤ J` cut out closed subgroups `Spec (O(G) ⧸ J) ⊆ Spec (O(G) ⧸ I)` of `G`. If the
smaller one is geometrically connected and smooth unipotent, and normal in the larger one, then it
is a unipotent-radical candidate of the larger one. Normality in the ambient group is not
required. -/
theorem of_isNormal_map_mkQuotient (hIJ : I ≤ J)
    (h_normal : (J.map (CommHopfAlgCat.mkQuotient G.obj I).hom).IsNormal)
    (h_connected : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G J).obj)
    (h_smoothUnipotent : smoothUnipotentCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G J)) :
    IsUnipotentRadicalCandidate (FiniteTypeCommHopfAlgCat.quotient G I)
      (J.map (CommHopfAlgCat.mkQuotient G.obj I).hom) := by
  -- By the third isomorphism theorem, the image of `J` cuts the subgroup `Spec (O(G) ⧸ J)` out of
  -- `Spec (O(G) ⧸ I)`.
  let e := (CommHopfAlgCat.mkQuotient G.obj I).quotientIsoQuotientQuotient rfl hIJ
  exact .mk h_normal
    ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e h_connected)
    ((smoothUnipotentCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _ e)
      h_smoothUnipotent)

end TauCeti.HopfIdeal.IsUnipotentRadicalCandidate
