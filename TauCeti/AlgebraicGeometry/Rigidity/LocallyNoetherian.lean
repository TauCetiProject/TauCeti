/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Commutativity of proper group schemes over a locally Noetherian base

By rigidity, a proper flat group scheme `G` over `S` with geometrically integral fibres is
commutative as soon as `G.hom_* 𝒪_G = 𝒪_S`
(`TauCeti.AlgebraicGeometry.isCommMonObj_of_isProper_of_flat`). Over a locally Noetherian base the
last condition is automatic, by cohomology and base change, so that `G` is commutative without
further hypotheses.

## Main results

* `TauCeti.AlgebraicGeometry.isCommMonObj_of_isProper_of_flat_of_isLocallyNoetherian`: a proper flat
  group scheme with geometrically integral fibres over a locally Noetherian scheme is commutative.

## References

* D. Mumford, *Abelian Varieties*, §4, and D. Mumford, J. Fogarty and F. Kirwan, *Geometric
  Invariant Theory*, Chapter 6, §1, for the commutativity of abelian schemes.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- **Abelian schemes over a locally Noetherian base are commutative.** Every proper flat group
scheme with geometrically integral fibres over a locally Noetherian scheme is commutative. -/
theorem isCommMonObj_of_isProper_of_flat_of_isLocallyNoetherian {S : Scheme.{u}}
    [IsLocallyNoetherian S] (G : Over S) [GrpObj G] [IsProper G.hom] [Flat G.hom]
    [GeometricallyIntegral G.hom] : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_flat G fun V ↦
    Scheme.Hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected G.hom V

end TauCeti.AlgebraicGeometry
