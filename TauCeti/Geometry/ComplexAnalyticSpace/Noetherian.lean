/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# The stalks of a complex analytic space are Noetherian

Near each of its points, a complex analytic space is isomorphic to a local model
`(V(J), (𝒪_U ⧸ J 𝒪_U)|_{V(J)})`, whose stalk at a point `z` is the quotient `𝒪_{U,z} ⧸ J_z` of the
ring of convergent power series in `n` variables
(`TauCeti.closedAnalyticSubspace.toOverStalkEquiv`). That ring is Noetherian
(`TauCeti.holomorphicStructureSheaf.stalkIsNoetherianRing`), hence so is every stalk of a complex
analytic space, nilpotents included.

By Krull's intersection theorem the stalks are then separated for the topology of their maximal
ideals, so a local homomorphism into a stalk is determined by its values modulo every power of the
maximal ideal.

## References

* Gerd Fischer, *Complex Analytic Geometry*, Lecture Notes in Mathematics 538, Springer, 1976,
  Chapter 0.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace TauCeti.ComplexAnalyticSpace

/-- **The stalks of a complex analytic space are Noetherian rings.** Each stalk is a quotient of
the Noetherian ring of convergent power series in finitely many variables. -/
instance isNoetherianRing_stalk (X : ComplexAnalyticSpace.{u}) (x : X.obj.left) :
    IsNoetherianRing (X.obj.left.presheaf.stalk x) := by
  obtain ⟨n, U, J, -, F, hF, ⟨z⟩, rfl⟩ :=
    (isComplexAnalyticSpace_iff_exists_isOpenImmersion X.obj).mp X.property x
  -- An open immersion is an isomorphism on stalks, and the stalk of the local model is a quotient
  -- of a ring of holomorphic germs.
  have := LocallyRingedSpace.IsOpenImmersion.stalk_iso F.left (ULift.up z)
  exact isNoetherianRing_of_ringEquiv _
    ((closedAnalyticSubspace.toOverStalkEquiv J z).symm.trans
      (asIso (F.left.stalkMap (ULift.up z))).commRingCatIsoToRingEquiv.symm)

end TauCeti.ComplexAnalyticSpace
