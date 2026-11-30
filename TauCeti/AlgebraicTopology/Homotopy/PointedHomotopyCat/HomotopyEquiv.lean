/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.Basic
public import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.Topology.Homotopy.Extension.HomotopyEquivRel

/-!
# Pointed homotopy equivalences and isomorphisms in `PointedHomotopyCat`

Between spaces whose base points have the homotopy extension property, every base-point-preserving
homotopy equivalence upgrades to an isomorphism in `TauCeti.PointedHomotopyCat`
(`TauCeti.PointedHomotopyCat.isoOfHomotopyEquiv`), by
`TauCeti.HasHomotopyExtensionProperty.exists_basedInverse_homotopicRel`.

## Main definitions

* `TauCeti.PointedHomotopyCat.isoOfHomotopyEquiv`: a based homotopy equivalence between spaces
  whose base points have the homotopy extension property, as an isomorphism in
  `PointedHomotopyCat`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (Proposition 0.19).
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti

namespace PointedHomotopyCat

/-- **A based homotopy equivalence between well-pointed spaces is an isomorphism in
`PointedHomotopyCat`.** If both base points have the homotopy extension property and
`h : X.carrier ≃ₕ Y.carrier` preserves the base points, then `h` admits a based homotopy inverse
with both homotopies relative to the base points
(`HasHomotopyExtensionProperty.exists_basedInverse_homotopicRel`). -/
def isoOfHomotopyEquiv {X Y : BasedTopologicalSpace.{u}}
    (hX : HasHomotopyExtensionProperty ({X.basepoint} : Set X.carrier))
    (hY : HasHomotopyExtensionProperty ({Y.basepoint} : Set Y.carrier))
    (h : ContinuousMap.HomotopyEquiv X.carrier Y.carrier)
    (hh : h.toFun X.basepoint = Y.basepoint) :
    quotient.obj X ≅ quotient.obj Y :=
  let hg := hX.exists_basedInverse_homotopicRel hY h hh
  { hom := quotient.map ⟨h.toFun, hh⟩
    inv := quotient.map ⟨hg.choose, hg.choose_spec.1⟩
    hom_inv_id := (quotient_map_comp_eq_id_iff _ _).2 hg.choose_spec.2.1
    inv_hom_id := (quotient_map_comp_eq_id_iff _ _).2 hg.choose_spec.2.2 }

/-- The forward morphism of `PointedHomotopyCat.isoOfHomotopyEquiv` is the pointed homotopy class
of the given based homotopy equivalence. -/
@[simp]
theorem isoOfHomotopyEquiv_hom {X Y : BasedTopologicalSpace.{u}}
    (hX : HasHomotopyExtensionProperty ({X.basepoint} : Set X.carrier))
    (hY : HasHomotopyExtensionProperty ({Y.basepoint} : Set Y.carrier))
    (h : ContinuousMap.HomotopyEquiv X.carrier Y.carrier)
    (hh : h.toFun X.basepoint = Y.basepoint) :
    (isoOfHomotopyEquiv hX hY h hh).hom = quotient.map ⟨h.toFun, hh⟩ :=
  (rfl)

end PointedHomotopyCat

end TauCeti
