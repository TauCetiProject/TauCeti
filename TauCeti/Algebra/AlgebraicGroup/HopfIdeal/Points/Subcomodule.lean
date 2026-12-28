/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation

/-!
# Points of a closed subgroup and its subrepresentations

Let `K` be the closed subgroup of an affine group `G` cut out by a Hopf ideal, and `N` a submodule
of a representation `V` of `G` that is stable under `K`. A point of `G` with values in `A` that lies
in `K` maps the image of `A ⊗ N → A ⊗ V` onto itself
(`TauCeti.Subcomodule.map_endOfPoint_baseChange_of_mem_quotientPointsSubgroup`). The map
`A ⊗ N → A ⊗ V` need not be injective.
-/

public section

open WithConv

namespace TauCeti.Subcomodule

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- For a submodule `N` of `V` stable under a closed subgroup, a point of that subgroup with values
in `A` maps the image of `A ⊗ N → A ⊗ V` onto itself. -/
theorem map_endOfPoint_baseChange_of_mem_quotientPointsSubgroup {I : HopfIdeal R H}
    {g : WithConv (H →ₐ[R] A)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of R H) I (.of R A)) :
    letI := Comodule.Corestrict (M := V) (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toCoalgHom
    ∀ N : Subcomodule R (CommHopfAlgCat.quotient (.of R H) I) V,
      (N.toSubmodule.baseChange A).map (Comodule.endOfPoint V g.ofConv) =
        N.toSubmodule.baseChange A := by
  intro N
  let _ := Comodule.Corestrict (M := V) (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toCoalgHom
  have h {g : WithConv (H →ₐ[R] A)}
      (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of R H) I (.of R A)) :
      Set.MapsTo (Comodule.endOfPoint V g.ofConv) (N.toSubmodule.baseChange A)
        (N.toSubmodule.baseChange A) := by
    obtain ⟨g, rfl⟩ := hg
    have h := N.endOfPoint_mapsTo_baseChange g.ofConv
    rwa [Comodule.endOfPoint_corestrict, ← ofConv_toConv (g.ofConv.comp _),
      ← CommHopfAlgCat.quotientPointsHom_apply] at h
  exact (Comodule.map_endOfPoint_eq_iff_mapsTo V g _).mpr ⟨h hg, h (inv_mem hg)⟩

end TauCeti.Subcomodule
