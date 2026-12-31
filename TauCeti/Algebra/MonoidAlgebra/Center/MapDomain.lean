/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Center
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The centre of a monoid algebra under a surjection of monoids

A surjective monoid homomorphism `f : G →* H` induces a surjection `R[G] → R[H]`, which carries
the centre of `R[G]` into the centre of `R[H]`. This file records the resulting homomorphism of
centres, `MonoidAlgebra.centerMapDomain`. For a normal subgroup `N` of a group `G` and
`f : G →* G ⧸ N` it carries the central idempotents of `R[G]` to those of `R[G ⧸ N]`. It is
functorial in `f` (`MonoidAlgebra.centerMapDomain_id`, `MonoidAlgebra.centerMapDomain_comp`) and
commutes with change of coefficients (`MonoidAlgebra.centerMapRingHom_centerMapDomain`).

It is not surjective in general: for `f : S₃ →* C₂` and `R = 𝔽₃` the generator `t` of `C₂` is not
in the image, since the class sum of the three transpositions maps to `3 t = 0`. It is surjective
when `f` is a homomorphism of groups whose kernel has order a unit of `R`
(`TauCeti.centerMapDomain_surjective_of_isUnit_natCard`).
-/

public section

namespace MonoidAlgebra

variable (R : Type*) {G H : Type*} [CommSemiring R] [Monoid G] [Monoid H]

/-- The algebra homomorphism `Z(R[G]) → Z(R[H])` induced by a surjective monoid homomorphism
`f : G →* H`. -/
noncomputable def centerMapDomain (f : G →* H) (hf : Function.Surjective f) :
    Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] Subalgebra.center R (MonoidAlgebra R H) :=
  ((mapDomainAlgHom R R f).comp (Subalgebra.center R (MonoidAlgebra R G)).val).codRestrict _
    fun x ↦ Subalgebra.map_center_le_center (mapDomainAlgHom_surjective hf)
      (Subalgebra.mem_map.mpr ⟨x, x.property, rfl⟩)

variable {R}

/-- `MonoidAlgebra.centerMapDomain` is `MonoidAlgebra.mapDomain` on underlying elements. -/
@[simp]
theorem coe_centerMapDomain (f : G →* H) (hf : Function.Surjective f)
    (x : Subalgebra.center R (MonoidAlgebra R G)) :
    (centerMapDomain R f hf x : MonoidAlgebra R H) = mapDomain f (x : MonoidAlgebra R G) :=
  (rfl)

/-- The identity of `G` induces the identity on the centre of `R[G]`. -/
@[simp]
theorem centerMapDomain_id (hf : Function.Surjective (MonoidHom.id G)) :
    centerMapDomain R (MonoidHom.id G) hf = AlgHom.id R _ :=
  AlgHom.ext fun _ ↦ Subtype.ext <| (coe_centerMapDomain ..).trans (mapDomain_id _)

/-- The map on centres induced by a composite is the composite of the maps on centres. -/
theorem centerMapDomain_comp {K : Type*} [Monoid K] (g : H →* K) (hg : Function.Surjective g)
    (f : G →* H) (hf : Function.Surjective f) :
    centerMapDomain R (g.comp f) (hg.comp hf) =
      (centerMapDomain R g hg).comp (centerMapDomain R f hf) :=
  AlgHom.ext fun _ ↦ Subtype.ext <| by simp [mapDomain_mapDomain]

/-- The maps on centres induced by a surjection of monoids and by a homomorphism of coefficient
rings commute. -/
theorem centerMapRingHom_centerMapDomain {S : Type*} [CommSemiring S] (φ : R →+* S) (f : G →* H)
    (hf : Function.Surjective f) (x : Subalgebra.center R (MonoidAlgebra R G)) :
    centerMapRingHom H φ (centerMapDomain R f hf x) =
      centerMapDomain S f hf (centerMapRingHom G φ x) :=
  Subtype.ext <| by
    rw [coe_centerMapRingHom, coe_centerMapDomain, coe_centerMapDomain, coe_centerMapRingHom,
      mapRingHom_mapDomain]

end MonoidAlgebra
