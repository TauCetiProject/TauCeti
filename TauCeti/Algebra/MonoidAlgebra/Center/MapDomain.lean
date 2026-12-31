/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Center
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.Subalgebra.Center.Map

/-!
# Centres of monoid algebras along a surjection of monoids

A surjective monoid homomorphism `f : G → H` induces a surjective algebra homomorphism
`MonoidAlgebra.mapDomainAlgHom R R f : R[G] → R[H]`, which carries the centre of `R[G]` into the
centre of `R[H]`. Surjectivity is needed: for the inclusion of a subgroup `H` of `G`, a central
element of `R[H]` need not be central in `R[G]`. The map on centres need not be surjective: for
`S₃ → S₃/A₃` in characteristic `3`, the class sums of `S₃` go to `1`, `2` and `3 t = 0`, where `t`
is the nontrivial element of the quotient. It is surjective when `f` is a homomorphism of groups
whose kernel has order a unit of `R` (`TauCeti.centerMapDomain_surjective_of_isUnit_natCard`).

## Main definitions

* `MonoidAlgebra.centerMapDomain R f hf`: the algebra homomorphism `Z(R[G]) → Z(R[H])` induced by a
  surjective monoid homomorphism `f : G →* H`.

## Main results

* `MonoidAlgebra.centerMapDomain_centerMapRingHom`: it commutes with a change of coefficients.
* `MonoidAlgebra.centerMapDomain_mulEquiv`: for an isomorphism it is the isomorphism of centres
  induced by `MonoidAlgebra.domCongr`.
-/

public section

namespace MonoidAlgebra

variable (R : Type*) [CommSemiring R] {G H K : Type*} [Monoid G] [Monoid H] [Monoid K]

/-- The `R`-algebra homomorphism `Z(R[G]) → Z(R[H])` of centres induced by a surjective monoid
homomorphism `f : G →* H`: the map `Subalgebra.centerMap` of `MonoidAlgebra.mapDomainAlgHom R R f`.
-/
noncomputable def centerMapDomain (f : G →* H) (hf : Function.Surjective f) :
    Subalgebra.center R R[G] →ₐ[R] Subalgebra.center R R[H] :=
  Subalgebra.centerMap (mapDomainAlgHom R R f) (mapDomainAlgHom_surjective hf)

variable {R}

/-- `centerMapDomain R f hf x`, read in `R[H]`, is `mapDomain f x`. -/
@[simp]
theorem coe_centerMapDomain (f : G →* H) (hf : Function.Surjective f)
    (x : Subalgebra.center R R[G]) :
    (centerMapDomain R f hf x : R[H]) = mapDomain f (x : R[G]) := by
  simp [centerMapDomain]

/-- The map on centres along the identity is the identity. -/
@[simp]
theorem centerMapDomain_id (x : Subalgebra.center R R[G]) :
    centerMapDomain R (MonoidHom.id G) Function.surjective_id x = x :=
  Subtype.ext (by simp)

/-- The map on centres along a composite is the composite of the maps. -/
theorem centerMapDomain_comp (g : H →* K) (hg : Function.Surjective g) (f : G →* H)
    (hf : Function.Surjective f) (x : Subalgebra.center R R[G]) :
    centerMapDomain R (g.comp f) (hg.comp hf) x =
      centerMapDomain R g hg (centerMapDomain R f hf x) :=
  Subtype.ext (by simp)

/-- The map on centres along a surjection commutes with a change of coefficients. -/
theorem centerMapDomain_centerMapRingHom {S : Type*} [CommSemiring S] (φ : R →+* S) (f : G →* H)
    (hf : Function.Surjective f) (x : Subalgebra.center R R[G]) :
    centerMapDomain S f hf (centerMapRingHom G φ x) =
      centerMapRingHom H φ (centerMapDomain R f hf x) :=
  Subtype.ext (by simp [mapRingHom_mapDomain])

/-- Along an isomorphism of monoids, the map on centres is the isomorphism of centres induced by
`MonoidAlgebra.domCongr`. -/
theorem centerMapDomain_mulEquiv (σ : G ≃* H) (hσ : Function.Surjective σ.toMonoidHom)
    (x : Subalgebra.center R R[G]) :
    centerMapDomain R σ.toMonoidHom hσ x = Subalgebra.centerCongr (domCongr R R σ) x :=
  Subtype.ext <| by
    rw [coe_centerMapDomain, ← mapDomainRingHom_apply, ← domCongr_eq_mapDomainRingHom (k := R)]
    exact (Subalgebra.centerCongr_apply_coe (domCongr R R σ) x).symm

end MonoidAlgebra
