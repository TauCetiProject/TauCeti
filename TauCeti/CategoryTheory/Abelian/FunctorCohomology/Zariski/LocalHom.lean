/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent

/-!
# Zariski descent along maps that reflect units

Let `η : κ ⟶ κ'` be a map of functors to commutative rings that reflects units at every object
(`IsLocalHom`), as a surjection with nilpotent kernel does. Every maximal ideal of `κ' A` lies over
an ideal of `κ A` contained in a maximal ideal, and an element of `κ A` becomes a unit exactly when
its image in `κ' A` does. So a subfunctor that is Zariski-locally everything for `κ` is so for `κ'`
(`CategoryTheory.Subfunctor.IsZariskiLocallyTop.of_isLocalHom`), and Zariski descent for `κ'`
gives Zariski descent for `κ` (`CategoryTheory.HasZariskiDescent.of_isLocalHom`).

## Main results

* `CategoryTheory.Subfunctor.IsZariskiLocallyTop.of_isLocalHom`: being Zariski-locally everything
  passes from `κ` to `κ'`.
* `CategoryTheory.HasZariskiDescent.of_isLocalHom`: Zariski descent passes from `κ'` to `κ`.
-/

public section

open CategoryTheory Abelian

universe t w v u w'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {κ κ' : C ⥤ CommRingCat.{w'}}

/-- Let `η : κ ⟶ κ'` reflect units at every object. A subfunctor that is Zariski-locally
everything for `κ` is Zariski-locally everything for `κ'`. -/
theorem Subfunctor.IsZariskiLocallyTop.of_isLocalHom {Y : C ⥤ Type w} {U : Subfunctor Y}
    (η : κ ⟶ κ') (hη : ∀ A, IsLocalHom (η.app A).hom) (hU : U.IsZariskiLocallyTop κ) :
    U.IsZariskiLocallyTop κ' := by
  refine (U.isZariskiLocallyTop_iff κ').2 fun A y m hm ↦ ?_
  -- the preimage of `m` is a proper ideal; an element outside a maximal ideal above it maps
  -- outside `m`
  obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ (Ideal.comap_ne_top (η.app A).hom hm.ne_top)
  obtain ⟨a, ha, hU⟩ := (U.isZariskiLocallyTop_iff κ).1 hU A y n hn
  refine ⟨(η.app A).hom a, fun h ↦ ha (hle h), fun B f hf ↦ hU B f ((hη B).map_nonunit _ ?_)⟩
  rwa [NatTrans.naturality_apply]

/-- **Zariski descent along a map that reflects units.** If `η : κ ⟶ κ'` reflects units at every
object, then a coefficient functor with Zariski descent for `κ'` has Zariski descent for `κ`. -/
theorem HasZariskiDescent.of_isLocalHom [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} (η : κ ⟶ κ') (hη : ∀ A, IsLocalHom (η.app A).hom)
    (hF : HasZariskiDescent.{t} κ' F) : HasZariskiDescent.{t} κ F :=
  (hasZariskiDescent_iff κ F).2 fun _ U hU ↦
    (hasZariskiDescent_iff κ' F).1 hF U (hU.of_isLocalHom η hη)

end CategoryTheory
