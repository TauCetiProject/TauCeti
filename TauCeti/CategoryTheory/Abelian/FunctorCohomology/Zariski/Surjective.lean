/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent

/-!
# Zariski descent along surjections that reflect units

Let `η : κ ⟶ κ'` be a map of functors to commutative rings that is onto at every object and
reflects units, as a surjection with nilpotent kernel does. The maximal ideals of `κ' A` are the
images of those of `κ A`, and an element of `κ A` becomes a unit exactly when its image in `κ' A`
does. So a subfunctor that is Zariski-locally everything for `κ` is so for `κ'`
(`CategoryTheory.Subfunctor.IsZariskiLocallyTop.of_surjective`), and Zariski descent for `κ'`
gives Zariski descent for `κ` (`CategoryTheory.HasZariskiDescent.of_surjective`).

## Main results

* `CategoryTheory.Subfunctor.IsZariskiLocallyTop.of_surjective`: being Zariski-locally everything
  passes from `κ` to `κ'`.
* `CategoryTheory.HasZariskiDescent.of_surjective`: Zariski descent passes from `κ'` to `κ`.
-/

public section

open CategoryTheory Abelian

universe t w v u w'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {κ κ' : C ⥤ CommRingCat.{w'}}

/-- Let `η : κ ⟶ κ'` be onto at every object and reflect units. A subfunctor that is
Zariski-locally everything for `κ` is Zariski-locally everything for `κ'`. -/
theorem Subfunctor.IsZariskiLocallyTop.of_surjective {Y : C ⥤ Type w} {U : Subfunctor Y}
    (η : κ ⟶ κ') (hsurj : ∀ A, Function.Surjective (η.app A).hom)
    (hunit : ∀ (A : C) (x : κ.obj A), IsUnit ((η.app A).hom x) → IsUnit x)
    (hU : U.IsZariskiLocallyTop κ) : U.IsZariskiLocallyTop κ' := by
  refine (U.isZariskiLocallyTop_iff κ').2 fun A y m hm ↦ ?_
  -- `m` pulls back to a maximal ideal of `κ A`; the image of an element outside it is outside `m`
  have := Ideal.comap_isMaximal_of_surjective (η.app A).hom (hsurj A) (K := m)
  obtain ⟨a, ha, hU⟩ := (U.isZariskiLocallyTop_iff κ).1 hU A y _ this
  refine ⟨(η.app A).hom a, ha, fun B f hf ↦ hU B f (hunit B _ ?_)⟩
  rwa [NatTrans.naturality_apply]

/-- **Zariski descent along a surjection that reflects units.** If `η : κ ⟶ κ'` is onto at every
object and reflects units, then a coefficient functor with Zariski descent for `κ'` has Zariski
descent for `κ`. -/
theorem HasZariskiDescent.of_surjective [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} (η : κ ⟶ κ') (hsurj : ∀ A, Function.Surjective (η.app A).hom)
    (hunit : ∀ (A : C) (x : κ.obj A), IsUnit ((η.app A).hom x) → IsUnit x)
    (hF : HasZariskiDescent.{t} κ' F) : HasZariskiDescent.{t} κ F :=
  (hasZariskiDescent_iff κ F).2 fun _ U hU ↦
    (hasZariskiDescent_iff κ' F).1 hF U (hU.of_surjective η hsurj hunit)

end CategoryTheory
