/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Quotient.Monoidal
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Strong monoidal functors out of quotient categories

Precomposition with a monoidal quotient functor is fully faithful on strong monoidal functors
and monoidal natural transformations. The inverse on morphisms is Mathlib's
`CategoryTheory.Quotient.natTransLift`; its monoidality descends through the quotient.
This allows universal properties of monoidal presentations to retain the natural
transformations between interpretations, rather than only classifying functors individually.
The braided analogue is `CategoryTheory.Quotient.fullyFaithfulBraidedWhiskeringLeft`.
-/

public section

universe u v u' v'

namespace CategoryTheory.Quotient

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r : HomRel C) [r.IsMonoidal]
  (D : Type u') [Category.{v'} D] [MonoidalCategory D]

/-- Restriction along a monoidal quotient is fully faithful on strong monoidal functors. -/
def fullyFaithfulMonoidalWhiskeringLeft :
    (MonoidalFunctor.whiskeringLeft D (MonoidalFunctor.of (functor r))).FullyFaithful where
  preimage {F G} α :=
    -- Supply the monoidality on the precomposed functors explicitly: elaboration otherwise
    -- unfolds the bundled functors before selecting their monoidal structures.
    @MonoidalFunctor.homMk _ _ _ _ _ _ F G (natTransLift r (F := F.toFunctor) (G := G.toFunctor)
      α.hom.hom) (@instIsMonoidalNatTransLift_tauCeti _ _ _ r _ D _ _
        F.toFunctor G.toFunctor _ _ α.hom.hom α.hom.isMonoidal)
  map_preimage _ := MonoidalFunctor.hom_ext <| NatTrans.ext (funext fun _ ↦ rfl)
  preimage_map _ := MonoidalFunctor.hom_ext <| NatTrans.ext (funext fun _ ↦ rfl)

/-- The inverse on morphisms is the usual quotient lift of the underlying natural transformation. -/
@[simp]
theorem fullyFaithfulMonoidalWhiskeringLeft_preimage_hom_hom
    {F G : MonoidalFunctor (Quotient r) D}
    (α : (MonoidalFunctor.whiskeringLeft D (.of (functor r))).obj F ⟶
      (MonoidalFunctor.whiskeringLeft D (.of (functor r))).obj G) :
    ((fullyFaithfulMonoidalWhiskeringLeft r D).preimage α).hom.hom = natTransLift r α.hom.hom :=
  (rfl)

instance : (MonoidalFunctor.whiskeringLeft D (MonoidalFunctor.of (functor r))).Full :=
  (fullyFaithfulMonoidalWhiskeringLeft r D).full

instance : (MonoidalFunctor.whiskeringLeft D (MonoidalFunctor.of (functor r))).Faithful :=
  (fullyFaithfulMonoidalWhiskeringLeft r D).faithful

end CategoryTheory.Quotient
