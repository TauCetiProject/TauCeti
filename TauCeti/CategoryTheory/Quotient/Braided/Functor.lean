/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Quotient.Braided
public import TauCeti.CategoryTheory.Monoidal.Braided.Functor

/-!
# Braided functors out of quotient categories

Precomposition with a braided quotient functor is fully faithful on strong braided functors
and monoidal natural transformations. The inverse on morphisms is Mathlib's
`CategoryTheory.Quotient.natTransLift`; its monoidality descends through the quotient.
This allows universal properties of braided presentations to retain the natural
transformations between interpretations, rather than only classifying functors individually.
-/

public section

universe u v u' v'

namespace CategoryTheory.Quotient

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (r : HomRel C) [r.IsMonoidal]
  (D : Type u') [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

/-- Restriction along a braided quotient is fully faithful on strong braided functors. -/
def fullyFaithfulBraidedWhiskeringLeft :
    (BraidedFunctor.whiskeringLeft (BraidedFunctor.of (functor r)) D).FullyFaithful where
  preimage {F G} α :=
    ⟨natTransLift r (F := F.toFunctor) (G := G.toFunctor) α.hom,
      -- Supply the monoidality on the precomposed functors explicitly: elaboration otherwise
      -- unfolds the bundled functors before selecting their monoidal structures.
      @instIsMonoidalNatTransLift_tauCeti _ _ _ r _ D _ _
        F.toFunctor G.toFunctor _ _ α.hom α.isMonoidal⟩
  map_preimage _ := BraidedFunctor.hom_ext <| NatTrans.ext (funext fun _ ↦ rfl)
  preimage_map _ := BraidedFunctor.hom_ext <| NatTrans.ext (funext fun _ ↦ rfl)

/-- The inverse on morphisms is the usual quotient lift of the underlying natural transformation. -/
@[simp]
theorem fullyFaithfulBraidedWhiskeringLeft_preimage_hom
    {F G : BraidedFunctor (Quotient r) D}
    (α : (BraidedFunctor.whiskeringLeft (.of (functor r)) D).obj F ⟶
      (BraidedFunctor.whiskeringLeft (.of (functor r)) D).obj G) :
    ((fullyFaithfulBraidedWhiskeringLeft r D).preimage α).hom = natTransLift r α.hom := (rfl)

instance : (BraidedFunctor.whiskeringLeft (BraidedFunctor.of (functor r)) D).Full :=
  (fullyFaithfulBraidedWhiskeringLeft r D).full

instance : (BraidedFunctor.whiskeringLeft (BraidedFunctor.of (functor r)) D).Faithful :=
  (fullyFaithfulBraidedWhiskeringLeft r D).faithful

end CategoryTheory.Quotient
