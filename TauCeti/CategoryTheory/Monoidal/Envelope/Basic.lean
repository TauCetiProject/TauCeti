/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.Karoubi
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Functor
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic

/-!
# The functor from the idempotent completion to the additive and idempotent envelope

For a preadditive category `C`, the category `Karoubi (Mat_ C)` is the additive and idempotent
envelope of `C`: it has finite biproducts and images of idempotents. The idempotent completion
`Karoubi C` maps to it by `CategoryTheory.Idempotents.Karoubi.toEnvelope C`, the extension to
idempotent completions of the embedding `Mat_.embedding C` of one-term families. This functor is
fully faithful and additive, so it preserves the biproducts that exist in `Karoubi C`, and it is
strong monoidal when `C` is monoidal preadditive. A decomposition found in `Karoubi C`, which need
not have all biproducts, thus becomes an isomorphism with a biproduct in the envelope.

## Main declarations

* `CategoryTheory.Idempotents.Karoubi.toEnvelope`: the functor `Karoubi C ⥤ Karoubi (Mat_ C)`. It
  is an abbreviation, so its additive and strong monoidal structures are those of
  `functorExtension₂`.
* `CategoryTheory.Idempotents.Karoubi.fullyFaithfulToEnvelope`: this functor is fully faithful.
* The instances `(toEnvelope C).Full`, `(toEnvelope C).Faithful` and
  `PreservesBinaryBiproducts (toEnvelope C)`.
* `CategoryTheory.ObjectProperty.prop_of_toEnvelope`: a property of objects of the envelope
  that is stable under finite products and retracts holds for every object if it holds for the
  objects of `C`.
-/

public section

namespace CategoryTheory.Idempotents.Karoubi

open Limits

variable (C : Type*) [Category* C] [Preadditive C]

/-- The functor from the idempotent completion of `C` to its additive and idempotent envelope
`Karoubi (Mat_ C)`, sending a direct factor of `X` to the same direct factor of the one-term family
on `X`. -/
noncomputable abbrev toEnvelope : Karoubi C ⥤ Karoubi (Mat_ C) :=
  (functorExtension₂ C (Mat_ C)).obj (Mat_.embedding C)

/-- The functor to the envelope is fully faithful, as the embedding of one-term families is. -/
noncomputable def fullyFaithfulToEnvelope : (toEnvelope C).FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful (Mat_.embedding C)).functorExtension₂

/-- The functor to the envelope is full. -/
instance full_toEnvelope : (toEnvelope C).Full :=
  (fullyFaithfulToEnvelope C).full

/-- The functor to the envelope is faithful. -/
instance faithful_toEnvelope : (toEnvelope C).Faithful :=
  (fullyFaithfulToEnvelope C).faithful

/-- The functor to the envelope preserves the binary biproducts that exist in `Karoubi C`. -/
instance preservesBinaryBiproducts_toEnvelope : PreservesBinaryBiproducts (toEnvelope C) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

end CategoryTheory.Idempotents.Karoubi

namespace CategoryTheory.ObjectProperty

open Idempotents Idempotents.Karoubi Limits

variable {C : Type*} [Category* C] [Preadditive C]

/-- **Induction on the objects of the envelope**: a property of objects that is stable under finite
products and retracts and holds for the images of the objects of `C` holds for every object. -/
theorem prop_of_toEnvelope (P : ObjectProperty (Karoubi (Mat_ C))) [P.IsStableUnderRetracts]
    [P.IsClosedUnderFiniteProducts] (h : ∀ X : C, P ((toEnvelope C).obj ((toKaroubi C).obj X)))
    (Y : Karoubi (Mat_ C)) : P Y := by
  obtain ⟨ι, _, Z, p, q, hpq⟩ := exists_sum_comp_eq_id_toKaroubi_embedding Y
  refine P.prop_of_retract ⟨biproduct.lift p, biproduct.desc q, by rw [biproduct.lift_desc, hpq]⟩
    (P.prop_of_isLimit_fan (biproduct.isLimit _) fun i ↦ ?_)
  exact P.prop_of_iso
    (((functorExtension₂CompWhiskeringLeftToKaroubiIso C (Mat_ C)).app (Mat_.embedding C)).app
      (Z i)) (h (Z i))

end CategoryTheory.ObjectProperty
