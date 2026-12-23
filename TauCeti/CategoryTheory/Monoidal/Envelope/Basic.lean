/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Functor
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic

/-!
# The functor from the idempotent completion to the additive and idempotent envelope

For a preadditive category `C`, the category `Karoubi (Mat_ C)` is the additive and idempotent
envelope of `C`: it has finite biproducts and images of idempotents. The idempotent completion
`Karoubi C` maps to it by `CategoryTheory.Idempotents.Karoubi.toEnvelope C`, the extension to
idempotent completions of the embedding `Mat_.embedding C` of one-term families. This functor is
additive, so it preserves the biproducts that exist in `Karoubi C`, and it is strong monoidal when
`C` is monoidal preadditive. A decomposition found in `Karoubi C`, which need not have all
biproducts, thus becomes an isomorphism with a biproduct in the envelope.

## Main declarations

* `CategoryTheory.Idempotents.Karoubi.toEnvelope`: the functor `Karoubi C ⥤ Karoubi (Mat_ C)`. It
  is an abbreviation, so its additive and strong monoidal structures are those of
  `functorExtension₂`.
* The instances `HasBinaryBiproducts (Karoubi (Mat_ C))` and
  `PreservesBinaryBiproducts (toEnvelope C)`.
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

/-- The additive and idempotent envelope has binary biproducts. -/
instance hasBinaryBiproducts_envelope : HasBinaryBiproducts (Karoubi (Mat_ C)) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- The functor to the envelope preserves the binary biproducts that exist in `Karoubi C`. -/
instance preservesBinaryBiproducts_toEnvelope : PreservesBinaryBiproducts (toEnvelope C) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

end CategoryTheory.Idempotents.Karoubi
