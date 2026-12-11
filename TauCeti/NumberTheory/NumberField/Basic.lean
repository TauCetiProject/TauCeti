/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic

/-! # Number fields and embeddings

Any field admitting a ring homomorphism to a number field is itself a number field.
-/

public section

namespace RingHom

/-- A field that embeds in a number field is itself a number field. -/
theorem numberField {K L : Type*} [Field K] [Field L] [NumberField L]
    (f : K →+* L) : NumberField K :=
  NumberField.of_ringEquiv _ _ f.rangeRestrictFieldEquiv.symm

end RingHom
