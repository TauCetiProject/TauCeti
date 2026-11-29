/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Number fields obtained by adjoining a root
-/

public section

open Polynomial

namespace AdjoinRoot

variable {E : Type*} [Field E] {P : E[X]} [Fact (Irreducible P)]

/-- An irreducible root extension of a characteristic-zero field has characteristic zero. -/
instance instCharZero [CharZero E] : CharZero (AdjoinRoot P) :=
  charZero_of_injective_algebraMap (algebraMap E (AdjoinRoot P)).injective

/-- Adjoining a root of an irreducible polynomial to a number field gives a number field.
Adapted from the `NumberField (AdjoinRoot P)` instance in grh-lean
(https://github.com/lsernau/grh-lean), `src/Lib/General/NumberTheory/CMFields.lean`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
instance instNumberField [NumberField E] : NumberField (AdjoinRoot P) :=
  have : Module.Finite E (AdjoinRoot P) := (powerBasis (Fact.out : Irreducible P).ne_zero).finite
  .of_module_finite E (AdjoinRoot P)

end AdjoinRoot
