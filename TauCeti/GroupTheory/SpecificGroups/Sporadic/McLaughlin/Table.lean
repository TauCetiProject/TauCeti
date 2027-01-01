/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Table
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.McLaughlin.Basic

/-!
# Tables of the inverse generators of the McLaughlin permutation model

The tables (`Equiv.Perm.HasTable`) of the inverses of the two generators `TauCeti.Sporadic.McL.a`
and `TauCeti.Sporadic.McL.b`, from which the files on the orbits and on the primitivity of the model
evaluate words in the generators (`Equiv.Perm.binaryWord_apply_eq_iff`). They are in a file of their
own so that only the files that compute with words import the tables of permutations.
-/

public section

namespace TauCeti.Sporadic.McL

/-- The table of `a⁻¹`: `11` rows of `25` fields of width `9`. -/
instance : Equiv.Perm.HasTable 9 25 11 a⁻¹ := .ofPerm a⁻¹ (by decide)

/-- The table of `b⁻¹`: `11` rows of `25` fields of width `9`. -/
instance : Equiv.Perm.HasTable 9 25 11 b⁻¹ := .ofPerm b⁻¹ (by decide)

end TauCeti.Sporadic.McL
