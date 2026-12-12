/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Composing inclusions of intermediate fields

The inclusion maps `IntermediateField.inclusion` between nested intermediate fields compose, as
algebra homomorphisms, to the inclusion along the composite inequality
(`IntermediateField.inclusion_comp_inclusion`). This is the morphism-level form of Mathlib's
pointwise `IntermediateField.inclusion_inclusion`, as `Set.inclusion_comp_inclusion` and
`Submodule.inclusion_comp_inclusion` are for sets and submodules.
Membership in the underlying subfield simplifies to membership in the intermediate field.
-/

public section

namespace IntermediateField

attribute [simp] mem_toSubfield

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Composing two inclusions of intermediate fields gives the inclusion along the composite
inequality. -/
@[simp]
theorem inclusion_comp_inclusion {E F G : IntermediateField K L} (hEF : E ≤ F) (hFG : F ≤ G) :
    (inclusion hFG).comp (inclusion hEF) = inclusion (hEF.trans hFG) :=
  AlgHom.ext (inclusion_inclusion hEF hFG)

end IntermediateField
