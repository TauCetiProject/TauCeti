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
`Submodule.inclusion_comp_inclusion` are for sets and submodules. Composing with the embedding of
the larger field gives the embedding of the smaller one (`IntermediateField.val_comp_inclusion`), as
`Subalgebra.val_comp_inclusion` states for subalgebras, and the same holds for the structure maps
(`IntermediateField.algebraMap_comp_inclusion`).
-/

public section

namespace IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Composing two inclusions of intermediate fields gives the inclusion along the composite
inequality. -/
@[simp]
theorem inclusion_comp_inclusion {E F G : IntermediateField K L} (hEF : E ≤ F) (hFG : F ≤ G) :
    (inclusion hFG).comp (inclusion hEF) = inclusion (hEF.trans hFG) :=
  AlgHom.ext (inclusion_inclusion hEF hFG)

/-- For `E ≤ F`, the embedding of `F` restricts to the embedding of `E`. -/
@[simp]
theorem val_comp_inclusion {E F : IntermediateField K L} (h : E ≤ F) :
    F.val.comp (inclusion h) = E.val :=
  AlgHom.ext (coe_inclusion h)

/-- For `E ≤ F`, the structure map of `F` restricts to that of `E`. This is
`IntermediateField.val_comp_inclusion` for ring homomorphisms. -/
@[simp]
theorem algebraMap_comp_inclusion {E F : IntermediateField K L} (h : E ≤ F) :
    (algebraMap F L).comp (inclusion h : E →+* F) = algebraMap E L :=
  RingHom.ext (coe_inclusion h)

end IntermediateField
