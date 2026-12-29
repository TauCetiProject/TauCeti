/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.OppositeExactness

/-!
# The dual opposite of the regular action

For the regular action of a rigid monoidal category on itself, the dual opposite right action on
the ordinary opposite category sends `op Y` and `X` to `op (Xᘁ ⊗ Y)`. This example records both
the reversed tensor order and the resulting projectivity statement.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite
open scoped MonoidalLeftAction MonoidalRightAction

universe v u

namespace TauCeti.Examples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Abelian C]

/-- In the dual opposite of the regular action, the dual actor occurs on the left before taking
the ordinary opposite. -/
example (X Y : C) :
    letI := dualOppositeRightAction (C := C) (M := C)
    op Y ⊙ᵣ X = op (Xᘁ ⊗ Y) :=
  dualOppositeRightAction_obj X (op Y)

/-- A projective actor produces a projective object under the dual opposite regular action. This
uses the native right-module exactness predicate through the monoidal-opposite equivalence. -/
example (P : C) [Projective P] (Y : Cᵒᵖ) :
    letI := dualOppositeRightAction (C := C) (M := C)
    Projective (Y ⊙ᵣ P) := by
  let := dualOppositeRightAction (C := C) (M := C)
  let := MonoidalLeftAction.monoidalOppositeLeftAction C Cᵒᵖ
  have h : IsExactRightModule C Cᵒᵖ := isExactRightModule_dualOpposite
  change IsExactModule Cᴹᵒᵖ Cᵒᵖ at h
  have hP : Projective (mop P) :=
    ((MonoidalOpposite.mopEquiv C).map_projective_iff P).2 inferInstance
  let := hP
  have := h.projective_actionObj (mop P) Y
  exact this

end TauCeti.Examples
