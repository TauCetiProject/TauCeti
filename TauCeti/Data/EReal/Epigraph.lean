/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations

/-!
# Real epigraphs of extended-real functions

The real upper bounds of an extended real determine its value. Thus the real epigraph
determines the function even where its vertical section is empty or all of `ℝ`.
-/

public section

namespace TauCeti

variable {X : Type*} {f g : X → EReal}

-- Apply this before Set.ofPred.injEq turns the epigraphs into predicates.
/-- An extended-real function is determined by its real epigraph. -/
@[simp high] theorem epigraph_inj :
    {p : X × ℝ | f p.1 ≤ p.2} = {p : X × ℝ | g p.1 ≤ p.2} ↔ f = g := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, by rintro rfl; rfl⟩
  have he (r : ℝ) : f x ≤ r ↔ g x ≤ r := Set.ext_iff.mp h (x, r)
  exact le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ (he r).mpr hr.le)
    (EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ (he r).mp hr.le)

end TauCeti
