/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.ScalarTower

/-!
# Composita in prime-degree extensions

If an intermediate field has prime index, adjoining any intermediate field outside it
generates the whole extension.
-/

public section

namespace TauCeti.IntermediateField

/-- If `[F : E₁]` is prime and `E₂` is not contained in `E₁`, their compositum is `F`. -/
theorem adjoin_range_algebraMap_eq_top_of_finrank_prime {k F : Type*} [Field k] [Field F]
    [Algebra k F] {E₁ E₂ : IntermediateField k F} (hp : (Module.finrank E₁ F).Prime)
    (h : ¬ E₂ ≤ E₁) : IntermediateField.adjoin E₁ (Set.range (algebraMap E₂ F)) = ⊤ := by
  refine ((IntermediateField.isSimpleOrder_of_finrank_prime E₁ F hp).eq_bot_or_eq_top
    (IntermediateField.adjoin E₁ (Set.range (algebraMap E₂ F)))).resolve_left fun hbot ↦ ?_
  exact h fun y hy ↦ IntermediateField.mem_bot_iff_mem.mp
    (IntermediateField.adjoin_eq_bot_iff.mp hbot ⟨⟨y, hy⟩, rfl⟩)

end TauCeti.IntermediateField
