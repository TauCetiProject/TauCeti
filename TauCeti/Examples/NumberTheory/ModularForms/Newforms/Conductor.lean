/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.Conductor

/-!
# Checks for the conductor of a good Hecke eigenform

* `Δ` at level one has conductor `1` (`HeckeRing.GL2.EigenformAwayFromLevel.conductor_level_one`),
  and its primitive associate is `Δ` itself
  (`HeckeRing.GL2.Newform.coe_primitiveAssociate_toEigenformAwayFromLevel`).
* Every newform of level `11` has conductor `11`
  (`HeckeRing.GL2.Newform.conductor_toEigenformAwayFromLevel`): the check is stated for an
  arbitrary one, and none is constructed here. Raised to level `22` it is old there, but its
  conductor is still `11`, not `22` (`HeckeRing.GL2.EigenformAwayFromLevel.conductor_levelRaise`).
-/

public section

open TauCeti HeckeRing.GL2

namespace TauCeti.Examples.Conductor

/-- `Δ` at level one has conductor `1`, and its primitive associate is `Δ`. -/
example : discriminantNewform.toEigenformAwayFromLevel.conductor = 1 ∧
    ⇑discriminantNewform.toEigenformAwayFromLevel.primitiveAssociate.toCuspForm =
      ModularForm.discriminant := by
  refine ⟨EigenformAwayFromLevel.conductor_level_one _, ?_⟩
  rw [Newform.coe_primitiveAssociate_toEigenformAwayFromLevel, coe_discriminantNewform]

/-- A newform of level `11` has conductor `11`. Raised to level `22` by `V₁` or `V₂` it is old
there, but its conductor is still `11`. -/
example {k : ℤ} (g : Newform 11 k) (d : ℕ) [NeZero d] (h : d * 11 ∣ 22) :
    g.toEigenformAwayFromLevel.conductor = 11 ∧
      (g.toEigenformAwayFromLevel.levelRaise d h).toCuspForm ∈ cuspFormsOld 22 k ∧
      (g.toEigenformAwayFromLevel.levelRaise d h).conductor = 11 := by
  refine ⟨g.conductor_toEigenformAwayFromLevel, ?_, ?_⟩
  · rw [EigenformAwayFromLevel.levelRaise_toCuspForm]
    exact levelRaise_mem_cuspFormsOld h (by norm_num) k _
  · rw [EigenformAwayFromLevel.conductor_levelRaise, g.conductor_toEigenformAwayFromLevel]

end TauCeti.Examples.Conductor
