/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule

/-!
# Checks: cuspidality reflects along `Γ(2) ≤ SL(2, ℤ)`

`Γ(2)` has finite index in `SL(2, ℤ)`, so a level-one form whose restriction to `Γ(2)` vanishes at
all three cusps of `Γ(2)` is a level-one cusp form. In weight `4` there are none but `0`, so a
level-one form of weight `4` whose restriction to `Γ(2)` is cuspidal is `0`.
-/

public section

open UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.RestrictCuspForm

example (f : ModularForm 𝒮ℒ 4)
    (hf : ModularForm.restrict (Subgroup.map_le_range (mapGL ℝ) (CongruenceSubgroup.Gamma 2)) f ∈
      ModularForm.cuspFormSubmodule ((CongruenceSubgroup.Gamma 2).map (mapGL ℝ)) 4) :
    f = 0 := by
  have : ((CongruenceSubgroup.Gamma 2).map (mapGL ℝ)).IsFiniteRelIndex 𝒮ℒ := by
    simpa [MonoidHom.range_eq_map] using
      CongruenceSubgroup.instIsFiniteRelIndexMapMapGL (CongruenceSubgroup.Gamma 2) ⊤
  obtain ⟨g, rfl⟩ := (ModularForm.restrict_mem_cuspFormSubmodule_iff _).mp hf
  have hg : g = 0 := by
    have := CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 4) (by norm_num)
    exact rank_zero_iff_forall_zero.mp this g
  rw [hg, map_zero]

end TauCeti.Examples.RestrictCuspForm
