/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.Examples.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
import TauCeti.Examples.NumberTheory.ModularForms.Newforms.Nebentypus
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Dimension
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.NumberTheory.ModularForms.Parity
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# Checks for the trivial nebentypus

* In odd weight `k` the trivial character has `χ(-1) = 1`, while a nonzero form of weight `k`
  needs `χ(-1) = (-1)ᵏ = -1`. So every form with trivial character is zero, and the zero form
  lies in every character space.
* At level one every form has trivial nebentypus. In weight four the decomposition
  `M₄(1, 1) = S₄(1, 1) ⊕ E₄(1, 1)`
  (`TauCeti.isCompl_eisensteinSubspace_range_cuspToModFormCharSpace`) has dimensions
  `1 = 0 + 1`.
* At level `11` and weight two the forms of trivial nebentypus are the forms on `Γ₀(11)`
  (`TauCeti.modFormCharSpaceOneEquiv`). The decomposition `M₂(11, 1) = S₂(11, 1) ⊕ E₂(11, 1)`
  (`TauCeti.isCompl_weightTwoEisensteinSubspace_range_cuspToModFormCharSpace`) has dimensions
  `2 = 1 + 1`: `X₀(11)` has genus `1` and two cusps.
-/

public section

open ModularForm TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.Examples.TrivialNebentypus

/-- In odd weight the trivial character has `χ(-1) = 1 ≠ (-1)ᵏ`, so a form with trivial
character is zero (`TauCeti.modFormCharSpace_one_eq_bot_of_odd`). The zero form lies in every
character space. -/
example (N : ℕ) {k : ℤ} (hk : Odd k) :
    (((1 : (ZMod N)ˣ →* ℂˣ) (-1) : ℂˣ) : ℂ) = 1 ∧ (1 : ℂ) ≠ (-1) ^ k ∧
      (∀ f ∈ modFormCharSpace (N := N) k 1, f = 0) ∧
      ∀ χ : (ZMod N)ˣ →* ℂˣ, (0 : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) ∈
        modFormCharSpace k χ := by
  have hne : (1 : ℂ) ≠ (-1) ^ k := by
    rw [hk.neg_one_zpow]
    norm_num
  exact ⟨by simp, hne, fun f hf ↦ by simpa using (modFormCharSpace_one_eq_bot_of_odd hk).le hf,
    fun χ ↦ Submodule.zero_mem _⟩

/-- At level one and weight four, `M₄(1, 1)` is all of `M₄(SL(2, ℤ))`, of dimension `1`. Its cusp
part is `0`, as `S₄(SL(2, ℤ)) = 0`, so its Eisenstein part has dimension `1`. -/
example : Module.finrank ℂ (modFormCharSpace (N := 1) ((4 : ℕ) : ℤ) 1) = 1 ∧
    Module.finrank ℂ (LinearMap.range (cuspToModFormCharSpace (N := 1) ((4 : ℕ) : ℤ) 1)) = 0 ∧
    Module.finrank ℂ (eisensteinSubspace (N := 1) (k := 4) 1 (by norm_num)) = 1 := by
  have hM : Module.finrank ℂ (modFormCharSpace (N := 1) ((4 : ℕ) : ℤ) 1) = 1 := by
    rw [modFormCharSpace_one_level_one, finrank_top,
      (modularFormGamma1OneEquiv ((4 : ℕ) : ℤ)).finrank_eq]
    exact Module.finrank_eq_of_rank_eq levelOne_weight_four_rank_one
  have hS : Module.finrank ℂ
      (LinearMap.range (cuspToModFormCharSpace (N := 1) ((4 : ℕ) : ℤ) 1)) = 0 := by
    have hzero : Module.finrank ℂ (CuspForm 𝒮ℒ ((4 : ℕ) : ℤ)) = 0 :=
      Module.finrank_eq_zero_of_rank_eq_zero
        (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))
    refine Nat.eq_zero_of_le_zero ((LinearMap.finrank_range_le _).trans ?_)
    rw [← hzero, ← (cuspFormGamma1OneEquiv ((4 : ℕ) : ℤ)).finrank_eq]
    exact Submodule.finrank_le _
  have h := Submodule.finrank_add_eq_of_isCompl
    (isCompl_eisensteinSubspace_range_cuspToModFormCharSpace (N := 1) (k := 4) 1 (by norm_num))
  refine ⟨hM, hS, ?_⟩
  omega

/-- At level `11` and weight two, `M₂(11, 1)` is `M₂(Γ₀(11))`, of dimension `2`. Its cusp part is
`S₂(Γ₀(11))`, of dimension `1`, so its Eisenstein part has dimension `1`. -/
example : Module.finrank ℂ (modFormCharSpace (N := 11) 2 1) = 2 ∧
    Module.finrank ℂ (LinearMap.range (cuspToModFormCharSpace (N := 11) 2 1)) = 1 ∧
    Module.finrank ℂ (weightTwoEisensteinSubspace (N := 11) 1) = 1 := by
  have hM : Module.finrank ℂ (modFormCharSpace (N := 11) 2 1) = 2 := by
    rw [(modFormCharSpaceOneEquiv 11 2).finrank_eq]
    exact Examples.Dimension.finrank_modularForm_Gamma0_eleven_two
  have hS : Module.finrank ℂ (LinearMap.range (cuspToModFormCharSpace (N := 11) 2 1)) = 1 := by
    rw [LinearMap.finrank_range_of_inj (cuspToModFormCharSpace_injective 2 1),
      Examples.Nebentypus.finrank_cuspFormCharSpace_one_eleven]
  have h := Submodule.finrank_add_eq_of_isCompl
    (isCompl_weightTwoEisensteinSubspace_range_cuspToModFormCharSpace (N := 11) 1)
  refine ⟨hM, hS, ?_⟩
  omega

end TauCeti.Examples.TrivialNebentypus
