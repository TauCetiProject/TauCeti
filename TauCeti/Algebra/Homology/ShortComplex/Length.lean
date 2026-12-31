/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import TauCeti.CategoryTheory.Abelian.Length

/-!
# The length of the homology of a short complex

In an abelian category, the homology of a short complex `X₁ ⟶ X₂ ⟶ X₃` is at most as long as `X₂`.
If `X₂` has finite length, equality holds exactly when both maps vanish.

## Main results

* `CategoryTheory.ShortComplex.length_homology_le_length_X₂`: the inequality.
* `CategoryTheory.ShortComplex.length_homology_eq_length_X₂_iff`: the case of equality.
-/

public section

open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

namespace CategoryTheory.ShortComplex

variable (S : ShortComplex C)

/-- The homology of a short complex is at most as long as its middle term. -/
theorem length_homology_le_length_X₂ : length S.homology ≤ length S.X₂ :=
  (length_le_of_epi S.homologyπ).trans (length_le_of_mono S.iCycles)

/-- The homology of a short complex is as long as a middle term of finite length exactly when both
maps vanish. -/
theorem length_homology_eq_length_X₂_iff (hS : length S.X₂ ≠ ⊤) :
    length S.homology = length S.X₂ ↔ S.f = 0 ∧ S.g = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ ?_⟩
  · have hπ := length_le_of_epi S.homologyπ
    have hi : length S.cycles = length S.X₂ := (length_le_of_mono S.iCycles).antisymm (h ▸ hπ)
    have := isIso_of_mono_of_length_eq S.iCycles hi (hi ▸ hS)
    have := isIso_of_epi_of_length_eq S.homologyπ (hi.trans h.symm) (h ▸ hS)
    have h0 : S.toCycles = 0 := (cancel_mono S.homologyπ).1
      (S.toCycles_comp_homologyπ.trans Limits.zero_comp.symm)
    exact ⟨by rw [← S.toCycles_i, h0, Limits.zero_comp],
      (cancel_epi S.iCycles).1 (S.iCycles_g.trans Limits.comp_zero.symm)⟩
  · exact ((S.asIsoHomologyπ hf).symm ≪≫ S.cyclesIsoX₂ hg).length_eq

end CategoryTheory.ShortComplex
