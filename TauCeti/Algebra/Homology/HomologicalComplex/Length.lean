/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.CategoryTheory.Abelian.Length

/-!
# The length of homology

In an abelian category, the homology of a short complex `X₁ ⟶ X₂ ⟶ X₃` is at most as long as `X₂`.
If `X₂` has finite length, equality holds exactly when both maps vanish. The same follows for the
homology of a homological complex in a fixed degree.

## Main results

* `CategoryTheory.ShortComplex.length_homology_le_length_X₂` and
  `CategoryTheory.ShortComplex.length_homology_eq_length_X₂_iff`: the case of short complexes.
* `HomologicalComplex.length_homology_le_length_X` and
  `HomologicalComplex.length_homology_eq_length_X_iff`: the case of homological complexes.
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
  · have := S.isIso_homologyπ hf
    have := S.isIso_iCycles hg
    exact (asIso S.homologyπ).length_eq.symm.trans (asIso S.iCycles).length_eq

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι)

/-- The homology of a complex is at most as long as the term of the complex. -/
theorem length_homology_le_length_X : length (K.homology i) ≤ length (K.X i) :=
  (K.sc i).length_homology_le_length_X₂

/-- The homology of a complex is as long as a term of finite length exactly when the differentials
into and out of this term vanish. -/
theorem length_homology_eq_length_X_iff (hK : length (K.X i) ≠ ⊤) :
    length (K.homology i) = length (K.X i) ↔ K.dTo i = 0 ∧ K.dFrom i = 0 :=
  -- the maps of `K.sc i` are by definition `K.dTo i` and `K.dFrom i`
  (K.sc i).length_homology_eq_length_X₂_iff hK

end HomologicalComplex
