/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor

/-!
# End factors of finite flags

For a nonzero filtered object, the final factor gives an admissible quotient and the initial
factor gives an admissible subobject. For a family of factors we can take the target or source
to be an actual member of the family, even when factors are specified up to isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {I : Type*} {F : I → C} {s : Set I} {X : C}

/-- A nonzero filtered object admits a deflation onto an allowed factor. -/
theorem hasFiniteFlag.exists_isDeflation (h : E.hasFiniteFlag P X)
    (hx : ¬ IsZero X) : ∃ Y, P Y ∧ ∃ f : X ⟶ Y, E.IsDeflation f := by
  revert hx
  refine h.induction_on (motive := fun X ↦
    ¬ IsZero X → ∃ Y, P Y ∧ ∃ f : X ⟶ Y, E.IsDeflation f)
    (fun hz hn ↦ (hn hz).elim) ?_
  · intro S hS _ hY _
    exact ⟨S.X₃, hY, S.g, E.isDeflation_g hS⟩

/-- A nonzero filtered object contains an allowed factor as an admissible subobject. -/
theorem hasFiniteFlag.exists_isInflation (h : E.hasFiniteFlag P X)
    (hx : ¬ IsZero X) : ∃ Y, P Y ∧ ∃ f : Y ⟶ X, E.IsInflation f := by
  have ho := (hasFiniteFlag_op_iff (X := Opposite.op X)).mpr h
  obtain ⟨Y, hY, f, hf⟩ := ho.exists_isDeflation (fun hz ↦ hx hz.unop)
  exact ⟨Y.unop, (P.op_iff Y).mp hY, f.unop, (E.op_isDeflation_iff f).mp hf⟩

/-- A nonzero filtered object admits a deflation onto an allowed factor. -/
theorem hasFiniteFlag.exists_isDeflation_ofObjOn
    (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F s) X)
    (hx : ¬ IsZero X) : ∃ i ∈ s, ∃ f : X ⟶ F i, E.IsDeflation f := by
  obtain ⟨Y, hY, f, hf⟩ := h.exists_isDeflation hx
  obtain ⟨i, hi, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff F).mp hY
  exact ⟨i, hi, f ≫ e.hom, E.isDeflation_comp _ _ hf (E.isDeflation_of_isIso _)⟩

/-- A nonzero filtered object contains an allowed factor as an admissible subobject. -/
theorem hasFiniteFlag.exists_isInflation_ofObjOn
    (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F s) X)
    (hx : ¬ IsZero X) : ∃ i ∈ s, ∃ f : F i ⟶ X, E.IsInflation f := by
  obtain ⟨Y, hY, f, hf⟩ := h.exists_isInflation hx
  obtain ⟨i, hi, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff F).mp hY
  exact ⟨i, hi, e.inv ≫ f, E.isInflation_comp _ _ (E.isInflation_of_isIso _) hf⟩

end TauCeti.ExactStructure
