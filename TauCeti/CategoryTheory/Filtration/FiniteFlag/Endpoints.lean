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

For a nonzero filtered object, the final factor gives a quotient and the initial
factor gives a subobject. For a family of factors we can take the target or source
to be an actual member of the family, even when factors are specified up to isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {I : Type*} {F : I → C} {s : Set I} {X : C}

/-- A nonzero filtered object surjects onto an allowed factor. -/
theorem hasFiniteFlag.exists_epi (h : E.hasFiniteFlag P X)
    (hx : ¬ IsZero X) : ∃ Y, P Y ∧ ∃ f : X ⟶ Y, Epi f := by
  revert hx
  refine h.induction_on (motive := fun X ↦ ¬ IsZero X → ∃ Y, P Y ∧ ∃ f : X ⟶ Y, Epi f)
    (fun hz hn ↦ (hn hz).elim) ?_
  · intro S hS _ hY _
    have := (E.isKernelCokernelPair S hS).epi_g
    exact ⟨S.X₃, hY, S.g, inferInstance⟩

/-- A nonzero filtered object contains an allowed factor as a subobject. -/
theorem hasFiniteFlag.exists_mono (h : E.hasFiniteFlag P X)
    (hx : ¬ IsZero X) : ∃ Y, P Y ∧ ∃ f : Y ⟶ X, Mono f := by
  have ho := (hasFiniteFlag_op_iff (X := Opposite.op X)).mpr h
  obtain ⟨Y, hY, f, hf⟩ := ho.exists_epi (fun hz ↦ hx hz.unop)
  exact ⟨Y.unop, (P.op_iff Y).mp hY, f.unop, inferInstance⟩

/-- A nonzero filtered object surjects onto an allowed factor. -/
theorem hasFiniteFlag.exists_epi_ofObjOn (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F s) X)
    (hx : ¬ IsZero X) : ∃ i ∈ s, ∃ f : X ⟶ F i, Epi f := by
  obtain ⟨Y, hY, f, hf⟩ := h.exists_epi hx
  obtain ⟨i, hi, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff F).mp hY
  exact ⟨i, hi, f ≫ e.hom, inferInstance⟩

/-- A nonzero filtered object contains an allowed factor as a subobject. -/
theorem hasFiniteFlag.exists_mono_ofObjOn (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F s) X)
    (hx : ¬ IsZero X) : ∃ i ∈ s, ∃ f : F i ⟶ X, Mono f := by
  obtain ⟨Y, hY, f, hf⟩ := h.exists_mono hx
  obtain ⟨i, hi, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff F).mp hY
  exact ⟨i, hi, e.inv ≫ f, inferInstance⟩

end TauCeti.ExactStructure
