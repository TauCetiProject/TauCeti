/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn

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
  {E : ExactStructure C} {I : Type*} {F : I → C} {s : Set I} {X : C}

/-- A nonzero filtered object surjects onto an allowed factor. -/
theorem hasFiniteFlag.exists_epi_ofObjOn (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F s) X)
    (hx : ¬ IsZero X) : ∃ i ∈ s, ∃ f : X ⟶ F i, Epi f := by
  revert hx
  refine h.induction_on (motive := fun X ↦ ¬ IsZero X → ∃ i ∈ s, ∃ f : X ⟶ F i, Epi f)
    (fun hz hn ↦ (hn hz).elim) ?_
  · intro S hS _ hY _
    obtain ⟨i, hi, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff F).mp hY
    have := (E.isKernelCokernelPair S hS).epi_g
    exact ⟨i, hi, S.g ≫ e.hom, inferInstance⟩

/-- A nonzero filtered object contains an allowed factor as a subobject. -/
theorem hasFiniteFlag.exists_mono_ofObjOn (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F s) X)
    (hx : ¬ IsZero X) : ∃ i ∈ s, ∃ f : F i ⟶ X, Mono f := by
  revert hx
  refine h.induction_on (motive := fun X ↦ ¬ IsZero X → ∃ i ∈ s, ∃ f : F i ⟶ X, Mono f)
    (fun hz hn ↦ (hn hz).elim) ?_
  · intro S hS ih hY _
    have hp := E.isKernelCokernelPair S hS
    by_cases hz : IsZero S.X₁
    · have : IsIso S.g :=
        CokernelCofork.IsColimit.isIso_π _ hp.gIsCokernel (hz.eq_of_src _ _)
      obtain ⟨i, hi, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff F).mp hY
      exact ⟨i, hi, e.inv ≫ inv S.g, inferInstance⟩
    · obtain ⟨i, hi, f, hf⟩ := ih hz
      have := hp.mono_f
      exact ⟨i, hi, f ≫ S.f, inferInstance⟩

end TauCeti.ExactStructure
