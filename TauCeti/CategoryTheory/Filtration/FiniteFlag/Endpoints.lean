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

The last nonzero factor of a flag gives an admissible quotient with filtered kernel.
Dually, a nonzero filtered object has an admissible subobject among its allowed factors.
For a family of factors we can take the target or source to be an actual member of the
family, even when factors are specified up to isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {I : Type*} {F : I → C} {s : Set I} {X : C}

/-- The last nonzero factor of a finite flag is an admissible quotient with filtered kernel.
The allowed factors may include zero objects. -/
theorem hasFiniteFlag.exists_conflation (h : E.hasFiniteFlag P X) (hx : ¬ IsZero X) :
    ∃ Y, P Y ∧ ¬ IsZero Y ∧ ∃ (K : C) (i : K ⟶ X) (p : X ⟶ Y) (w : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p w) ∧ E.hasFiniteFlag P K := by
  -- Discard all zero factors before taking the last step. Zero has an empty flag.
  let Q : ObjectProperty C := fun Y ↦ P Y ∧ ¬ IsZero Y
  have hf : E.hasFiniteFlag Q X := by
    refine hasFiniteFlag_le (E.isExtensionClosed_hasFiniteFlag Q) ?_ X h
    intro Y hY
    by_cases hz : IsZero Y
    · exact (E.hasFiniteFlag Q).prop_of_isZero hz
    · exact E.le_hasFiniteFlag Q _ ⟨hY, hz⟩
  -- Keep the flag on the preceding term as part of the induction hypothesis.
  clear h
  revert hx
  refine And.right (a := E.hasFiniteFlag P X) ?_
  refine hf.induction_on ?_ ?_
  · intro Z hz
    exact ⟨(E.hasFiniteFlag P).prop_of_isZero hz, fun hn ↦ (hn hz).elim⟩
  rintro S hS ⟨hK, -⟩ ⟨hY, hn⟩
  exact ⟨(E.isExtensionClosed_hasFiniteFlag P).prop_X₂ hS hK (E.le_hasFiniteFlag P _ hY),
    fun _ ↦ ⟨S.X₃, hY, hn, S.X₁, S.f, S.g, S.zero, hS, hK⟩⟩

/-- A nonzero filtered object admits a deflation onto an allowed factor. -/
theorem hasFiniteFlag.exists_isDeflation (h : E.hasFiniteFlag P X)
    (hx : ¬ IsZero X) : ∃ Y, P Y ∧ ∃ f : X ⟶ Y, E.IsDeflation f := by
  obtain ⟨Y, hY, -, K, i, p, w, hS, -⟩ := h.exists_conflation hx
  exact ⟨Y, hY, p, E.isDeflation_g hS⟩

/-- A nonzero filtered object contains an allowed factor as an admissible subobject. -/
theorem hasFiniteFlag.exists_isInflation (h : E.hasFiniteFlag P X)
    (hx : ¬ IsZero X) : ∃ Y, P Y ∧ ∃ f : Y ⟶ X, E.IsInflation f := by
  have ho := (hasFiniteFlag_op_iff (X := Opposite.op X)).mpr h
  obtain ⟨Y, hY, f, hf⟩ := ho.exists_isDeflation (fun hz ↦ hx hz.unop)
  exact ⟨Y.unop, (P.op_iff Y).mp hY, f.unop, (E.op_isDeflation_iff f).mp hf⟩

/-- The final nonzero quotient can be chosen in the given family, with filtered kernel. -/
theorem hasFiniteFlag.exists_conflation_ofObjOn
    (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F s) X) (hx : ¬ IsZero X) :
    ∃ j ∈ s, ¬ IsZero (F j) ∧ ∃ (K : C) (i : K ⟶ X) (p : X ⟶ F j) (w : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p w) ∧ E.hasFiniteFlag (ObjectProperty.ofObjOn F s) K := by
  obtain ⟨Y, hY, hn, K, i, p, w, hS, hK⟩ := h.exists_conflation hx
  obtain ⟨j, hj, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff F).mp hY
  refine ⟨j, hj, fun hz ↦ hn (hz.of_iso e), K, i, p ≫ e.hom,
    by rw [← Category.assoc, w, zero_comp], ?_, hK⟩
  exact E.conflation_of_iso (S := ShortComplex.mk i p w)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)) hS

/-- A nonzero filtered object admits a deflation onto an allowed factor. -/
theorem hasFiniteFlag.exists_isDeflation_ofObjOn
    (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F s) X)
    (hx : ¬ IsZero X) : ∃ i ∈ s, ∃ f : X ⟶ F i, E.IsDeflation f := by
  obtain ⟨j, hj, -, K, i, p, w, hS, -⟩ := h.exists_conflation_ofObjOn hx
  exact ⟨j, hj, p, E.isDeflation_g hS⟩

/-- A nonzero filtered object contains an allowed factor as an admissible subobject. -/
theorem hasFiniteFlag.exists_isInflation_ofObjOn
    (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F s) X)
    (hx : ¬ IsZero X) : ∃ i ∈ s, ∃ f : F i ⟶ X, E.IsInflation f := by
  obtain ⟨Y, hY, f, hf⟩ := h.exists_isInflation hx
  obtain ⟨i, hi, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff F).mp hY
  exact ⟨i, hi, e.inv ≫ f, E.isInflation_comp _ _ (E.isInflation_of_isIso _) hf⟩

section Abelian

variable {A : Type*} [Category* A] [Abelian A] {V : I → A} {M : A}

/-- A nonzero filtered object in an abelian category surjects onto a nonzero member of
the family with filtered kernel. -/
theorem filteredBy.exists_epi (h : filteredBy V s M) (hm : ¬ IsZero M) :
    ∃ j ∈ s, ¬ IsZero (V j) ∧ ∃ q : M ⟶ V j, Epi q ∧ filteredBy V s (kernel q) := by
  obtain ⟨j, hj, hn, K, i, q, w, hS, hK⟩ := h.exists_conflation_ofObjOn hm
  have hs := (abelian_conflation _).mp hS
  let e := hs.fIsKernel.conePointUniqueUpToIso (kernelIsKernel q)
  exact ⟨j, hj, hn, q, hs.epi_g, (filteredBy V s).prop_of_iso e hK⟩

/-- The final nonzero factor has label `i` if, for every other possible label `j`,
the nonzero factor `V j` maps nontrivially to a test object `L j` receiving only the zero
map from the source. -/
theorem filteredBy.exists_epi_of_hom_eq_zero (h : filteredBy V s M) (hm : ¬ IsZero M)
    (i : I) {L : I → A} (hz : ∀ j ∈ s, i ≠ j → ∀ f : M ⟶ L j, f = 0)
    (hp : ∀ j ∈ s, i ≠ j → ¬ IsZero (V j) → ∃ p : V j ⟶ L j, p ≠ 0) :
    i ∈ s ∧ ¬ IsZero (V i) ∧ ∃ q : M ⟶ V i, Epi q ∧ filteredBy V s (kernel q) := by
  obtain ⟨j, hj, hn, q, hq, hk⟩ := h.exists_epi hm
  have hij : i = j := by
    by_contra hne
    obtain ⟨p, hp⟩ := hp j hj hne hn
    exact hp ((comp_eq_zero_iff_of_epi q).mp (hz j hj hne (q ≫ p)))
  subst j
  exact ⟨hj, hn, q, hq, hk⟩

end Abelian

end TauCeti.ExactStructure
