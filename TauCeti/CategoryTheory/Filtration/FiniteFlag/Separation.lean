/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal
import TauCeti.CategoryTheory.Exact.YonedaExt.LongExact

/-!
# Separating two classes of factors in a finite flag

If extensions with quotient in `P` and kernel in `Q` split, a flag with factors in
either class can be arranged with all the `P` factors in a subobject and all the
`Q` factors in the quotient. The proof uses the Noether conflations twice, avoiding
a choice of ordering of the individual factors.

This gives the separation step of J. E. Pérez Terrazas, *A note on homological systems*,
arXiv:2105.02355 (2021), Propositions 0.6–0.7, for any exact structure.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P Q : ObjectProperty C} {X Y Z : C}

/-- Splitting against each factor suffices for splitting against the whole filtered kernel. -/
theorem hasFiniteFlag.nonempty_splitting (hX : E.hasFiniteFlag Q X)
    (hs : ∀ {A B : C} {i : A ⟶ B} {p : B ⟶ Z} {w : i ≫ p = 0},
      E.Conflation (ShortComplex.mk i p w) → Q A → Nonempty (ShortComplex.mk i p w).Splitting)
    {i : X ⟶ Y} {p : Y ⟶ Z} {w : i ≫ p = 0} (h : E.Conflation (ShortComplex.mk i p w)) :
    Nonempty (ShortComplex.mk i p w).Splitting := by
  have hv : ∀ ξ : E.Ext1 Z X, ξ = 0 := by
    refine hX.induction_on (motive := fun A ↦ ∀ ξ : E.Ext1 Z A, ξ = 0) ?_ ?_
    · intro A hA ξ
      rw [← ξ.pushout_id, hA.eq_of_src (𝟙 A) 0, Ext1.pushout_zero]
    · intro S hS ih h₃ ξ
      have hz : ∀ ζ : E.Ext1 Z S.X₃, ζ = 0 := by
        intro ζ
        induction ζ using Ext1.induction with
        | h e =>
          obtain ⟨s⟩ := hs e.conflation h₃
          exact (Ext1.mk_eq_zero_iff_isSplitEpi e).mpr s.isSplitEpi_g
      let e : E.Extension S.X₃ S.X₁ := ⟨S.X₂, S.f, S.g, S.zero, hS⟩
      obtain ⟨η, he⟩ :=
        (Ext1.pushout_g_eq_zero_iff (W := Z) e ξ).mp (hz (ξ.pushout S.g))
      rw [← he, ih η, Ext1.zero_pushout]
  let e : E.Extension Z X := ⟨Y, i, p, w, h⟩
  have : IsSplitEpi p := (Ext1.mk_eq_zero_iff_isSplitEpi e).mp (hv (Ext1.mk e))
  exact ⟨(E.isKernelCokernelPair _ h).splittingOfSection (section_ p) (IsSplitEpi.id p)⟩

/-- If every conflation with quotient in `P` and kernel in `Q` splits, an object filtered
by `P ⊔ Q` is the middle term of a conflation with a `P`-filtered kernel and a
`Q`-filtered quotient. -/
theorem hasFiniteFlag.exists_conflation_of_sup (hX : E.hasFiniteFlag (P ⊔ Q) X)
    (hs : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₃ → Q S.X₁ → Nonempty S.Splitting) :
    ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p w) ∧ E.hasFiniteFlag P A ∧ E.hasFiniteFlag Q B := by
  refine hX.induction_on (motive := fun Y ↦ ∃ (A B : C) (i : A ⟶ Y) (p : Y ⟶ B)
    (w : i ≫ p = 0), E.Conflation (ShortComplex.mk i p w) ∧
      E.hasFiniteFlag P A ∧ E.hasFiniteFlag Q B) ?_ ?_
  · intro Y hY
    refine ⟨Y, Y, 𝟙 Y, 0, by simp, E.conflation_of_splitting ?_,
      (E.hasFiniteFlag P).prop_of_isZero hY, (E.hasFiniteFlag Q).prop_of_isZero hY⟩
    exact ShortComplex.Splitting.ofIsIsoOfIsZero _ (inferInstanceAs (IsIso (𝟙 Y))) hY
  · rintro S hS ⟨A, B, i, p, w, h, hA, hB⟩ h₃
    obtain ⟨D, c, a, b, hc, hb, h₁, h₂, -, -⟩ := E.exists_conflation_comp h hS
    rcases h₃ with hP | hQ
    · obtain ⟨s⟩ := hB.nonempty_splitting (fun h' ↦ hs h' hP) h₂
      have t : (ShortComplex.mk s.s s.r s.s_r).Splitting :=
        ⟨b, a, s.s_g, s.f_r, (add_comm _ _).trans s.id⟩
      obtain ⟨U, d, u, v, hd, _, h₄, h₅, -, -⟩ :=
        E.exists_conflation_comp' (E.conflation_of_splitting t) h₁
      exact ⟨U, B, d, _, hd, h₄, (E.isExtensionClosed_hasFiniteFlag P).prop_X₂ h₅ hA
        (E.le_hasFiniteFlag P _ hP), hB⟩
    · exact ⟨A, D, _, c, hc, h₁, hA, (E.isExtensionClosed_hasFiniteFlag Q).prop_X₂ h₂ hB
        (E.le_hasFiniteFlag Q _ hQ)⟩

end TauCeti.ExactStructure
