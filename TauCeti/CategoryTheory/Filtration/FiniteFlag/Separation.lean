/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure

/-!
# Separating two classes of factors in a finite flag

If extensions with quotient in `P` and kernel in `Q` split, a flag with factors in
either class can be arranged with all the `P` factors in a subobject and all the
`Q` factors in the quotient. The proof uses the Noether conflations twice, avoiding
a choice of ordering of the individual factors. If all maps from `P` to `Q`
vanish, the separation is functorial.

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
  refine hX.induction_on (motive := fun A ↦ ∀ {B : C} {j : A ⟶ B} {q : B ⟶ Z}
    {v : j ≫ q = 0}, E.Conflation (ShortComplex.mk j q v) →
      Nonempty (ShortComplex.mk j q v).Splitting) ?_ ?_ h
  · intro A hA B j q v hv
    have pair := E.isKernelCokernelPair _ hv
    let s := pair.desc (𝟙 B) (hA.eq_of_src _ _)
    have hq : q ≫ s = 𝟙 B := pair.g_desc _ _
    have : Epi q := pair.epi_g
    refine ⟨pair.splittingOfSection s ?_⟩
    dsimp only
    rw [← cancel_epi q, ← assoc, hq, id_comp, comp_id]
  · intro S hS ih h₃ B j q v hv
    obtain ⟨D, c, a, b, hc, hb, h₁, h₂, -, eq⟩ := E.exists_conflation_comp hS hv
    obtain ⟨s⟩ := hs h₂ h₃
    have := E.hasPullbacks_deflations.hasPullback s.s (E.isDeflation_g h₁)
    have sq := IsPullback.of_hasPullback c s.s
    have hp := E.conflation_baseChange h₁ sq
    rw [baseChange_def] at hp
    obtain ⟨t⟩ := ih hp
    refine ⟨(E.isKernelCokernelPair _ hv).splittingOfSection (t.s ≫ pullback.fst c s.s) ?_⟩
    dsimp only
    have ht := t.s_g
    dsimp only at ht
    rw [← eq, assoc, ← assoc (pullback.fst ..), sq.w, assoc, ← assoc, ht, id_comp]
    exact s.s_g

/-- If all maps from `P` factors to `Q` factors vanish, every map from a
`P`-filtered object to a `Q`-filtered object vanishes. -/
theorem hasFiniteFlag.hom_eq_zero_of_factors (hX : E.hasFiniteFlag P X)
    (hY : E.hasFiniteFlag Q Y) (ho : ∀ ⦃A B : C⦄, P A → Q B → ∀ f : A ⟶ B, f = 0)
    (f : X ⟶ Y) : f = 0 := by
  refine hX.induction_on (motive := fun A ↦ ∀ g : A ⟶ Y, g = 0)
    (fun h g ↦ h.eq_of_src g 0) ?_ f
  intro S hS ih h₃ g
  have pair := E.isKernelCokernelPair _ hS
  have hf := ih (S.f ≫ g)
  rw [← pair.g_desc g hf]
  suffices ∀ k : S.X₃ ⟶ Y, k = 0 by rw [this (pair.desc g hf), comp_zero]
  refine hY.induction_on (motive := fun B ↦ ∀ k : S.X₃ ⟶ B, k = 0)
    (fun h k ↦ h.eq_of_tgt k 0) ?_
  intro T hT ih' h₃' k
  have pair' := E.isKernelCokernelPair _ hT
  rw [← pair'.lift_f k (ho h₃ h₃' _), ih' (pair'.lift k (ho h₃ h₃' _)), zero_comp]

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

/-- Every map of middle terms extends uniquely to a morphism of conflations
when the source kernel is filtered by `P`, the target quotient is filtered by
`Q`, and all maps from `P` factors to `Q` factors vanish. -/
theorem existsUnique_hom_of_hasFiniteFlag {S T : ShortComplex C}
    (hS : E.Conflation S) (hT : E.Conflation T)
    (h₁ : E.hasFiniteFlag P S.X₁) (h₃ : E.hasFiniteFlag Q T.X₃)
    (ho : ∀ ⦃A B : C⦄, P A → Q B → ∀ f : A ⟶ B, f = 0)
    (f : S.X₂ ⟶ T.X₂) : ∃! φ : S ⟶ T, φ.τ₂ = f :=
  (E.isKernelCokernelPair _ hS).existsUnique_hom_of_comp_eq_zero
    (E.isKernelCokernelPair _ hT) f (h₁.hom_eq_zero_of_factors h₃ ho _)

end TauCeti.ExactStructure
