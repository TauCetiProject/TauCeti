/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Injective.Envelope
public import TauCeti.CategoryTheory.Abelian.Projective.Cover

/-!
# Detecting simple subquotients by covers and envelopes

A nonzero map to an essential extension of a simple object detects the same
subquotient as a nonzero map from its projective cover when the extension is injective.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C] {S P J M : C} [Simple S] [Projective P]
  {π : P ⟶ S} {u : S ⟶ J}

/-- Detection by a map to an essential extension only requires projectivity on the
source side. The target need not be injective. -/
theorem IsEssentialMono.exists_ne_zero_of_epi (hu : IsEssentialMono u) (π : P ⟶ S)
    [Epi π] {g : M ⟶ J} (hg : g ≠ 0) : ∃ f : P ⟶ M, f ≠ 0 := by
  obtain ⟨p, -, hp⟩ := hu.exists_comp_eq_of_mono _ (image_ne_zero_of_ne_zero hg)
  have := hp.mono
  obtain ⟨f, hf⟩ := Projective.factors (π ≫ p) (factorThruImage g)
  exact ⟨f, fun e ↦ Simple.not_isZero S (IsZero.of_epi_eq_zero π
    (zero_of_comp_mono p (by rw [← hf, e, zero_comp])))⟩

omit [Projective P] in
/-- Given an essential epimorphism from `P` onto a simple object `S`, a nonzero map
from `P` to `M` gives a nonzero map from `M` to every injective object containing `S`. -/
theorem IsEssentialEpi.exists_ne_zero_of_mono [Injective J] (hπ : IsEssentialEpi π)
    (u : S ⟶ J) [Mono u] (h : ∃ f : P ⟶ M, f ≠ 0) : ∃ g : M ⟶ J, g ≠ 0 := by
  obtain ⟨f, hf⟩ := h
  have hn : factorThruImage f ≠ 0 := fun e ↦ hf (by rw [← image.fac f, e, zero_comp])
  obtain ⟨b, -, hb⟩ := hπ.exists_comp_eq_of_epi _ hn
  have := hb.epi
  obtain ⟨g, hg⟩ := Injective.factors (b ≫ u) (image.ι f)
  exact ⟨g, fun e ↦ Simple.not_isZero S
    (IsZero.of_epi_eq_zero b (zero_of_comp_mono u (by rw [← hg, e, comp_zero])))⟩

/-- A projective cover and an injective envelope of the same simple detect the same
objects by nonvanishing of Hom. -/
theorem IsEssentialEpi.exists_ne_zero_iff_of_isEssentialMono [Injective J]
    (hπ : IsEssentialEpi π) (hu : IsEssentialMono u) :
    (∃ f : P ⟶ M, f ≠ 0) ↔ ∃ g : M ⟶ J, g ≠ 0 := by
  have := hπ.epi
  have := hu.mono
  exact ⟨hπ.exists_ne_zero_of_mono u, fun ⟨_, hg⟩ ↦ hu.exists_ne_zero_of_epi π hg⟩

end TauCeti
