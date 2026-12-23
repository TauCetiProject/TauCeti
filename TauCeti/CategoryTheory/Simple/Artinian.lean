/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import TauCeti.CategoryTheory.Simple.Classes

/-!
# Simple quotients of Artinian objects

Passing to the kernel of an epimorphism onto a simple object loses at most one
isomorphism class of simple quotients. The descending chain condition thus makes the
set of these classes finite.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An Artinian object has only finitely many simple quotients up to isomorphism. -/
theorem finite_simpleQuotients (X : C) [IsArtinianObject X] :
    {S : SimpleClasses C | ∃ p : X ⟶ S.repr, Epi p}.Finite := by
  suffices ∀ (T : Subobject X) (Y : C) (i : Y ⟶ X) [Mono i], T = Subobject.mk i →
      {S : SimpleClasses C | ∃ p : Y ⟶ S.repr, Epi p}.Finite from this _ X (𝟙 X) rfl
  intro T
  induction T using WellFounded.induction (wellFounded_lt (α := Subobject X)) with
  | h T ih =>
    rintro Y i hi rfl
    by_cases h : ∃ (S : SimpleClasses C) (p : Y ⟶ S.repr), Epi p
    · obtain ⟨S, p, hp⟩ := h
      have hne : p ≠ 0 := fun h ↦ Simple.not_isZero S.repr (IsZero.of_epi_eq_zero p h)
      have hlt : Subobject.mk (kernel.ι p ≫ i) < Subobject.mk i :=
        Subobject.mk_lt_mk_of_comm _ rfl (kernel_not_iso_of_ne_zero hne)
      refine ((ih _ hlt _ _ rfl).insert S).subset ?_
      rintro U ⟨q, hq⟩
      by_cases hUS : U = S
      · exact Or.inl hUS
      -- If the restriction vanishes, the quotient factors through S.
      refine Or.inr ⟨kernel.ι p ≫ q, epi_of_ne_zero_to_simple fun hq' ↦ ?_⟩
      have hz := SimpleClasses.homOrthogonal_repr.eq_zero (Ne.symm hUS)
        (Abelian.epiDesc p q hq')
      apply Simple.not_isZero U.repr
      exact IsZero.of_epi_eq_zero q (by rw [← Abelian.comp_epiDesc p q hq', hz, comp_zero])
    · exact Set.finite_empty.subset fun S hS ↦ h ⟨S, hS⟩

end TauCeti
