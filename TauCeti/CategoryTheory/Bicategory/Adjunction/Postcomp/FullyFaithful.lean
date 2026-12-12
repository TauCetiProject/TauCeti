/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Fully faithful postcomposition by a left adjoint

For a bicategorical adjunction `adj : f ⊣ g`, its unit is invertible exactly when
postcomposition by `f` is fully faithful on every hom-category. It suffices to test the
hom-category whose source is the domain of `f`.

This is the representable criterion used to recognize inclusions from companion–conjoint
adjunctions: test invertibility of the unit by checking full faithfulness of postcomposition
with the companion on the hom-category out of the companion's domain.

For the ordinary categorical criteria, see Mathlib's
`CategoryTheory.Adjunction.fullyFaithfulLOfIsIsoUnit` and
`CategoryTheory.Adjunction.unit_isIso_of_L_fully_faithful`.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}
  {f : a ⟶ b} {g : b ⟶ a}

/-- An invertible bicategorical unit gives invertible units on all hom-categories. -/
instance isIso_postcomp_unit (adj : f ⊣ g) [IsIso adj.unit] (c : B) :
    IsIso (adj.postcomp c).unit := by
  have (p : c ⟶ a) : IsIso ((adj.postcomp c).unit.app p) := by
    -- Normalize the component's functor object maps so instance search sees its endpoints.
    rw [postcomp_unit_app]
    dsimp only [Bicategory.postcomp, Functor.id_obj, Functor.comp_obj]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- Full faithfulness of postcomposition by `f` from `a ⟶ a` to `a ⟶ b` implies
invertibility of `adj.unit`. -/
theorem isIso_unit_of_fullyFaithful_postcomp (adj : f ⊣ g)
    [(Bicategory.postcomp a f).Full] [(Bicategory.postcomp a f).Faithful] :
    IsIso adj.unit := by
  have h : IsIso ((adj.postcomp a).unit.app (𝟙 a)) := inferInstance
  -- The component's endpoints are expressed using the postcomposition functor's object map.
  rw [postcomp_unit_app] at h
  dsimp only [Bicategory.postcomp, Functor.id_obj, Functor.comp_obj] at h
  have : IsIso ((𝟙 a) ◁ adj.unit) :=
    (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp h)
  rw [id_whiskerLeft_symm adj.unit]
  infer_instance

/-- A bicategorical adjunction has invertible unit exactly when its left adjoint induces
fully faithful postcomposition functors on every hom-category. -/
theorem isIso_unit_iff_fullyFaithful_postcomp (adj : f ⊣ g) :
    IsIso adj.unit ↔ ∀ c : B, Nonempty (Bicategory.postcomp c f).FullyFaithful := by
  constructor
  · intro h c
    exact ⟨(adj.postcomp c).fullyFaithfulLOfIsIsoUnit⟩
  · intro h
    obtain ⟨hf⟩ := h a
    let := hf.full
    let := hf.faithful
    exact adj.isIso_unit_of_fullyFaithful_postcomp

end CategoryTheory.Bicategory.Adjunction
