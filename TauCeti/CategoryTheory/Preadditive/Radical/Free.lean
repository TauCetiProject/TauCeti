/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Free
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
public import TauCeti.CategoryTheory.Preadditive.VonNeumannRegular

/-!
# The radical of the linearization of a preorder

Let `α` be a preorder. Over any commutative ring `R`, a morphism `X ⟶ Y` of `Free R α` is
radical when it vanishes or `Y ≤ X` fails (`TauCeti.mem_jacobsonRadical_free_of_imp`): there is
then no nonzero morphism `Y ⟶ X` to compose it with. In particular the embedded arrow `X ⟶ Y` of a
strict inequality `X < Y` is radical (`TauCeti.embedding_map_mem_jacobsonRadical_free`). As the
radical of a von Neumann regular category vanishes, `Free R α` is not von Neumann regular as soon
as `α` has elements `X < Y` and `R` is nontrivial
(`TauCeti.not_isVonNeumannRegularCategory_free`).

Over a field `k` the converse holds, so the radical of `Free k α` consists exactly of the
morphisms `X ⟶ Y` that vanish or for which `Y ≤ X` fails
(`TauCeti.mem_jacobsonRadical_free_iff`), and a nonzero radical morphism `X ⟶ Y` forces `X < Y`
(`TauCeti.lt_of_mem_jacobsonRadical_free`).
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

section CommRing

variable (R : Type*) [CommRing R] {α : Type u} [Preorder α]

/-- A morphism `X ⟶ Y` of the linearization of a preorder that vanishes whenever `Y ≤ X` is
radical. -/
theorem mem_jacobsonRadical_free_of_imp {X Y : α}
    {f : (Free.embedding R α).obj X ⟶ (Free.embedding R α).obj Y} (h : Y ≤ X → f = 0) :
    f ∈ jacobsonRadical ((Free.embedding R α).obj X) ((Free.embedding R α).obj Y) := by
  refine mem_jacobsonRadical_iff_isIso_id_sub_comp_right.2 fun g ↦ ?_
  -- There is no nonzero morphism `Y ⟶ X` unless `f` vanishes.
  have : f ≫ g = 0 := by
    by_cases hg : g = 0
    · rw [hg, comp_zero]
    · rw [h (Free.le_of_ne_zero R hg), zero_comp]
  rw [this, sub_zero]
  infer_instance

/-- The embedded arrow `X ⟶ Y` of a strict inequality `X < Y` is radical in the linearization of
a preorder. -/
theorem embedding_map_mem_jacobsonRadical_free {X Y : α} (h : X < Y) :
    (Free.embedding R α).map (homOfLE h.le) ∈
      jacobsonRadical ((Free.embedding R α).obj X) ((Free.embedding R α).obj Y) :=
  mem_jacobsonRadical_free_of_imp R fun hYX ↦ absurd hYX h.not_ge

/-- The linearization of a preorder with elements `a < b` over a nontrivial ring is not von
Neumann regular: the embedded arrow `a ⟶ b` is a nonzero radical morphism. -/
theorem not_isVonNeumannRegularCategory_free [Nontrivial R] {a b : α} (hab : a < b) :
    ¬ IsVonNeumannRegularCategory (Free R α) := fun _ ↦
  Free.embedding_map_ne_zero R _ <| by
    have h := embedding_map_mem_jacobsonRadical_free R hab
    rwa [IsVonNeumannRegularCategory.jacobsonRadical_eq_bot, AddSubgroup.mem_bot] at h

end CommRing

variable (k : Type*) [Field k] {α : Type u} [Preorder α]

/-- **The radical of the linearization of a preorder** consists of the morphisms `X ⟶ Y` that
vanish or for which `Y ≤ X` fails. For a partial order, the radical morphisms are those between
distinct objects together with zero. -/
theorem mem_jacobsonRadical_free_iff {X Y : α}
    (f : (Free.embedding k α).obj X ⟶ (Free.embedding k α).obj Y) :
    f ∈ jacobsonRadical ((Free.embedding k α).obj X) ((Free.embedding k α).obj Y) ↔
      (Y ≤ X → f = 0) := by
  refine ⟨fun hf hYX ↦ ?_, mem_jacobsonRadical_free_of_imp k⟩
  by_contra hf0
  have hXY : X ≤ Y := Free.le_of_ne_zero k hf0
  obtain ⟨r, rfl⟩ := Free.exists_eq_smul_embedding_map k f (homOfLE hXY)
  have hr : r ≠ 0 := mt (Free.smul_embedding_map_eq_zero_iff k _ r).2 hf0
  -- Composing with `r⁻¹` times the morphism `Y ⟶ X` puts the identity of `X` in the radical.
  have h1 := comp_mem_jacobsonRadical_right hf (r⁻¹ • (Free.embedding k α).map (homOfLE hYX))
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hr, one_smul,
    ← (Free.embedding k α).map_comp, Subsingleton.elim (_ ≫ _) (𝟙 X),
    (Free.embedding k α).map_id] at h1
  exact Free.embedding_map_ne_zero k (𝟙 X) <| by
    rw [(Free.embedding k α).map_id]
    exact id_eq_zero_of_isIso_of_mem_jacobsonRadical h1

/-- A nonzero radical morphism `X ⟶ Y` of the linearization of a preorder forces `X < Y`. -/
theorem lt_of_mem_jacobsonRadical_free {X Y : α}
    {f : (Free.embedding k α).obj X ⟶ (Free.embedding k α).obj Y}
    (hf : f ∈ jacobsonRadical ((Free.embedding k α).obj X) ((Free.embedding k α).obj Y))
    (h0 : f ≠ 0) : X < Y :=
  lt_of_le_not_ge (Free.le_of_ne_zero k h0) fun hYX ↦
    h0 ((mem_jacobsonRadical_free_iff k f).1 hf hYX)

end TauCeti
