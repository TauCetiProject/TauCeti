/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Cat.FilteredColimitComputation

import Mathlib.Data.Fintype.Sum

/-!
# Finite families of equations in filtered colimits of categories

Filteredness lets us realize finitely many object or total-arrow equations at
one common stage. These lemmas are the finite-limit input used by the finite
presentability proof.
-/

@[expose] public section

noncomputable section

universe v

namespace CategoryTheory.Cat.FilteredColimitModel

open CategoryTheory Limits

variable {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ Cat.{v, v})

/-- Any finite family of stages maps to a common stage. -/
lemma exists_common_stage {ι : Type*} [Finite ι] (j : ι → J) :
    ∃ (k : J), Nonempty (∀ i, j i ⟶ k) := by
  classical
  cases nonempty_fintype ι
  let O : Finset J := Finset.univ.image j
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists O
  exact ⟨k, ⟨fun i ↦ (hk (by simp [O])).some⟩⟩

/-- A finite family of object equations at one stage can be realized at a later stage. -/
lemma exists_map_forall_obj_eq {c : Cocone D} (hc : IsColimit c)
    {ι : Type*} [Finite ι] {k₀ : J} (x y : ι → D.obj k₀)
    (h : ∀ i, (c.ι.app k₀).toFunctor.obj (x i) = (c.ι.app k₀).toFunctor.obj (y i)) :
    ∃ (k : J) (u : k₀ ⟶ k), ∀ i, (D.map u).toFunctor.obj (x i) =
      (D.map u).toFunctor.obj (y i) := by
  classical
  cases nonempty_fintype ι
  choose k u v h using fun i ↦ exists_stage_eq_of_obj_eq D hc (h i)
  let O : Option ι → J := fun o ↦ o.elim k₀ k
  let s : ι ⊕ ι → Option ι := fun _ ↦ none
  let t : ι ⊕ ι → Option ι := Sum.elim some some
  let f : ∀ a, O (s a) ⟶ O (t a) := fun a ↦ match a with
    | .inl i => u i
    | .inr i => v i
  obtain ⟨l, w, hw⟩ := exists_finite_cocone O s t f
  let w₀ : k₀ ⟶ l := w none
  let w' (i : ι) : k i ⟶ l := w (some i)
  have hu (i : ι) : u i ≫ w' i = w₀ := hw (Sum.inl i)
  have hv (i : ι) : v i ≫ w' i = w₀ := hw (Sum.inr i)
  refine ⟨l, w₀, fun i ↦ ?_⟩
  calc
    _ = (D.map (u i ≫ w' i)).toFunctor.obj (x i) := by rw [hu]
    _ = (D.map (w' i)).toFunctor.obj ((D.map (u i)).toFunctor.obj (x i)) := by
      rw [D.map_comp]
      rfl
    _ = (D.map (w' i)).toFunctor.obj ((D.map (v i)).toFunctor.obj (y i)) := by rw [h]
    _ = (D.map (v i ≫ w' i)).toFunctor.obj (y i) := by
      rw [D.map_comp]
      rfl
    _ = _ := by rw [hv]

/-- A finite family of total-arrow equations at one stage can be realized later. -/
lemma exists_map_forall_arrow_eq {c : Cocone D} (hc : IsColimit c)
    {ι : Type*} [Finite ι] {k₀ : J} (x y : ι → TotalArrows (D.obj k₀))
    (h : ∀ i, TotalArrows.map (c.ι.app k₀) (x i) = TotalArrows.map (c.ι.app k₀) (y i)) :
    ∃ (k : J) (u : k₀ ⟶ k), ∀ i, TotalArrows.map (D.map u) (x i) =
      TotalArrows.map (D.map u) (y i) := by
  classical
  cases nonempty_fintype ι
  choose k u v h using fun i ↦ exists_stage_eq_of_arrow_eq D hc (h i)
  let O : Option ι → J := fun o ↦ o.elim k₀ k
  let s : ι ⊕ ι → Option ι := fun _ ↦ none
  let t : ι ⊕ ι → Option ι := Sum.elim some some
  let f : ∀ a, O (s a) ⟶ O (t a) := fun a ↦ match a with
    | .inl i => u i
    | .inr i => v i
  obtain ⟨l, w, hw⟩ := exists_finite_cocone O s t f
  let w₀ : k₀ ⟶ l := w none
  let w' (i : ι) : k i ⟶ l := w (some i)
  have hu (i : ι) : u i ≫ w' i = w₀ := hw (Sum.inl i)
  have hv (i : ι) : v i ≫ w' i = w₀ := hw (Sum.inr i)
  refine ⟨l, w₀, fun i ↦ ?_⟩
  calc
    _ = TotalArrows.map (D.map (u i ≫ w' i)) (x i) := by rw [hu]
    _ = TotalArrows.map (D.map (w' i)) (TotalArrows.map (D.map (u i)) (x i)) :=
      (TotalArrows.map_map_stage D (u i) (w' i) (x i)).symm
    _ = TotalArrows.map (D.map (w' i)) (TotalArrows.map (D.map (v i)) (y i)) := by rw [h]
    _ = TotalArrows.map (D.map (v i ≫ w' i)) (y i) :=
      TotalArrows.map_map_stage D (v i) (w' i) (y i)
    _ = _ := by rw [hv]

end CategoryTheory.Cat.FilteredColimitModel
