/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.CompactificationComparison
public import TauCeti.CategoryTheory.MorphismProperty.CompactificationGrid

/-!
# Lifting natural transformations of triangular diagrams

A natural transformation of the interval diagrams of two compactifications lifts
uniquely to a comparison over a prescribed map of the initial indices whenever
its diagonal components agree with that map.
-/

open CategoryTheory.UpperTriangularGrid

universe u v

namespace CategoryTheory.MorphismProperty.CompactificationRow

variable {C : Type u} [Category.{v} C]

-- Transfer a naturality square from interval coordinates to the indexing by layers.
private lemma comm_of_arrow_eq {X Y U V X' Y' U' V' : C}
    {f : X ⟶ Y} {g : U ⟶ V} {a : X ⟶ U} {b : Y ⟶ V}
    {f' : X' ⟶ Y'} {g' : U' ⟶ V'} {a' : X' ⟶ U'} {b' : Y' ⟶ V'}
    (e : f ≫ b = a ≫ g)
    (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g')
    (ha : Arrow.mk a = Arrow.mk a') (hb : Arrow.mk b = Arrow.mk b') :
    f' ≫ b' = a' ≫ g' := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp hf
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp hg
  rw [← Arrow.mk_injective _ _ hf, ← Arrow.mk_injective _ _ hg,
    ← Arrow.mk_injective _ _ ha, ← Arrow.mk_injective _ _ hb]
  exact e

variable (E₂ E₁ : MorphismProperty C) {n : ℕ} (R : CompactificationRow C n)

/-- Any natural transformation of the interval diagrams agreeing on the diagonal
with a given map of indices lifts uniquely to a comparison over that map. -/
public theorem existsUnique_lift {A B : R.compactifications E₂ E₁}
    (s : (R.projection E₂ E₁).obj A ⟶ (R.projection E₂ E₁).obj B)
    (η : (R.diagram E₂ E₁).obj A ⟶ (R.diagram E₂ E₁).obj B)
    (h : ∀ i : Fin (n + 1),
      Arrow.mk (η.app (slot 0 i.val (by omega))) = Arrow.mk ((R.obj i).map s)) :
    ∃! f : A ⟶ B, (R.projection E₂ E₁).map f = s ∧ (R.diagram E₂ E₁).map f = η := by
  let a (k i : ℕ) (hi : i + k ≤ n) :=
    eqToHom (R.diagram_obj_slot E₂ E₁ A k i hi).symm ≫ η.app (slot k i hi) ≫
      eqToHom (R.diagram_obj_slot E₂ E₁ B k i hi)
  have ha (k i : ℕ) (hi : i + k ≤ n) :
      Arrow.mk (η.app (slot k i hi)) = Arrow.mk (a k i hi) := by simp [a]
  have h₀ (i : ℕ) (hi : i ≤ n) : a 0 i hi = (R.obj ⟨i, by omega⟩).map s :=
    Arrow.mk_injective _ _ ((ha 0 i hi).symm.trans (h ⟨i, by omega⟩))
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := R.existsUnique_comparison E₂ E₁ s a h₀
    (fun k i hi ↦ comm_of_arrow_eq (η.naturality (acrossStep k i hi))
      (R.diagram_map_acrossStep E₂ E₁ A k i hi) (R.diagram_map_acrossStep E₂ E₁ B k i hi)
      (ha k i (by omega)) (ha (k + 1) i hi))
    (fun k i hi ↦ comm_of_arrow_eq (η.naturality (downStep k i hi))
      (R.diagram_map_downStep E₂ E₁ A k i hi) (R.diagram_map_downStep E₂ E₁ B k i hi)
      (ha (k + 1) i hi) (ha k (i + 1) (by omega)))
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · ext ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j from hij)
    have e := R.diagram_map_slot E₂ E₁ f k i (by omega)
    rw [hf', ← ha] at e
    exact Arrow.mk_injective _ _ e
  · rintro g ⟨hg, hg'⟩
    apply hu
    refine ⟨hg, ?_⟩
    intro k i hi
    have e := R.diagram_map_slot E₂ E₁ g k i hi
    rw [hg', ha] at e
    exact Arrow.mk_injective _ _ e.symm

end CategoryTheory.MorphismProperty.CompactificationRow
