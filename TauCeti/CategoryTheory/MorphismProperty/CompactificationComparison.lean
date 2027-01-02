/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.CompactificationEntries

/-!
# Comparisons of triangular compactifications

Given a comparison on the initial row, a morphism between two compactifications
over that comparison is determined by its components at every entry. A family
of components arises in this way exactly when it extends the given comparison
and commutes with all horizontal and vertical legs.
-/

universe u v

namespace CategoryTheory.MorphismProperty.CompactificationRow

variable {C : Type u} [Category.{v} C] (E₂ E₁ : MorphismProperty C)
  {n : ℕ} (R : CompactificationRow C n)

/-- A compatible family of maps on the entries of two triangles lifts uniquely to
a morphism of compactifications over the specified map of initial indices. -/
public theorem existsUnique_comparison {A B : R.compactifications E₂ E₁}
    (s : (R.projection E₂ E₁).obj A ⟶ (R.projection E₂ E₁).obj B)
    (a : ∀ (k i : ℕ) (h : i + k ≤ n),
      (R.entry E₂ E₁ k i h).obj A ⟶ (R.entry E₂ E₁ k i h).obj B)
    (h₀ : ∀ (i : ℕ) (hi : i ≤ n), a 0 i hi = (R.obj ⟨i, by omega⟩).map s)
    (hh : ∀ (k i : ℕ) (h : i + (k + 1) ≤ n),
      (R.horizontalAt E₂ E₁ k i h).app A ≫ a (k + 1) i h =
        a k i (by omega) ≫ (R.horizontalAt E₂ E₁ k i h).app B)
    (hv : ∀ (k i : ℕ) (h : i + (k + 1) ≤ n),
      (R.verticalAt E₂ E₁ k i h).app A ≫ a k (i + 1) (by omega) =
        a (k + 1) i h ≫ (R.verticalAt E₂ E₁ k i h).app B) :
    ∃! f : A ⟶ B, (R.projection E₂ E₁).map f = s ∧
      ∀ (k i : ℕ) (h : i + k ≤ n), (R.entry E₂ E₁ k i h).map f = a k i h := by
  induction n with
  | zero =>
    refine ⟨s, ⟨rfl, ?_⟩, fun _ hg ↦ hg.1⟩
    intro k i h
    obtain rfl : k = 0 := by omega
    exact (h₀ i h).symm
  | succ n ih =>
    let S := R.nextRow E₂ E₁
    let t : (S.projection E₂ E₁).obj A ⟶ (S.projection E₂ E₁).obj B := by
      refine ⟨s, Discrete.natTrans (fun j ↦ a 1 j.as (by omega)), ?_, ?_⟩
      · ext j
        have e := hh 0 j.as (by omega)
        rw [h₀] at e
        exact e
      · ext j
        have e := hv 0 j.as (by omega)
        rw [h₀] at e
        exact e.symm
    obtain ⟨f, ⟨hf, he⟩, hu⟩ := ih S (A := A) (B := B) t
      (fun k i h ↦ a (k + 1) i (by omega))
      (fun _ _ ↦ rfl) (fun k i h ↦ hh (k + 1) i (by omega))
      (fun k i h ↦ hv (k + 1) i (by omega))
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · exact congrArg (R.forget E₂ E₁).map hf
    · intro k i h
      cases k with
      | zero =>
        rw [h₀]
        exact congrArg (R.obj ⟨i, by omega⟩).map (congrArg (R.forget E₂ E₁).map hf)
      | succ k => exact he k i (by omega)
    · rintro g ⟨hg, hg'⟩
      apply hu
      refine ⟨?_, fun k i h ↦ hg' (k + 1) i (by omega)⟩
      apply RelativeCompactification.Hom.ext
      · exact hg
      · ext j
        exact hg' 1 j.as (by omega)

end CategoryTheory.MorphismProperty.CompactificationRow
