/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.CategoryTheory.Preadditive.Tower.Difference

/-!
# Morphisms into the homotopy limit of a tower

Let `F₀ ← F₁ ← ⋯` be a tower in a pretriangulated category whose terms have a product. A homotopy
limit of the tower is an object `L` in a distinguished triangle `L ⟶ ∏ₙ Fₙ ⟶ ∏ₙ Fₙ ⟶ L⟦1⟧` whose
second map is the product–difference map `CategoryTheory.Functor.towerDifference`.

## Main result

* `CategoryTheory.Functor.hom_eq_zero_of_distTriang_towerDifference`: if `T` has no nonzero morphism
  to the fibres of the transitions from the index `k` on, then it has none to the fibre of `L ⟶ Fₖ`.
-/

public section

namespace CategoryTheory.Functor

open Limits Opposite Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] (F : ℕᵒᵖ ⥤ C)
  [HasProduct fun n : ℕ ↦ F.obj (op n)] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` such that every morphism `T⟦1⟧ ⟶ X₃` lifts
along `X₂ ⟶ X₃`, a morphism `T ⟶ X₁` is zero if its composite with `X₁ ⟶ X₂` is zero. -/
private lemma eq_zero_of_comp_mor₁_eq_zero {T : C} (X : Triangle C) (hX : X ∈ distTriang C)
    (h : Function.Surjective fun w : T⟦(1 : ℤ)⟧ ⟶ X.obj₂ ↦ w ≫ X.mor₂)
    (f : T ⟶ X.obj₁) (hf : f ≫ X.mor₁ = 0) : f = 0 := by
  refine (shiftFunctor C (1 : ℤ)).map_injective ?_
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hX (f⟦(1 : ℤ)⟧') (by
    rw [← Functor.map_comp, hf, Functor.map_zero])
  obtain ⟨w, rfl⟩ := h g
  rw [hg, Functor.map_zero]
  simp [comp_distTriang_mor_zero₂₃ _ hX]

/-- Let `L ⟶ ∏ₙ Fₙ ⟶ ∏ₙ Fₙ ⟶ L⟦1⟧` be a distinguished triangle whose second map is the
product–difference map of the tower `F`. Suppose that for all `r ≥ k` every morphism from `T` to a
fibre of the transition `Fᵣ₊₁ ⟶ Fᵣ` is zero. Then every morphism from `T` to a fibre `K` of the
projection `L ⟶ Fₖ` is zero. -/
theorem hom_eq_zero_of_distTriang_towerDifference {T L K : C} {k : ℕ}
    {ι : L ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)} {δ : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ L⟦(1 : ℤ)⟧}
    (hL : Triangle.mk ι F.towerDifference δ ∈ distTriang C)
    (h : ∀ r, k ≤ r → ∃ (Z : C) (a : Z ⟶ F.obj (op (r + 1))) (b : F.obj (op r) ⟶ Z⟦(1 : ℤ)⟧),
      Triangle.mk a (F.map (homOfLE (Nat.le_add_right r 1)).op) b ∈ distTriang C ∧
        ∀ f : T ⟶ Z, f = 0)
    {a : K ⟶ L} {b : F.obj (op k) ⟶ K⟦(1 : ℤ)⟧}
    (hK : Triangle.mk a (ι ≫ Pi.π _ k) b ∈ distTriang C) (f : T ⟶ K) : f = 0 := by
  have hι : ι ≫ F.towerDifference = 0 := comp_distTriang_mor_zero₁₂ _ hL
  -- Morphisms from `T⟦1⟧` lift along the transitions, and along `ι ≫ πₖ`.
  have hsurj (r : ℕ) (hr : k ≤ r) : Function.Surjective fun w : T⟦(1 : ℤ)⟧ ⟶ F.obj (op (r + 1)) ↦
      w ≫ F.map (homOfLE (Nat.le_add_right r 1)).op := fun v ↦ by
    obtain ⟨Z, a, b, hZ, hT⟩ := h r hr
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₃ _ hZ v (by
      obtain ⟨u, hu⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (v ≫ b)
      exact hu.symm.trans (by rw [hT u, Functor.map_zero]))
    exact ⟨w, hw.symm⟩
  have hlift : Function.Surjective fun w : T⟦(1 : ℤ)⟧ ⟶ L ↦ w ≫ ι ≫ Pi.π _ k := fun g ↦ by
    obtain ⟨x, hx, hx₀⟩ := F.exists_comp_towerDifference_eq k hsurj g 0
    obtain ⟨w, rfl⟩ := Triangle.coyoneda_exact₂ _ hL x hx₀
    exact ⟨w, by simpa using hx⟩
  -- The composite `T ⟶ K ⟶ L ⟶ ∏ₙ Fₙ` is zero.
  have hak : (f ≫ a ≫ ι) ≫ Pi.π _ k = 0 := by
    have : a ≫ ι ≫ Pi.π _ k = 0 := comp_distTriang_mor_zero₁₂ _ hK
    simp [this]
  have hcomp := (F.comp_towerDifference_eq_zero_iff (f ≫ a ≫ ι)).1 (by simp [hι])
  have haι : f ≫ a ≫ ι = 0 := Pi.hom_ext _ _ fun n ↦ by
    rw [zero_comp]
    rcases le_total k n with hn | hn
    · induction n, hn using Nat.le_induction with
      | base => exact hak
      | succ r hr ih =>
        obtain ⟨Z, a', b', hZ, hT⟩ := h r hr
        obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hZ ((f ≫ a ≫ ι) ≫ Pi.π _ (r + 1))
          (by simpa using (hcomp r).trans ih)
        rw [hu, hT u, zero_comp]
    · induction hn using Nat.decreasingInduction with
      | self => exact hak
      | of_succ j hj ih => rw [← hcomp j, ← Category.assoc, ih, zero_comp]
  -- Hence `T ⟶ K ⟶ L` is zero, and so is `T ⟶ K`.
  refine eq_zero_of_comp_mor₁_eq_zero _ hK hlift f
    (eq_zero_of_comp_mor₁_eq_zero _ hL (fun y ↦ ?_) (f ≫ a) (by simpa using haι))
  obtain ⟨x, -, hx⟩ := F.exists_comp_towerDifference_eq k hsurj 0 y
  exact ⟨x, hx⟩

end CategoryTheory.Functor
