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

## Main results

* `CategoryTheory.Functor.exists_comp_towerDifference_eq`: if every morphism from `T` to a term
  lifts along the transitions from the index `k` on, the equation `x ≫ F.towerDifference = y` has a
  solution with prescribed component at `k`.
* `CategoryTheory.Functor.hom_eq_zero_of_distTriang_towerDifference`: if `T` has no nonzero morphism
  to the fibres of the transitions from the index `k` on, then it has none to the fibre of `L ⟶ Fₖ`.
-/

public section

namespace CategoryTheory.Functor

open Limits Opposite Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] (F : ℕᵒᵖ ⥤ C)
  [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- Suppose that for all `r ≥ k` every morphism `T ⟶ Fᵣ` lifts along the transition `Fᵣ₊₁ ⟶ Fᵣ`.
Then for every `y : T ⟶ ∏ₙ Fₙ` and every `g : T ⟶ Fₖ` there is a morphism `x : T ⟶ ∏ₙ Fₙ` with
component `g` at `k` whose composite with the product–difference map is `y`. -/
theorem exists_comp_towerDifference_eq {T : C} (k : ℕ)
    (h : ∀ r, k ≤ r → Function.Surjective fun w : T ⟶ F.obj (op (r + 1)) ↦
      w ≫ F.map (homOfLE (Nat.le_add_right r 1)).op)
    (g : T ⟶ F.obj (op k)) (y : T ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)) :
    ∃ x : T ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n),
      x ≫ Pi.π _ k = g ∧ x ≫ F.towerDifference = y := by
  choose s hs using h
  dsimp only at hs
  -- Solve the equations for the components from `j` on, by descending induction on `j ≤ k`.
  suffices H : ∀ j ≤ k, ∃ x : ∀ n, T ⟶ F.obj (op n), x k = g ∧ ∀ n, j ≤ n →
      x n - x (n + 1) ≫ F.map (homOfLE (Nat.le_add_right n 1)).op = y ≫ Pi.π _ n by
    obtain ⟨x, hx, hxy⟩ := H 0 (Nat.zero_le _)
    exact ⟨Pi.lift x, by simp [hx], Pi.hom_ext _ _ fun n ↦ by
      simp [Preadditive.comp_sub, ← hxy n (Nat.zero_le _)]⟩
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    let z (n : ℕ) (hn : k ≤ n) : T ⟶ F.obj (op n) :=
      Nat.leRec (motive := fun n _ ↦ T ⟶ F.obj (op n)) g
        (fun r hr u ↦ s r hr (u - y ≫ Pi.π _ r)) hn
    have hz : z k le_rfl = g := Nat.leRec_self _ _
    have hz' (n : ℕ) (hn : k ≤ n) :
        z (n + 1) (hn.trans n.le_succ) = s n hn (z n hn - y ≫ Pi.π _ n) := Nat.leRec_succ _ _ hn
    refine ⟨fun n ↦ if hn : k ≤ n then z n hn else 0, by simp [hz], fun n hn ↦ ?_⟩
    simp only [dite_eq_left hn, dite_eq_left (hn.trans n.le_succ)]
    rw [hz' n hn, hs n hn, sub_sub_cancel]
  | of_succ j hj ih =>
    obtain ⟨x, hx, hxy⟩ := ih
    refine ⟨Function.update x j
      (y ≫ Pi.π _ j + x (j + 1) ≫ F.map (homOfLE (Nat.le_add_right j 1)).op),
      by rw [Function.update_of_ne (by lia), hx], fun n hn ↦ ?_⟩
    rcases hn.eq_or_lt with rfl | hn
    · rw [Function.update_self, Function.update_of_ne (by lia), add_sub_cancel_right]
    · rw [Function.update_of_ne (by lia), Function.update_of_ne (by lia), hxy n hn]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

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
  have hlift (g : T⟦(1 : ℤ)⟧ ⟶ F.obj (op k)) : ∃ w, w ≫ ι ≫ Pi.π _ k = g := by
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
  have ha : f ≫ a = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hL ((f ≫ a)⟦(1 : ℤ)⟧') (by
      dsimp
      rw [← Functor.map_comp, Category.assoc, haι, Functor.map_zero])
    obtain ⟨x, -, rfl⟩ := F.exists_comp_towerDifference_eq k hsurj 0 g
    have : F.towerDifference ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hL
    rw [hg, Functor.map_zero]
    simp [this])
  refine (shiftFunctor C (1 : ℤ)).map_injective ?_
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hK (f⟦(1 : ℤ)⟧') (by
    dsimp
    rw [← Functor.map_comp, ha, Functor.map_zero])
  obtain ⟨w, rfl⟩ := hlift g
  have : (ι ≫ Pi.π _ k) ≫ b = 0 := comp_distTriang_mor_zero₂₃ _ hK
  rw [hg, Functor.map_zero]
  simpa using w ≫= this

end CategoryTheory.Functor
