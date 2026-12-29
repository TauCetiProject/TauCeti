/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.CategoryTheory.Preadditive.Tower.Difference
import TauCeti.CategoryTheory.Triangulated.HomExact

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
        exact Triangle.comp_mor₂_injective _ hZ hT (by simpa using (hcomp r).trans ih)
    · have hc := (coneOfTowerDifference (f ≫ a ≫ ι) (by simp [hι])).w (homOfLE hn).op
      have hkn : (f ≫ a ≫ ι) ≫ Pi.π _ k ≫ F.map (homOfLE hn).op =
          (f ≫ a ≫ ι) ≫ Pi.π _ n := by simpa using hc
      rw [← hkn, ← Category.assoc, hak, zero_comp]
  -- Hence `T ⟶ K ⟶ L` is zero, and so is `T ⟶ K`.
  have hfa : f ≫ a = 0 := Triangle.comp_mor₁_injective_of_surjective _ hL
    (fun y ↦ (F.exists_comp_towerDifference_eq k hsurj 0 y).imp fun _ hx ↦ hx.2)
    (by simpa using haι)
  exact Triangle.comp_mor₁_injective_of_surjective _ hK hlift (by simpa using hfa)

end CategoryTheory.Functor
