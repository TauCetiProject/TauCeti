/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.CategoryTheory.Functor.OfSequence
public import TauCeti.CategoryTheory.Preadditive.Tower.Difference
import TauCeti.CategoryTheory.Triangulated.HomExact

/-!
# Homotopy limits of towers

Let `F₀ ← F₁ ← ⋯` be a tower in a pretriangulated category whose terms have a product. A homotopy
limit of the tower is an object `L` in a distinguished triangle `L ⟶ ∏ₙ Fₙ ⟶ ∏ₙ Fₙ ⟶ L⟦1⟧` whose
second map is the product–difference map `CategoryTheory.Functor.towerDifference`.

## Main results

* `CategoryTheory.Functor.hom_eq_zero_of_distTriang_towerDifference`: if `T` has no nonzero morphism
  to the fibres of the transitions from the index `k` on, then it has none to the fibre of `L ⟶ Fₖ`.
* `CategoryTheory.Functor.isZero_of_distTriang_towerDifference_smul`: let `H` be an additive
  `S`-linear functor that preserves the countable product of copies of `L`. If the homotopy limit
  of the tower of multiplications by `x : S` on `L` is zero, so is the one of the tower on `H L`.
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

/-- Let `H` be an additive `S`-linear functor that preserves the product of countably many copies
of `L`, and let `Z` be identified with `H L`. Suppose the countable product of copies of `Z`
exists. If the homotopy limit `A` of the tower of multiplications by `x : S` on `L` is zero, so is
the homotopy limit `B` of the tower of multiplications by `x` on `Z`. -/
theorem isZero_of_distTriang_towerDifference_smul {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {S : Type*} [Semiring S] [CategoryTheory.Linear S C] [CategoryTheory.Linear S D]
    (H : C ⥤ D) [H.Additive] [H.Linear S] (x : S) {L : C} {Z : D}
    [HasProduct fun _ : ℕ ↦ L] [HasProduct fun _ : ℕ ↦ Z]
    [PreservesLimit (Discrete.functor fun _ : ℕ ↦ L) H] (e : H.obj L ≅ Z)
    {A : C} {a : A ⟶ ∏ᶜ fun _ : ℕ ↦ L} {b : (∏ᶜ fun _ : ℕ ↦ L) ⟶ A⟦(1 : ℤ)⟧}
    {B : D} {c : B ⟶ ∏ᶜ fun _ : ℕ ↦ Z} {d : (∏ᶜ fun _ : ℕ ↦ Z) ⟶ B⟦(1 : ℤ)⟧}
    (hL : Triangle.mk a (ofOpSequence (X := fun _ ↦ L) fun _ ↦ x • 𝟙 L).towerDifference b ∈
      distTriang C)
    (hZ : Triangle.mk c (ofOpSequence (X := fun _ ↦ Z) fun _ ↦ x • 𝟙 Z).towerDifference d ∈
      distTriang D)
    (hA : IsZero A) : IsZero B := by
  have he : H.map (x • 𝟙 L) ≫ e.hom = e.hom ≫ (x • 𝟙 Z) := by simp [H.map_smul]
  -- The terms of both towers are `L` and `Z` by definition of `ofOpSequence`.
  have : PreservesLimit (Discrete.functor fun n : ℕ ↦
      (ofOpSequence (X := fun _ ↦ L) fun _ ↦ x • 𝟙 L).obj (op n)) H :=
    inferInstanceAs (PreservesLimit (Discrete.functor fun _ : ℕ ↦ L) H)
  let α : ofOpSequence (X := fun _ ↦ L) (fun _ ↦ x • 𝟙 L) ⋙ H ⟶
      ofOpSequence (X := fun _ ↦ Z) (fun _ ↦ x • 𝟙 Z) :=
    NatTrans.ofOpSequence (fun _ ↦ e.hom) fun n ↦ by
      simp only [comp_map, ofOpSequence_map_homOfLE_succ]
      exact he
  have : IsIso α := (NatTrans.isIso_iff_isIso_app _).mpr fun _ ↦ e.isIso_hom
  exact (Triangle.isZero₁_iff_isIso₂ _ hZ).mpr
    (isIso_towerDifference_of_preservesLimit H α ((Triangle.isZero₁_iff_isIso₂ _ hL).mp hA))

end CategoryTheory.Functor
