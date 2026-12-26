/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.TriangularCompactification

/-!
# Entries of triangular compactifications

An object of the category of compactifications determines an object at every
position `(i, i + k)` of the triangle. Position `k = 0` recovers the given chain.
The arrows in each horizontal or vertical direction belong to the specified
classes, and every adjacent square commutes.
-/

@[expose] public section

universe u v

namespace CategoryTheory.MorphismProperty.CompactificationRow

variable {C : Type u} [Category.{v} C] (E₂ E₁ : MorphismProperty C)

/-- The entry in position `(i, i + k)`, as a diagram in the compactification. -/
def entry : (k : ℕ) → {n : ℕ} → (R : CompactificationRow C n) →
    (i : ℕ) → i + k ≤ n → R.compactifications E₂ E₁ ⥤ C
  | 0, _, R, i, hi => R.projection E₂ E₁ ⋙ R.obj ⟨i, by omega⟩
  | _ + 1, 0, _, _, hi => by omega
  | k + 1, n + 1, R, i, hi => entry k (R.nextRow E₂ E₁) i (by omega)

/-- The horizontal arrow starting at `(i, i + k)`. -/
def horizontalAt : (k : ℕ) → {n : ℕ} → (R : CompactificationRow C n) →
    (i : ℕ) → (h : i + (k + 1) ≤ n) →
      R.entry E₂ E₁ k i (by omega) ⟶ R.entry E₂ E₁ (k + 1) i h
  | _, 0, _, _, h => by omega
  | 0, _ + 1, R, i, h =>
    Functor.whiskerLeft ((R.nextRow E₂ E₁).projection E₂ E₁)
      (R.horizontal E₂ E₁ ⟨i, by omega⟩)
  | k + 1, _ + 1, R, i, h => horizontalAt k (R.nextRow E₂ E₁) i (by omega)

/-- The vertical arrow starting at `(i, i + k + 1)`. -/
def verticalAt : (k : ℕ) → {n : ℕ} → (R : CompactificationRow C n) →
    (i : ℕ) → (h : i + (k + 1) ≤ n) →
      R.entry E₂ E₁ (k + 1) i h ⟶ R.entry E₂ E₁ k (i + 1) (by omega)
  | _, 0, _, _, h => by omega
  | 0, _ + 1, R, i, h =>
    Functor.whiskerLeft ((R.nextRow E₂ E₁).projection E₂ E₁)
      (R.vertical E₂ E₁ ⟨i, by omega⟩)
  | k + 1, _ + 1, R, i, h => verticalAt k (R.nextRow E₂ E₁) i (by omega)

variable {n : ℕ} (R : CompactificationRow C n)

/-- The zeroth layer recovers the input row over the projection. -/
lemma entry_zero (i : ℕ) (hi : i ≤ n) :
    R.entry E₂ E₁ 0 i hi = R.projection E₂ E₁ ⋙ R.obj ⟨i, by omega⟩ := rfl

/-- The two legs through the first layer compose to the specified arrow. -/
lemma horizontalAt_verticalAt (i : ℕ) (hi : i + 1 ≤ n) :
    R.horizontalAt E₂ E₁ 0 i hi ≫ R.verticalAt E₂ E₁ 0 i hi =
      Functor.whiskerLeft (R.projection E₂ E₁) (R.arrow ⟨i, hi⟩) := by
  cases n with
  | zero => omega
  | succ n =>
    ext d
    exact NatTrans.congr_app (R.horizontal_vertical E₂ E₁ ⟨i, hi⟩)
      (((R.nextRow E₂ E₁).projection E₂ E₁).obj d)

/-- The two paths around each elementary square of the triangle agree. -/
@[reassoc]
lemma square (k i : ℕ) (h : i + (k + 2) ≤ n) :
    R.horizontalAt E₂ E₁ (k + 1) i h ≫ R.verticalAt E₂ E₁ (k + 1) i h =
      R.verticalAt E₂ E₁ k i (by omega) ≫ R.horizontalAt E₂ E₁ k (i + 1) (by omega) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact (R.nextRow E₂ E₁).horizontalAt_verticalAt E₂ E₁ i (by omega)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => exact ih (R.nextRow E₂ E₁) (by omega)

/-- The legs of each factorization belong to the prescribed classes. -/
lemma legs_mem (k i : ℕ) (h : i + (k + 1) ≤ n) (d : R.compactifications E₂ E₁) :
    E₂ ((R.horizontalAt E₂ E₁ k i h).app d) ∧ E₁ ((R.verticalAt E₂ E₁ k i h).app d) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      let a := ((R.nextRow E₂ E₁).projection E₂ E₁).obj d
      exact ⟨R.horizontal_mem E₂ E₁ ⟨i, by omega⟩ a, R.vertical_mem E₂ E₁ ⟨i, by omega⟩ a⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => exact ih (R.nextRow E₂ E₁) (by omega) d

/-- Vertical comparison maps at the input row imply vertical comparisons at every
position of the triangle. -/
lemma entry_map_mem (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z),
    E₁ p → (E₁ (q ≫ p) ↔ E₁ q)) (hR : R.MapsTo E₁) (k i : ℕ) (h : i + k ≤ n)
    {A B : R.compactifications E₂ E₁} (f : A ⟶ B) :
    E₁ ((R.entry E₂ E₁ k i h).map f) := by
  induction k generalizing n with
  | zero => exact hR ((R.projection E₂ E₁).map f) ⟨i, by omega⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => exact ih (R.nextRow E₂ E₁) (hR.nextRow h₁ E₂) (by omega) f

end CategoryTheory.MorphismProperty.CompactificationRow
