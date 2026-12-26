/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Basic
public import TauCeti.CategoryTheory.Triangulated.Prod

/-!
# Prime tensor ideals of a product

The two summands of the tensor unit have complementary clopen supports. A prime contains
exactly one summand, hence the whole corresponding factor. Membership in the prime therefore
depends only on the other coordinate.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated
open scoped CategoryTheory.Prod ZeroObject

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [MonoidalCategory C] [MonoidalCategory D]

/-- Membership in a prime can be checked separately on the two coordinate summands. -/
lemma asIdeal_prod_iff (P : Spc (C × D)) (X : C) (Y : D) :
    P.asIdeal (X, Y) ↔ P.asIdeal (X, 0) ∧ P.asIdeal (0, Y) := by
  constructor
  · intro h
    exact ⟨P.asIdeal.prop_of_retract ⟨𝟙 X ×ₘ 0, 𝟙 X ×ₘ 0, by ext; simp⟩ h,
      P.asIdeal.prop_of_retract ⟨0 ×ₘ 𝟙 Y, 0 ×ₘ 𝟙 Y, by ext; simp⟩ h⟩
  · rintro ⟨hX, hY⟩
    let T := Triangle.mk (𝟙 X ×ₘ 0 : (X, (0 : D)) ⟶ (X, Y))
      (0 ×ₘ 𝟙 Y : (X, Y) ⟶ ((0 : C), Y)) 0
    refine P.asIdeal.ext_of_isTriangulatedClosed₂ T ?_ hX hY
    rw [mem_distTriang_prod_iff]
    constructor
    · refine (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 ?_
      exact inferInstanceAs (IsIso (𝟙 X))
    · refine (Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero D)).2 ?_
      exact inferInstanceAs (IsIso (𝟙 Y))

/-- A prime of the product contains exactly one of the two summands of the unit. -/
lemma asIdeal_unit_zero_iff (P : Spc (C × D)) :
    P.asIdeal (𝟙_ C, 0) ↔ ¬ P.asIdeal (0, 𝟙_ D) := by
  refine ⟨fun h k ↦ P.asIdeal.not_prop_unit
    ((P.asIdeal_prod_iff (𝟙_ C) (𝟙_ D)).2 ⟨h, k⟩), fun h ↦ ?_⟩
  apply Or.resolve_right _ h
  apply IsPrimeThickTensorIdeal.prop_or_prop
  exact P.asIdeal.prop_of_iso ((λ_ (0 : C)).prod (ρ_ (0 : D))).symm
    (P.asIdeal.prop_of_isZero ((IsZero.iff_id_eq_zero _).mpr (by ext)))

/-- Every prime contains one whole factor, so only the other coordinate tests membership. -/
theorem asIdeal_prod_cases (P : Spc (C × D)) :
    (∀ X Y, P.asIdeal (X, Y) ↔ P.asIdeal (X, 0)) ∨
    (∀ X Y, P.asIdeal (X, Y) ↔ P.asIdeal (0, Y)) := by
  by_cases h : P.asIdeal (0, 𝟙_ D)
  · left
    intro X Y
    rw [P.asIdeal_prod_iff]
    exact and_iff_left (P.asIdeal.prop_of_iso ((λ_ (0 : C)).prod (ρ_ Y))
      (prop_tensor_of_tensorLE_top (𝟙_ C, Y) h))
  · right
    intro X Y
    rw [P.asIdeal_prod_iff]
    exact and_iff_right (P.asIdeal.prop_of_iso ((ρ_ X).prod (λ_ (0 : D)))
      (prop_tensor_of_tensorLE_top (X, 𝟙_ D) (P.asIdeal_unit_zero_iff.mpr h)))

/-- The supports of the two unit summands partition the product spectrum into clopen sets. -/
theorem supp_unit_zero_eq_compl :
    supp (𝟙_ C, (0 : D)) = (supp ((0 : C), 𝟙_ D))ᶜ := by
  ext P
  rw [Set.mem_compl_iff, mem_supp_iff, mem_supp_iff]
  exact not_congr P.asIdeal_unit_zero_iff

end TauCeti.Spc
