/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor

/-!
# Tensor zero-divisors in product categories

The complementary objects formed from the units and zeros annihilate each other by the
unitor laws alone. If a unit is itself zero, tensoring with a zero object in that factor
instead acts as the identity up to isomorphism. This gives a criterion even for monoidal
structures where zero objects need not be absorbing.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Prod ZeroObject

variable {C D : Type*} [Category* C] [Category* D]

/-- A pair is a zero object of the product category exactly when both entries are zero. -/
theorem CategoryTheory.Limits.isZero_prod_iff {X : C} {Y : D} :
    IsZero (X, Y) ↔ IsZero X ∧ IsZero Y := by
  constructor
  · intro h
    constructor
    · constructor
      · exact fun Z ↦ ⟨⟨⟨(h.to_ (Z, Y)).1⟩, fun f ↦
          congrArg (·.1) (h.eq_to (f ×ₘ 𝟙 Y))⟩⟩
      · exact fun Z ↦ ⟨⟨⟨(h.from_ (Z, Y)).1⟩, fun f ↦
          congrArg (·.1) (h.eq_from (f ×ₘ 𝟙 Y))⟩⟩
    · constructor
      · exact fun Z ↦ ⟨⟨⟨(h.to_ (X, Z)).2⟩, fun f ↦
          congrArg (·.2) (h.eq_to (𝟙 X ×ₘ f))⟩⟩
      · exact fun Z ↦ ⟨⟨⟨(h.from_ (X, Z)).2⟩, fun f ↦
          congrArg (·.2) (h.eq_from (𝟙 X ×ₘ f))⟩⟩
  · rintro ⟨hX, hY⟩
    constructor
    · exact fun Z ↦ ⟨⟨⟨hX.to_ Z.1 ×ₘ hY.to_ Z.2⟩, fun f ↦
        CategoryTheory.Prod.hom_ext (hX.eq_to f.1) (hY.eq_to f.2)⟩⟩
    · exact fun Z ↦ ⟨⟨⟨hX.from_ Z.1 ×ₘ hY.from_ Z.2⟩, fun f ↦
        CategoryTheory.Prod.hom_ext (hX.eq_from f.1) (hY.eq_from f.2)⟩⟩

namespace TauCeti

variable [MonoidalCategory C] [MonoidalCategory D]

/-- When the unit is zero, both factors are retracts of their tensor product.
Thus a vanishing tensor product forces both factors to vanish. -/
theorem isZero_both_of_isZero_tensorUnit (hu : IsZero (𝟙_ C)) {X Y : C}
    (hxy : IsZero (X ⊗ Y)) : IsZero X ∧ IsZero Y := by
  let _ := hu.hasZeroMorphisms
  have r := (hu.retract Y).map (tensorLeft X)
  have s := (hu.retract X).map (tensorRight Y)
  exact ⟨(hxy.of_mono r.i).of_iso (ρ_ X).symm, (hxy.of_mono s.i).of_iso (λ_ Y).symm⟩

variable [HasZeroObject C] [HasZeroObject D]

/-- The pair `(𝟙, 0)` annihilates `(0, 𝟙)` when both units are nonzero. -/
theorem isTensorZeroDivisor_unit_zero (hC : ¬ IsZero (𝟙_ C)) (hD : ¬ IsZero (𝟙_ D)) :
    IsTensorZeroDivisor (𝟙_ C, (0 : D)) := by
  apply isTensorZeroDivisor_iff.mpr
  exact ⟨fun h ↦ hC (isZero_prod_iff.mp h).1, ((0 : C), 𝟙_ D),
    fun h ↦ hD (isZero_prod_iff.mp h).2,
    isZero_prod_iff.mpr ⟨(isZero_zero C).of_iso (λ_ _), (isZero_zero D).of_iso (ρ_ _)⟩⟩

/-- A product has no tensor zero-divisors precisely when neither factor has any and
at least one tensor unit is zero. -/
theorem noTensorZeroDivisors_prod_iff :
    NoTensorZeroDivisors (C × D) ↔
      NoTensorZeroDivisors C ∧ NoTensorZeroDivisors D ∧
        (IsZero (𝟙_ C) ∨ IsZero (𝟙_ D)) := by
  constructor
  · intro h
    have hp := noTensorZeroDivisors_iff.mp h
    refine ⟨noTensorZeroDivisors_iff.mpr ?_, noTensorZeroDivisors_iff.mpr ?_, ?_⟩
    · intro X Y hxy
      exact (hp (X, 𝟙_ D) (Y, 0)
        (isZero_prod_iff.mpr ⟨hxy, (isZero_zero D).of_iso (λ_ _)⟩)).imp
          (fun hz ↦ (isZero_prod_iff.mp hz).1) (fun hz ↦ (isZero_prod_iff.mp hz).1)
    · intro X Y hxy
      exact (hp (𝟙_ C, X) (0, Y)
        (isZero_prod_iff.mpr ⟨(isZero_zero C).of_iso (λ_ _), hxy⟩)).imp
          (fun hz ↦ (isZero_prod_iff.mp hz).2) (fun hz ↦ (isZero_prod_iff.mp hz).2)
    · by_contra! hn
      exact noTensorZeroDivisors_def.mp h _ (isTensorZeroDivisor_unit_zero hn.1 hn.2)
  · rintro ⟨hC, hD, hu⟩
    apply noTensorZeroDivisors_iff.mpr
    rintro ⟨X, Y⟩ ⟨Z, W⟩ h
    obtain ⟨hx, hy⟩ : IsZero (X ⊗ Z) ∧ IsZero (Y ⊗ W) := isZero_prod_iff.mp h
    rw [isZero_prod_iff, isZero_prod_iff]
    rcases hu with hu | hu
    · obtain ⟨hX, hZ⟩ := isZero_both_of_isZero_tensorUnit hu hx
      exact (noTensorZeroDivisors_iff.mp hD Y W hy).imp (And.intro hX) (And.intro hZ)
    · obtain ⟨hY, hW⟩ := isZero_both_of_isZero_tensorUnit hu hy
      exact (noTensorZeroDivisors_iff.mp hC X Z hx).imp
        (fun a ↦ ⟨a, hY⟩) (fun a ↦ ⟨a, hW⟩)

end TauCeti
