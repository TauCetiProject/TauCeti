/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor.Basic
public import TauCeti.CategoryTheory.Products.Basic

/-!
# Tensor zero-divisors in product categories

For monoidal categories `C` and `D` with zero objects, the product `C × D` has no tensor
zero-divisors on objects exactly when neither factor has any and at least one of the two tensor
units is zero (`TauCeti.noTensorZeroDivisors_prod_iff`). Tensor products and zero objects of
`C × D` are both computed componentwise.

The condition on the units appears because `(𝟙, 0) ⊗ (0, 𝟙)` is always zero: if both units are
nonzero, then `(𝟙, 0)` is a tensor zero-divisor
(`TauCeti.isTensorZeroDivisor_tensorUnit_zero`). Zero objects are not assumed to be absorbing
for the tensor product.

The same criterion holds for morphisms with only zero morphisms in the factors
(`TauCeti.noTensorZeroDivisorsHom_prod_iff`).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Prod ZeroObject

variable {C D : Type*} [Category* C] [Category* D]

namespace TauCeti

variable [MonoidalCategory C] [MonoidalCategory D]

section Objects

variable [HasZeroObject C] [HasZeroObject D]

/-- If both tensor units are nonzero, then `(𝟙, 0)` is a tensor zero-divisor in the product
category: it annihilates the nonzero object `(0, 𝟙)`. -/
theorem isTensorZeroDivisor_tensorUnit_zero (hC : ¬ IsZero (𝟙_ C)) (hD : ¬ IsZero (𝟙_ D)) :
    IsTensorZeroDivisor (𝟙_ C, (0 : D)) := by
  apply isTensorZeroDivisor_iff.mpr
  exact ⟨fun h ↦ hC ((Prod.isZero_iff _).mp h).1, ((0 : C), 𝟙_ D),
    fun h ↦ hD ((Prod.isZero_iff _).mp h).2,
    (Prod.isZero_iff _).mpr ⟨(isZero_zero C).of_iso (λ_ _), (isZero_zero D).of_iso (ρ_ _)⟩⟩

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
        ((Prod.isZero_iff _).mpr ⟨hxy, (isZero_zero D).of_iso (λ_ _)⟩)).imp
          (fun hz ↦ ((Prod.isZero_iff _).mp hz).1) (fun hz ↦ ((Prod.isZero_iff _).mp hz).1)
    · intro X Y hxy
      exact (hp (𝟙_ C, X) (0, Y)
        ((Prod.isZero_iff _).mpr ⟨(isZero_zero C).of_iso (λ_ _), hxy⟩)).imp
          (fun hz ↦ ((Prod.isZero_iff _).mp hz).2) (fun hz ↦ ((Prod.isZero_iff _).mp hz).2)
    · by_contra! hn
      exact noTensorZeroDivisors_def.mp h _ (isTensorZeroDivisor_tensorUnit_zero hn.1 hn.2)
  · rintro ⟨hC, hD, hu⟩
    apply noTensorZeroDivisors_iff.mpr
    rintro ⟨X, Y⟩ ⟨Z, W⟩ h
    obtain ⟨hx, hy⟩ : IsZero (X ⊗ Z) ∧ IsZero (Y ⊗ W) := (Prod.isZero_iff _).mp h
    rw [Prod.isZero_iff, Prod.isZero_iff]
    rcases hu with hu | hu
    · obtain ⟨hX, hZ⟩ := hu.isZero_and_isZero_of_tensorUnit_of_tensorObj hx
      exact (noTensorZeroDivisors_iff.mp hD Y W hy).imp (And.intro hX) (And.intro hZ)
    · obtain ⟨hY, hW⟩ := hu.isZero_and_isZero_of_tensorUnit_of_tensorObj hy
      exact (noTensorZeroDivisors_iff.mp hC X Z hx).imp
        (fun a ↦ ⟨a, hY⟩) (fun a ↦ ⟨a, hW⟩)

end Objects

section Morphisms

variable [HasZeroMorphisms C] [HasZeroMorphisms D]

private theorem tensor_id_unit_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    f ⊗ₘ 𝟙 (𝟙_ C) = 0 ↔ f = 0 := by
  rw [tensorHom_id, ← cancel_mono (ρ_ Y).hom, rightUnitor_naturality, zero_comp,
    ← cancel_epi (ρ_ X).hom, comp_zero]

private theorem id_unit_tensor_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    𝟙 (𝟙_ C) ⊗ₘ f = 0 ↔ f = 0 := by
  rw [id_tensorHom, ← cancel_mono (λ_ Y).hom, leftUnitor_naturality, zero_comp,
    ← cancel_epi (λ_ X).hom, comp_zero]

/-- When the tensor unit is zero, a vanishing tensor product of morphisms forces both
morphisms to vanish, even if tensoring does not preserve zero morphisms. -/
theorem _root_.CategoryTheory.Limits.IsZero.eq_zero_and_eq_zero_of_tensorUnit_of_tensorHom
    (hu : IsZero (𝟙_ C)) {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W}
    (h : f ⊗ₘ g = 0) : f = 0 ∧ g = 0 := by
  have e := (IsZero.iff_id_eq_zero _).mp hu
  constructor
  · have a := congrArg (fun k => (𝟙 X ⊗ₘ (0 : 𝟙_ C ⟶ Z)) ≫ k ≫
        (𝟙 Y ⊗ₘ (0 : W ⟶ 𝟙_ C))) h
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, comp_zero,
      zero_comp] at a
    exact (tensor_id_unit_eq_zero_iff f).mp (by rw [e]; exact a)
  · have a := congrArg (fun k => ((0 : 𝟙_ C ⟶ X) ⊗ₘ 𝟙 Z) ≫ k ≫
        ((0 : Y ⟶ 𝟙_ C) ⊗ₘ 𝟙 W)) h
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, comp_zero,
      zero_comp] at a
    exact (id_unit_tensor_eq_zero_iff g).mp (by rw [e]; exact a)

/-- The product criterion for morphisms requires only zero morphisms in each factor. -/
theorem noTensorZeroDivisorsHom_prod_iff :
    NoTensorZeroDivisorsHom (C × D) ↔
      NoTensorZeroDivisorsHom C ∧ NoTensorZeroDivisorsHom D ∧
        (IsZero (𝟙_ C) ∨ IsZero (𝟙_ D)) := by
  have l := (id_unit_tensor_eq_zero_iff (0 : 𝟙_ C ⟶ 𝟙_ C)).mpr rfl
  have r := (tensor_id_unit_eq_zero_iff (0 : 𝟙_ D ⟶ 𝟙_ D)).mpr rfl
  constructor
  · intro h
    refine ⟨noTensorZeroDivisorsHom_iff.mpr ?_, noTensorZeroDivisorsHom_iff.mpr ?_, ?_⟩
    · intro X Y Z W f g hfg
      exact (noTensorZeroDivisorsHom_iff.mp h (f ×ₘ (0 : 𝟙_ D ⟶ 𝟙_ D)) (g ×ₘ 𝟙 (𝟙_ D))
        (Prod.hom_ext hfg r)).imp (congrArg _root_.Prod.fst) (congrArg _root_.Prod.fst)
    · intro X Y Z W f g hfg
      exact (noTensorZeroDivisorsHom_iff.mp h (𝟙 (𝟙_ C) ×ₘ f) ((0 : 𝟙_ C ⟶ 𝟙_ C) ×ₘ g)
        (Prod.hom_ext l hfg)).imp (congrArg _root_.Prod.snd) (congrArg _root_.Prod.snd)
    · rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
      exact (noTensorZeroDivisorsHom_iff.mp h (𝟙 (𝟙_ C) ×ₘ (0 : 𝟙_ D ⟶ 𝟙_ D))
        ((0 : 𝟙_ C ⟶ 𝟙_ C) ×ₘ 𝟙 (𝟙_ D))
        (Prod.hom_ext l r)).imp (congrArg _root_.Prod.fst) (congrArg _root_.Prod.snd)
  · rintro ⟨hC, hD, hu⟩
    apply noTensorZeroDivisorsHom_iff.mpr
    intro X Y Z W f g h
    have a : f.1 ⊗ₘ g.1 = 0 := congrArg _root_.Prod.fst h
    have b : f.2 ⊗ₘ g.2 = 0 := congrArg _root_.Prod.snd h
    rcases hu with hu | hu
    · obtain ⟨hf, hg⟩ := hu.eq_zero_and_eq_zero_of_tensorUnit_of_tensorHom a
      exact (noTensorZeroDivisorsHom_iff.mp hD _ _ b).imp
        (Prod.hom_ext hf) (Prod.hom_ext hg)
    · obtain ⟨hf, hg⟩ := hu.eq_zero_and_eq_zero_of_tensorUnit_of_tensorHom b
      exact (noTensorZeroDivisorsHom_iff.mp hC _ _ a).imp
        (fun e ↦ Prod.hom_ext e hf) (fun e ↦ Prod.hom_ext e hg)

end Morphisms

end TauCeti
