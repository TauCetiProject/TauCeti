/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.PartialTrace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Pivotal traces and partial traces of double braidings

The trace of a double braiding is invariant under isomorphisms in both arguments.
With the tensor unit it gives the left dimension. In a spherical category, taking
both right duals reverses the arguments without changing the trace.

Taking the left partial trace of the double braiding `(β_ X Y).hom ≫ (β_ Y X).hom` over `X` yields
an endomorphism of `Y` that is natural in `Y`, invariant under isomorphism in `X`, the identity on
`Y` when `X = 𝟙_ C`, multiplicative on tensor products `X₁ ⊗ X₂`, and additive on binary
biproducts `X₁ ⊞ X₂`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.13
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [PivotalCategory C]

/-- The left trace of the double braiding `β_(X, Y) ≫ β_(Y, X)` only depends on `X` and `Y` up to
isomorphism. -/
theorem _root_.CategoryTheory.Iso.leftTrace_braiding_comp_braiding_congr
    {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') :
    leftTrace ((β_ X' Y').hom ≫ (β_ Y' X').hom) = leftTrace ((β_ X Y).hom ≫ (β_ Y X).hom) := by
  -- the double braiding is natural, so it is conjugated by `eX ⊗ eY`
  have h : (β_ X' Y').hom ≫ (β_ Y' X').hom =
      (eX ⊗ᵢ eY).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (eX ⊗ᵢ eY).hom := by
    rw [Iso.eq_inv_comp, tensorIso_hom, braiding_naturality_assoc, braiding_naturality,
      Category.assoc]
  rw [h, leftTrace_conj]

/-- The double braiding with the unit object is the identity, so its left trace is the left
dimension. -/
theorem leftTrace_braiding_unit_comp_braiding (X : C) :
    leftTrace ((β_ (𝟙_ C) X).hom ≫ (β_ X (𝟙_ C)).hom) = leftDim X := by
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id, leftTrace_id, leftDim_congr (λ_ X)]

/-- In a spherical category, the left trace of the double braiding of `Xᘁ ⊗ Yᘁ` is that of
`Y ⊗ X`: the double braiding of `Xᘁ ⊗ Yᘁ` is the mate of the double braiding of `Y ⊗ X` with
respect to the tensor product pairing, and the trace of a mate is the trace. -/
theorem leftTrace_braiding_comp_braiding_rightDual [SphericalCategory C] (X Y : C) :
    leftTrace ((β_ (Xᘁ : C) (Yᘁ : C)).hom ≫ (β_ (Yᘁ : C) (Xᘁ : C)).hom) =
      leftTrace ((β_ Y X).hom ≫ (β_ X Y).hom) := by
  let p : ExactPairing (Y ⊗ X) ((Xᘁ : C) ⊗ (Yᘁ : C)) := ExactPairing.tensor
  let q : ExactPairing (Y ⊗ X) ((Y ⊗ X)ᘁ) := HasRightDual.exact
  set f := (β_ Y X).hom ≫ (β_ X Y).hom
  -- the mate of `f` for the tensor product pairing is the double braiding of `Xᘁ ⊗ Yᘁ`
  have h₁ : ExactPairing.rightMate p p f =
      (β_ (Xᘁ : C) (Yᘁ : C)).hom ≫ (β_ (Yᘁ : C) (Xᘁ : C)).hom :=
    ExactPairing.rightHom_ext (X := Y ⊗ X) (by
      rw [ExactPairing.rightMate_comp_evaluation]
      exact whiskerLeft_braiding_comp_braiding_comp_tensor_evaluation Y (Yᘁ) X (Xᘁ))
  -- and it is conjugate to Mathlib's mate `fᘁ`
  have h₂ : ExactPairing.rightMate p p f =
      (rightDualIso p q).hom ≫ fᘁ ≫ (rightDualIso p q).inv := by
    rw [ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_inv,
      rightAdjointMate_eq_rightMate, ← ExactPairing.comp_rightMate,
      ← ExactPairing.comp_rightMate, Category.id_comp, Category.comp_id]
  rw [← h₁, h₂, ← trace_eq_leftTrace, ← trace_eq_leftTrace, ← trace_rightAdjointMate f]
  exact trace_conj (rightDualIso p q).symm (fᘁ)

section PartialTrace

/-- The left partial trace of the double braiding over `X` is natural in the untraced object `Y`. -/
@[reassoc]
theorem leftPartialTrace_braiding_comp_braiding_naturality (X : C) {Y Z : C} (f : Y ⟶ Z) :
    f ≫ leftPartialTrace ((β_ X Z).hom ≫ (β_ Z X).hom) =
      leftPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ f := by
  rw [← leftPartialTrace_whiskerLeft_comp, ← leftPartialTrace_comp_whiskerLeft]
  congr 1
  rw [braiding_naturality_right_assoc, braiding_naturality_left, Category.assoc]

/-- The left partial trace of the double braiding over `X` depends on `X` only up to
isomorphism. -/
theorem _root_.CategoryTheory.Iso.leftPartialTrace_braiding_comp_braiding_congr
    {X X' : C} (eX : X ≅ X') (Y : C) :
    leftPartialTrace ((β_ X' Y).hom ≫ (β_ Y X').hom) =
      leftPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom) := by
  have h : (β_ X' Y).hom ≫ (β_ Y X').hom =
      eX.inv ▷ Y ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ eX.hom ▷ Y := by
    rw [Category.assoc, braiding_naturality_left_assoc, braiding_naturality_right_assoc,
      ← comp_whiskerRight, eX.inv_hom_id, id_whiskerRight, Category.comp_id]
  rw [h, leftPartialTrace_conj_whiskerRight]

/-- The left partial trace of the double braiding with the tensor unit is the identity. -/
theorem leftPartialTrace_braiding_unit_comp_braiding (Y : C) :
    leftPartialTrace ((β_ (𝟙_ C) Y).hom ≫ (β_ Y (𝟙_ C)).hom) = 𝟙 Y := by
  simp [leftPartialTrace_unit, braiding_tensorUnit_left, braiding_tensorUnit_right]

/-- **Multiplicativity of the double-braiding partial trace**: the left partial trace of the
double braiding over `X₁ ⊗ X₂` is the composite of those over `X₂` and `X₁`. -/
theorem leftPartialTrace_braiding_tensor_comp_braiding (X₁ X₂ Y : C) :
    leftPartialTrace ((β_ (X₁ ⊗ X₂) Y).hom ≫ (β_ Y (X₁ ⊗ X₂)).hom) =
      leftPartialTrace ((β_ X₂ Y).hom ≫ (β_ Y X₂).hom) ≫
        leftPartialTrace ((β_ X₁ Y).hom ≫ (β_ Y X₁).hom) := by
  rw [leftPartialTrace_tensorObj]
  have hhex : (α_ X₁ X₂ Y).inv ≫ ((β_ (X₁ ⊗ X₂) Y).hom ≫ (β_ Y (X₁ ⊗ X₂)).hom) ≫
        (α_ X₁ X₂ Y).hom =
      X₁ ◁ (β_ X₂ Y).hom ≫
        ((α_ X₁ Y X₂).inv ≫ ((β_ X₁ Y).hom ≫ (β_ Y X₁).hom) ▷ X₂ ≫ (α_ X₁ Y X₂).hom) ≫
          X₁ ◁ (β_ Y X₂).hom := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
    simp [comp_whiskerRight]
  rw [hhex, leftPartialTrace_whiskerLeft_comp, leftPartialTrace_comp_whiskerLeft,
    leftPartialTrace_whiskerRight, braiding_naturality_left,
    ← Category.assoc, leftPartialTrace_comp_whiskerLeft]

/-- The left partial trace of the double braiding is additive over binary biproducts in the traced
factor. -/
theorem leftPartialTrace_braiding_biprod_comp_braiding [Preadditive C] [MonoidalPreadditive C]
    (X₁ X₂ Y : C) [Limits.HasBinaryBiproduct X₁ X₂] :
    leftPartialTrace ((β_ (X₁ ⊞ X₂) Y).hom ≫ (β_ Y (X₁ ⊞ X₂)).hom) =
      leftPartialTrace ((β_ X₁ Y).hom ≫ (β_ Y X₁).hom) +
        leftPartialTrace ((β_ X₂ Y).hom ≫ (β_ Y X₂).hom) := by
  rw [leftPartialTrace_biprod]
  congr 1
  · congr 1
    rw [Category.assoc, braiding_naturality_left_assoc, braiding_naturality_right_assoc,
      ← comp_whiskerRight, Limits.biprod.inl_fst, id_whiskerRight, Category.comp_id]
  · congr 1
    rw [Category.assoc, braiding_naturality_left_assoc, braiding_naturality_right_assoc,
      ← comp_whiskerRight, Limits.biprod.inr_snd, id_whiskerRight, Category.comp_id]

end PartialTrace

end TauCeti
