/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Opposite
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Basic
public import TauCeti.Basic.Opposite

/-!
# The 1-cell opposite of a Gray monoid

The 1-cell opposite reverses both 1-morphism composition and the order of the tensor product,
while retaining the direction of 2-morphisms. Its tensorator is the transported forward
tensorator with the two inputs reversed.

The unwrapping lemmas live in Mathlib's namespace `Bicategory.Opposite` of the 1-cell opposite,
next to `Bicategory.Opposite.hom2_ext`. The 2-cell dual `Co B` has unwrapping lemmas of the same
shape in `TauCeti.SemistrictMonoidal`; those keep the tensor order.

## Main declarations

* `TauCeti.SemistrictMonoidal.instSemistrictMonoidalOpposite`: the reversed-tensor semistrict
  monoidal structure on `Bᵒᵖ`.
* `Bicategory.Opposite.unop_tensorLeftMap`, `Bicategory.Opposite.unop_tensorRightMap`:
  unwrapping swaps left and right tensoring of 1-morphisms.
* `Bicategory.Opposite.unop2_tensorator_hom`: unwrapping the tensorator reverses its inputs.

## References

* J. W. Barrett, C. Meusburger, G. Schaumann, *Gray categories with duals and their diagrams*,
  Definition 4.1(2) and Lemma 4.2.
-/

public section

universe w v u

namespace TauCeti.SemistrictMonoidal

open CategoryTheory Bicategory Bicategory.Opposite Opposite

variable {B : Type u} [Bicategory.{w, v} B]

private theorem op2_heq {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {η : f ⟶ g} {θ : f' ⟶ g'} (ha : a = a') (hb : b = b')
    (hf : f ≍ f') (hg : g ≍ g') (h : η ≍ θ) : op2 η ≍ op2 θ := by
  subst a' b'
  cases hf
  cases hg
  cases h
  rfl

/-- The semistrict monoidal structure on the 1-cell opposite, with reversed tensor order. -/
instance instSemistrictMonoidalOpposite [SemistrictMonoidal B] : SemistrictMonoidal Bᵒᵖ where
  toStrict := Bicategory.Opposite.instStrict
  tensorObj a b := op (b.unop ⊠ a.unop)
  tensorUnit := op tensorUnit
  tensorLeftMap a _ _ g := (tensorRightMap g.unop a.unop).op
  tensorRightMap f b := (tensorLeftMap b.unop f.unop).op
  tensorLeftMap₂ a _ _ _ _ η := op2 (tensorRightMap₂ η.unop2 a.unop)
  tensorRightMap₂ η b := op2 (tensorLeftMap₂ b.unop η.unop2)
  tensorLeftMap₂_whiskerLeft a _ _ _ g _ _ η := by
    apply hom2_ext
    simpa [unop2_eqToHom] using
      tensorRightMap₂_whiskerRight η.unop2 g.unop a.unop
  tensorLeftMap₂_whiskerRight a _ _ _ _ _ η h := by
    apply hom2_ext
    simpa [unop2_eqToHom] using
      tensorRightMap₂_whiskerLeft h.unop η.unop2 a.unop
  tensorRightMap₂_whiskerLeft f _ _ η b := by
    apply hom2_ext
    simpa [unop2_eqToHom] using
      tensorLeftMap₂_whiskerRight b.unop η.unop2 f.unop
  tensorRightMap₂_whiskerRight η h b := by
    apply hom2_ext
    simpa [unop2_eqToHom] using
      tensorLeftMap₂_whiskerLeft b.unop h.unop η.unop2
  tensorator f g := (tensorator g.unop f.unop).op2_unop
  tensorObj_assoc a b c := congrArg op (tensorObj_assoc c.unop b.unop a.unop).symm
  tensorUnit_tensorObj a := congrArg op (tensorObj_tensorUnit a.unop)
  tensorObj_tensorUnit a := congrArg op (tensorUnit_tensorObj a.unop)
  tensorLeftMap_tensorUnit g := Opposite.op_heq (tensorRightMap_tensorUnit g.unop)
  tensorLeftMap₂_tensorUnit η := by
    simpa only [op2_unop2] using op2_heq
      (tensorObj_tensorUnit _) (tensorObj_tensorUnit _)
      (tensorRightMap_tensorUnit _) (tensorRightMap_tensorUnit _)
      (tensorRightMap₂_tensorUnit η.unop2)
  tensorRightMap_tensorUnit f := Opposite.op_heq (tensorLeftMap_tensorUnit f.unop)
  tensorRightMap₂_tensorUnit η := by
    simpa only [op2_unop2] using op2_heq
      (tensorUnit_tensorObj _) (tensorUnit_tensorObj _)
      (tensorLeftMap_tensorUnit _) (tensorLeftMap_tensorUnit _)
      (tensorLeftMap₂_tensorUnit η.unop2)
  tensorLeftMap_tensorObj a b _ _ g :=
    Opposite.op_heq (tensorRightMap_tensorObj g.unop b.unop a.unop)
  tensorLeftMap₂_tensorObj a b _ _ _ _ η := by
    simpa only [Quiver.Hom.unop_op, unop2_op2] using op2_heq
      (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
      (tensorRightMap_tensorObj _ _ _) (tensorRightMap_tensorObj _ _ _)
      (tensorRightMap₂_tensorObj η.unop2 b.unop a.unop)
  tensorLeftMap_tensorRightMap a _ _ g b :=
    Opposite.op_heq (tensorLeftMap_tensorRightMap b.unop g.unop a.unop).symm
  tensorLeftMap₂_tensorRightMap₂ a _ _ _ _ η b := by
    exact op2_heq (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _)
      (tensorLeftMap_tensorRightMap _ _ _).symm (tensorLeftMap_tensorRightMap _ _ _).symm
      (tensorLeftMap₂_tensorRightMap₂ b.unop η.unop2 a.unop).symm
  tensorRightMap_tensorObj f a b :=
    Opposite.op_heq (tensorLeftMap_tensorObj b.unop a.unop f.unop)
  tensorRightMap₂_tensorObj η a b := by
    exact op2_heq (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _)
      (tensorLeftMap_tensorObj _ _ _) (tensorLeftMap_tensorObj _ _ _)
      (tensorLeftMap₂_tensorObj b.unop a.unop η.unop2)
  tensorator_hom_naturality_left η g := by
    apply hom2_ext
    simpa using tensorator_hom_naturality_right g.unop η.unop2
  tensorator_hom_naturality_right f _ _ θ := by
    apply hom2_ext
    simpa using tensorator_hom_naturality_left θ.unop2 f.unop
  tensorator_hom_comp_left f g h := by
    apply hom2_ext
    simpa [unop2_eqToHom] using tensorator_hom_comp_right h.unop g.unop f.unop
  tensorator_hom_comp_right f g h := by
    apply hom2_ext
    simpa [unop2_eqToHom] using tensorator_hom_comp_left h.unop g.unop f.unop
  tensorator_hom_tensorLeftMap a _ _ _ _ f g := by
    -- Unfold the tensor fields of this instance and the hom projection of Iso.op2_unop.
    change op2 (tensorator g.unop (tensorRightMap f.unop a.unop)).hom ≍
      op2 (tensorRightMap₂ (tensorator g.unop f.unop).hom a.unop)
    apply op2_heq (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
    · simpa only [tensorRightMap_comp] using Bicategory.comp_heq
        (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
        (tensorObj_assoc _ _ _).symm (tensorLeftMap_tensorRightMap _ _ _)
        (tensorRightMap_tensorObj _ _ _)
    · simpa only [tensorRightMap_comp] using Bicategory.comp_heq
        (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
        (tensorObj_assoc _ _ _).symm (tensorRightMap_tensorObj _ _ _)
        (tensorLeftMap_tensorRightMap _ _ _)
    · simpa using tensorator_hom_tensorRightMap_right g.unop f.unop a.unop
  tensorator_hom_tensorRightMap_left f b _ _ g := by
    -- Unfold the tensor fields of this instance and the hom projection of Iso.op2_unop.
    change op2 (tensorator g.unop (tensorLeftMap b.unop f.unop)).hom ≍
      op2 (tensorator (tensorRightMap g.unop b.unop) f.unop).hom
    apply op2_heq (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
    · exact Bicategory.comp_heq (tensorObj_assoc _ _ _).symm
        (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
        (tensorLeftMap_tensorObj _ _ _).symm (tensorRightMap_tensorObj _ _ _)
    · exact Bicategory.comp_heq (tensorObj_assoc _ _ _).symm
        (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
        (tensorRightMap_tensorObj _ _ _) (tensorLeftMap_tensorObj _ _ _).symm
    · simpa using (tensorator_hom_tensorRightMap_left g.unop b.unop f.unop).symm
  tensorator_hom_tensorRightMap_right f g b := by
    -- Unfold the tensor fields of this instance and the hom projection of Iso.op2_unop.
    change op2 (tensorator (tensorLeftMap b.unop g.unop) f.unop).hom ≍
      op2 (tensorLeftMap₂ b.unop (tensorator g.unop f.unop).hom)
    apply op2_heq (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _)
    · simpa only [tensorLeftMap_comp] using Bicategory.comp_heq
        (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _)
        (tensorLeftMap_tensorObj _ _ _) (tensorLeftMap_tensorRightMap _ _ _).symm
    · simpa only [tensorLeftMap_comp] using Bicategory.comp_heq
        (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _)
        (tensorLeftMap_tensorRightMap _ _ _).symm (tensorLeftMap_tensorObj _ _ _)
    · simpa using tensorator_hom_tensorLeftMap b.unop g.unop f.unop

end TauCeti.SemistrictMonoidal

namespace Bicategory.Opposite

open CategoryTheory TauCeti.SemistrictMonoidal

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] [TauCeti.SemistrictMonoidal B]

@[simp]
theorem unop_tensorObj (a b : Bᵒᵖ) : (a ⊠ b).unop = b.unop ⊠ a.unop := (rfl)

@[simp]
theorem unop_tensorUnit : (tensorUnit (B := Bᵒᵖ)).unop = tensorUnit := (rfl)

@[simp]
theorem unop_tensorLeftMap (a : Bᵒᵖ) {b c : Bᵒᵖ} (g : b ⟶ c) :
    (tensorLeftMap a g).unop = tensorRightMap g.unop a.unop := (rfl)

@[simp]
theorem unop_tensorRightMap {a b : Bᵒᵖ} (f : a ⟶ b) (c : Bᵒᵖ) :
    (tensorRightMap f c).unop = tensorLeftMap c.unop f.unop := (rfl)

/-- Removing the 1-cell opposite swaps left tensoring of a 2-morphism with right tensoring. -/
@[simp]
theorem unop2_tensorLeftMap₂ (a : Bᵒᵖ) {b c : Bᵒᵖ} {g g' : b ⟶ c} (η : g ⟶ g') :
    (tensorLeftMap₂ a η).unop2 = tensorRightMap₂ η.unop2 a.unop := (rfl)

/-- Removing the 1-cell opposite swaps right tensoring of a 2-morphism with left tensoring. -/
@[simp]
theorem unop2_tensorRightMap₂ {a b : Bᵒᵖ} {f f' : a ⟶ b} (η : f ⟶ f') (c : Bᵒᵖ) :
    (tensorRightMap₂ η c).unop2 = tensorLeftMap₂ c.unop η.unop2 := (rfl)

/-- The forward opposite tensorator unwraps to the forward tensorator with reversed inputs. -/
@[simp]
theorem unop2_tensorator_hom {a b c d : Bᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorator f g).hom.unop2 = (tensorator g.unop f.unop).hom := (rfl)

/-- The inverse opposite tensorator unwraps to the inverse tensorator with reversed inputs. -/
@[simp]
theorem unop2_tensorator_inv {a b c d : Bᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorator f g).inv.unop2 = (tensorator g.unop f.unop).inv := (rfl)

end Bicategory.Opposite
