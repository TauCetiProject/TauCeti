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

private theorem op₂_eqToHom {a b : B} {f g : a ⟶ b} (h : f = g) :
    op2 (eqToHom h) = eqToHom (congrArg Quiver.Hom.op h) := by
  subst g
  rfl

private theorem unop₂_eqToHom {a b : Bᵒᵖ} {f g : a ⟶ b} (h : f = g) :
    (eqToHom h).unop2 = eqToHom (congrArg Quiver.Hom.unop h) := by
  subst g
  rfl

/-- The semistrict monoidal structure on the 1-cell opposite, with reversed tensor order. -/
instance instSemistrictMonoidalOpposite [SemistrictMonoidal B] : SemistrictMonoidal Bᵒᵖ where
  toStrict := {
    id_comp := fun f => congrArg Quiver.Hom.op (Strict.comp_id f.unop)
    comp_id := fun f => congrArg Quiver.Hom.op (Strict.id_comp f.unop)
    assoc := fun f g h => congrArg Quiver.Hom.op (Strict.assoc h.unop g.unop f.unop).symm
    leftUnitor_eqToIso := fun f => by
      apply Iso.ext
      change op2 (ρ_ f.unop).hom = _
      simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, op₂_eqToHom]
    rightUnitor_eqToIso := fun f => by
      apply Iso.ext
      change op2 (λ_ f.unop).hom = _
      simp only [Strict.leftUnitor_eqToIso, eqToIso.hom, op₂_eqToHom]
    associator_eqToIso := fun f g h => by
      apply Iso.ext
      change op2 (α_ h.unop g.unop f.unop).inv = _
      simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, op₂_eqToHom] }
  tensorObj a b := op (b.unop ⊠ a.unop)
  tensorUnit := op tensorUnit
  tensorLeftMap a _ _ g := (tensorRightMap g.unop a.unop).op
  tensorRightMap f b := (tensorLeftMap b.unop f.unop).op
  tensorLeftMap₂ a _ _ _ _ η := op2 (tensorRightMap₂ η.unop2 a.unop)
  tensorRightMap₂ η b := op2 (tensorLeftMap₂ b.unop η.unop2)
  tensorLeftMap₂_whiskerLeft a _ _ _ g _ _ η := by
    apply hom2_ext
    simpa [unop₂_eqToHom] using
      tensorRightMap₂_whiskerRight η.unop2 g.unop a.unop
  tensorLeftMap₂_whiskerRight a _ _ _ _ _ η h := by
    apply hom2_ext
    simpa [unop₂_eqToHom] using
      tensorRightMap₂_whiskerLeft h.unop η.unop2 a.unop
  tensorRightMap₂_whiskerLeft f _ _ η b := by
    apply hom2_ext
    simpa [unop₂_eqToHom] using
      tensorLeftMap₂_whiskerRight b.unop η.unop2 f.unop
  tensorRightMap₂_whiskerRight η h b := by
    apply hom2_ext
    simpa [unop₂_eqToHom] using
      tensorLeftMap₂_whiskerLeft b.unop h.unop η.unop2
  tensorator f g := (tensorator g.unop f.unop).op2_unop
  tensorObj_assoc a b c := congrArg op (tensorObj_assoc c.unop b.unop a.unop).symm
  tensorUnit_tensorObj a := congrArg op (tensorObj_tensorUnit a.unop)
  tensorObj_tensorUnit a := congrArg op (tensorUnit_tensorObj a.unop)
  tensorLeftMap_tensorUnit g := Opposite.op_heq (tensorRightMap_tensorUnit g.unop)
  tensorLeftMap₂_tensorUnit η := by
    congr 1
    · exact tensorObj_tensorUnit _
    · exact tensorObj_tensorUnit _
    · exact tensorRightMap_tensorUnit _
    · exact tensorRightMap_tensorUnit _
    · exact tensorRightMap₂_tensorUnit η.unop2
  tensorRightMap_tensorUnit f := Opposite.op_heq (tensorLeftMap_tensorUnit f.unop)
  tensorRightMap₂_tensorUnit η := by
    congr 1
    · exact tensorUnit_tensorObj _
    · exact tensorUnit_tensorObj _
    · exact tensorLeftMap_tensorUnit _
    · exact tensorLeftMap_tensorUnit _
    · exact tensorLeftMap₂_tensorUnit η.unop2
  tensorLeftMap_tensorObj a b _ _ g :=
    Opposite.op_heq (tensorRightMap_tensorObj g.unop b.unop a.unop)
  tensorLeftMap₂_tensorObj a b _ _ _ _ η :=
    by
      congr 1 <;> simp only [Quiver.Hom.unop_op, unop2_op2] <;> first
        | exact (tensorObj_assoc _ _ _).symm
        | exact tensorRightMap_tensorObj _ _ _
        | exact tensorRightMap₂_tensorObj η.unop2 b.unop a.unop
  tensorLeftMap_tensorRightMap a _ _ g b :=
    Opposite.op_heq (tensorLeftMap_tensorRightMap b.unop g.unop a.unop).symm
  tensorLeftMap₂_tensorRightMap₂ a _ _ _ _ η b :=
    by
      congr 1 <;> first
        | exact tensorObj_assoc _ _ _
        | exact (tensorLeftMap_tensorRightMap _ _ _).symm
        | exact (tensorLeftMap₂_tensorRightMap₂ b.unop η.unop2 a.unop).symm
  tensorRightMap_tensorObj f a b :=
    Opposite.op_heq (tensorLeftMap_tensorObj b.unop a.unop f.unop)
  tensorRightMap₂_tensorObj η a b :=
    by
      congr 1 <;> first
        | exact tensorObj_assoc _ _ _
        | exact tensorLeftMap_tensorObj _ _ _
        | exact tensorLeftMap₂_tensorObj b.unop a.unop η.unop2
  tensorator_hom_naturality_left η g := by
    apply hom2_ext
    simpa using tensorator_hom_naturality_right g.unop η.unop2
  tensorator_hom_naturality_right f _ _ θ := by
    apply hom2_ext
    simpa using tensorator_hom_naturality_left θ.unop2 f.unop
  tensorator_hom_comp_left f g h := by
    apply hom2_ext
    simpa [unop₂_eqToHom] using tensorator_hom_comp_right h.unop g.unop f.unop
  tensorator_hom_comp_right f g h := by
    apply hom2_ext
    simpa [unop₂_eqToHom] using tensorator_hom_comp_left h.unop g.unop f.unop
  tensorator_hom_tensorLeftMap a _ _ _ _ f g :=
    by
      change op2 (tensorator g.unop (tensorRightMap f.unop a.unop)).hom ≍
        op2 (tensorRightMap₂ (tensorator g.unop f.unop).hom a.unop)
      congr 1 <;> (try simp only [tensorRightMap_comp]) <;> first
        | exact (tensorObj_assoc _ _ _).symm
        | (apply Bicategory.comp_heq <;> first
            | exact (tensorObj_assoc _ _ _).symm
            | exact tensorLeftMap_tensorRightMap _ _ _
            | exact tensorRightMap_tensorObj _ _ _)
        | simpa using tensorator_hom_tensorRightMap_right g.unop f.unop a.unop
  tensorator_hom_tensorRightMap_left f b _ _ g :=
    by
      change op2 (tensorator g.unop (tensorLeftMap b.unop f.unop)).hom ≍
        op2 (tensorator (tensorRightMap g.unop b.unop) f.unop).hom
      congr 1 <;> first
        | exact (tensorObj_assoc _ _ _).symm
        | (apply Bicategory.comp_heq <;> first
            | exact (tensorObj_assoc _ _ _).symm
            | exact (tensorLeftMap_tensorObj _ _ _).symm
            | exact tensorRightMap_tensorObj _ _ _)
        | simpa using (tensorator_hom_tensorRightMap_left g.unop b.unop f.unop).symm
  tensorator_hom_tensorRightMap_right f g b :=
    by
      change op2 (tensorator (tensorLeftMap b.unop g.unop) f.unop).hom ≍
        op2 (tensorLeftMap₂ b.unop (tensorator g.unop f.unop).hom)
      congr 1 <;> (try simp only [tensorLeftMap_comp]) <;> first
        | exact tensorObj_assoc _ _ _
        | (apply Bicategory.comp_heq <;> first
            | exact tensorObj_assoc _ _ _
            | exact tensorLeftMap_tensorObj _ _ _
            | exact (tensorLeftMap_tensorRightMap _ _ _).symm)
        | simpa using tensorator_hom_tensorLeftMap b.unop g.unop f.unop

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
