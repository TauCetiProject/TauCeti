/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Cartesian products of pseudo double categories

Given two pseudo double categories `D` and `E`, the product category `D × E` carries a pseudo
double category structure whose loose arrows and cells are pairs of loose arrows and cells in `D`
and `E`, with all operations and coherence cells computed componentwise.

## Main declarations

* `TauCeti.instPseudoDoubleCategoryProd`: the product pseudo double category on `D × E`.
* `TauCeti.PseudoDoubleCategory.Prod.looseHomEquiv`: equivalence identifying the globular
  hom-category `LooseHom a b` in `D × E` with `LooseHom a.1 b.1 × LooseHom a.2 b.2`.
* `TauCeti.PseudoDoubleCategory.Prod.looseBicatToProd` and
  `TauCeti.PseudoDoubleCategory.Prod.looseBicatOfProd`: mutually inverse strict pseudofunctors
  identifying `LooseBicat (D × E)` with Mathlib's product bicategory `LooseBicat D × LooseBicat E`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

section Struct

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategoryStruct.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategoryStruct.{u₂, v₂, w₂, x₂} E]

/-- The componentwise pseudo double category operations on a product category `D × E`. -/
instance instPseudoDoubleCategoryStructProd :
    PseudoDoubleCategoryStruct.{max u₁ u₂, max v₁ v₂, max w₁ w₂, max x₁ x₂} (D × E) where
  Loose a b := Loose a.1 b.1 × Loose a.2 b.2
  Cell m n f g := Cell m.1 n.1 f.1 g.1 × Cell m.2 n.2 f.2 g.2
  looseId a := (looseId a.1, looseId a.2)
  looseComp m n := (m.1 ⊙ n.1, m.2 ⊙ n.2)
  cellId m := (cellId m.1, cellId m.2)
  vcomp α β hf hg :=
    (vcomp α.1 β.1 (congrArg Prod.fst hf) (congrArg Prod.fst hg),
      vcomp α.2 β.2 (congrArg Prod.snd hf) (congrArg Prod.snd hg))
  unitCell f := (unitCell f.1, unitCell f.2)
  hcomp α β := (hcomp α.1 β.1, hcomp α.2 β.2)
  leftUnitor m := (leftUnitor m.1, leftUnitor m.2)
  leftUnitorInv m := (leftUnitorInv m.1, leftUnitorInv m.2)
  rightUnitor m := (rightUnitor m.1, rightUnitor m.2)
  rightUnitorInv m := (rightUnitorInv m.1, rightUnitorInv m.2)
  associator m n p := (associator m.1 n.1 p.1, associator m.2 n.2 p.2)
  associatorInv m n p := (associatorInv m.1 n.1 p.1, associatorInv m.2 n.2 p.2)

namespace PseudoDoubleCategory.Prod

-- Declarations here whose first explicit argument lives in a product `D × E` are written with
-- full `_root_.TauCeti...` names: this namespace merely groups product lemmas and is not meant
-- for `Prod` dot notation, which the dot-notation namespace lint would otherwise assume.

/-- Loose arrows in a product are determined by their two components. -/
@[ext]
theorem loose_ext {a b : D × E} {m n : Loose a b} (h₁ : m.1 = n.1) (h₂ : m.2 = n.2) :
    m = n :=
  Prod.ext h₁ h₂

/-- Cells in a product are determined by their two components. -/
@[ext]
theorem cell_ext {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} {α β : Cell m n f g} (h₁ : α.1 = β.1) (h₂ : α.2 = β.2) :
    α = β :=
  Prod.ext h₁ h₂

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.looseId_fst
    (a : D × E) : (looseId a).1 = looseId a.1 := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.looseId_snd
    (a : D × E) : (looseId a).2 = looseId a.2 := (rfl)

@[simp]
theorem looseComp_fst {a b c : D × E} (m : Loose a b) (n : Loose b c) :
    (m ⊙ n).1 = m.1 ⊙ n.1 := (rfl)

@[simp]
theorem looseComp_snd {a b c : D × E} (m : Loose a b) (n : Loose b c) :
    (m ⊙ n).2 = m.2 ⊙ n.2 := (rfl)

@[simp]
theorem cellId_fst {a b : D × E} (m : Loose a b) : (cellId m).1 = cellId m.1 := (rfl)

@[simp]
theorem cellId_snd {a b : D × E} (m : Loose a b) : (cellId m).2 = cellId m.2 := (rfl)

@[simp]
theorem vcomp_fst {a b c d e e' : D × E}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    (vcomp α β hf hg).1 = vcomp α.1 β.1 (congrArg Prod.fst hf) (congrArg Prod.fst hg) := (rfl)

@[simp]
theorem vcomp_snd {a b c d e e' : D × E}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    (vcomp α β hf hg).2 = vcomp α.2 β.2 (congrArg Prod.snd hf) (congrArg Prod.snd hg) := (rfl)

@[simp]
theorem unitCell_fst {a c : D × E} (f : a ⟶ c) : (unitCell f).1 = unitCell f.1 := (rfl)

@[simp]
theorem unitCell_snd {a c : D × E} (f : a ⟶ c) : (unitCell f).2 = unitCell f.2 := (rfl)

@[simp]
theorem hcomp_fst {a b c a' b' c' : D × E}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    (hcomp α β).1 = hcomp α.1 β.1 := (rfl)

@[simp]
theorem hcomp_snd {a b c a' b' c' : D × E}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    (hcomp α β).2 = hcomp α.2 β.2 := (rfl)

@[simp]
theorem leftUnitor_fst {a b : D × E} (m : Loose a b) : (leftUnitor m).1 = leftUnitor m.1 := (rfl)

@[simp]
theorem leftUnitor_snd {a b : D × E} (m : Loose a b) : (leftUnitor m).2 = leftUnitor m.2 := (rfl)

@[simp]
theorem leftUnitorInv_fst {a b : D × E} (m : Loose a b) :
    (leftUnitorInv m).1 = leftUnitorInv m.1 := (rfl)

@[simp]
theorem leftUnitorInv_snd {a b : D × E} (m : Loose a b) :
    (leftUnitorInv m).2 = leftUnitorInv m.2 := (rfl)

@[simp]
theorem rightUnitor_fst {a b : D × E} (m : Loose a b) : (rightUnitor m).1 = rightUnitor m.1 := (rfl)

@[simp]
theorem rightUnitor_snd {a b : D × E} (m : Loose a b) : (rightUnitor m).2 = rightUnitor m.2 := (rfl)

@[simp]
theorem rightUnitorInv_fst {a b : D × E} (m : Loose a b) :
    (rightUnitorInv m).1 = rightUnitorInv m.1 := (rfl)

@[simp]
theorem rightUnitorInv_snd {a b : D × E} (m : Loose a b) :
    (rightUnitorInv m).2 = rightUnitorInv m.2 := (rfl)

@[simp]
theorem associator_fst {a b c d : D × E} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (associator m n p).1 = associator m.1 n.1 p.1 := (rfl)

@[simp]
theorem associator_snd {a b c d : D × E} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (associator m n p).2 = associator m.2 n.2 p.2 := (rfl)

@[simp]
theorem associatorInv_fst {a b c d : D × E} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (associatorInv m n p).1 = associatorInv m.1 n.1 p.1 := (rfl)

@[simp]
theorem associatorInv_snd {a b c d : D × E} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (associatorInv m n p).2 = associatorInv m.2 n.2 p.2 := (rfl)

@[simp]
theorem cast_fst {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d} (α : Cell m n f g) (hf : f = f') (hg : g = g') :
    (α.cast hf hg).1 = α.1.cast (congrArg Prod.fst hf) (congrArg Prod.fst hg) := by
  subst hf hg
  simp

@[simp]
theorem cast_snd {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d} (α : Cell m n f g) (hf : f = f') (hg : g = g') :
    (α.cast hf hg).2 = α.2.cast (congrArg Prod.snd hf) (congrArg Prod.snd hg) := by
  subst hf hg
  simp

@[simp]
theorem globular_id_fst {a b : D × E} (m : Loose a b) : (Globular.id m).1 = Globular.id m.1 := by
  simp [Globular.id_def]

@[simp]
theorem globular_id_snd {a b : D × E} (m : Loose a b) : (Globular.id m).2 = Globular.id m.2 := by
  simp [Globular.id_def]

@[simp]
theorem globular_comp_fst {a b : D × E} {m n p : Loose a b}
    (α : Globular m n) (β : Globular n p) :
    (Globular.comp α β).1 = Globular.comp α.1 β.1 := by
  simp [Globular.comp_def]

@[simp]
theorem globular_comp_snd {a b : D × E} {m n p : Loose a b}
    (α : Globular m n) (β : Globular n p) :
    (Globular.comp α β).2 = Globular.comp α.2 β.2 := by
  simp [Globular.comp_def]

@[simp]
theorem globular_whiskerLeft_fst {a b c : D × E} (m : Loose a b) {n n' : Loose b c}
    (β : Globular n n') :
    (Globular.whiskerLeft m β).1 = Globular.whiskerLeft m.1 β.1 := by
  simp [Globular.whiskerLeft_def]

@[simp]
theorem globular_whiskerLeft_snd {a b c : D × E} (m : Loose a b) {n n' : Loose b c}
    (β : Globular n n') :
    (Globular.whiskerLeft m β).2 = Globular.whiskerLeft m.2 β.2 := by
  simp [Globular.whiskerLeft_def]

@[simp]
theorem globular_whiskerRight_fst {a b c : D × E} {m m' : Loose a b} (α : Globular m m')
    (n : Loose b c) :
    (Globular.whiskerRight α n).1 = Globular.whiskerRight α.1 n.1 := by
  simp [Globular.whiskerRight_def]

@[simp]
theorem globular_whiskerRight_snd {a b c : D × E} {m m' : Loose a b} (α : Globular m m')
    (n : Loose b c) :
    (Globular.whiskerRight α n).2 = Globular.whiskerRight α.2 n.2 := by
  simp [Globular.whiskerRight_def]

/-- Invertible cells in `D × E` correspond to pairs of invertible cells in `D` and `E`. -/
def cellIsoEquiv {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} :
    CellIso m n e₁ e₂ ≃
      CellIso m.1 n.1 ((CategoryTheory.Prod.fst D E).mapIso e₁)
          ((CategoryTheory.Prod.fst D E).mapIso e₂) ×
        CellIso m.2 n.2 ((CategoryTheory.Prod.snd D E).mapIso e₁)
          ((CategoryTheory.Prod.snd D E).mapIso e₂) where
  toFun α :=
    ( { hom := α.hom.1
        inv := α.inv.1
        hom_inv_id := congrArg Prod.fst α.hom_inv_id
        inv_hom_id := congrArg Prod.fst α.inv_hom_id },
      { hom := α.hom.2
        inv := α.inv.2
        hom_inv_id := congrArg Prod.snd α.hom_inv_id
        inv_hom_id := congrArg Prod.snd α.inv_hom_id } )
  invFun α :=
    { hom := (α.1.hom, α.2.hom)
      inv := (α.1.inv, α.2.inv)
      hom_inv_id := Prod.ext α.1.hom_inv_id α.2.hom_inv_id
      inv_hom_id := Prod.ext α.1.inv_hom_id α.2.inv_hom_id }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cellIsoEquiv_apply_fst_hom {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    (cellIsoEquiv α).1.hom = α.hom.1 := (rfl)

@[simp]
theorem cellIsoEquiv_apply_snd_hom {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    (cellIsoEquiv α).2.hom = α.hom.2 := (rfl)

@[simp]
theorem cellIsoEquiv_apply_fst_inv {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    (cellIsoEquiv α).1.inv = α.inv.1 := (rfl)

@[simp]
theorem cellIsoEquiv_apply_snd_inv {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    (cellIsoEquiv α).2.inv = α.inv.2 := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_hom
    {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m.1 n.1 ((CategoryTheory.Prod.fst D E).mapIso e₁)
        ((CategoryTheory.Prod.fst D E).mapIso e₂) ×
      CellIso m.2 n.2 ((CategoryTheory.Prod.snd D E).mapIso e₁)
        ((CategoryTheory.Prod.snd D E).mapIso e₂)) :
    (cellIsoEquiv.symm α).hom = (α.1.hom, α.2.hom) := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_inv
    {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m.1 n.1 ((CategoryTheory.Prod.fst D E).mapIso e₁)
        ((CategoryTheory.Prod.fst D E).mapIso e₂) ×
      CellIso m.2 n.2 ((CategoryTheory.Prod.snd D E).mapIso e₁)
        ((CategoryTheory.Prod.snd D E).mapIso e₂)) :
    (cellIsoEquiv.symm α).inv = (α.1.inv, α.2.inv) := (rfl)

@[simp]
theorem isIsoCell_iff {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g]
    (α : Cell m n f g) :
    letI : IsIso f.1 := (CategoryTheory.Prod.fst D E).map_isIso f
    letI : IsIso g.1 := (CategoryTheory.Prod.fst D E).map_isIso g
    letI : IsIso f.2 := (CategoryTheory.Prod.snd D E).map_isIso f
    letI : IsIso g.2 := (CategoryTheory.Prod.snd D E).map_isIso g
    IsIsoCell α ↔ IsIsoCell α.1 ∧ IsIsoCell α.2 := by
  have : IsIso f.1 := (CategoryTheory.Prod.fst D E).map_isIso f
  have : IsIso g.1 := (CategoryTheory.Prod.fst D E).map_isIso g
  have : IsIso f.2 := (CategoryTheory.Prod.snd D E).map_isIso f
  have : IsIso g.2 := (CategoryTheory.Prod.snd D E).map_isIso g
  have hf₁ : (inv f).1 = inv f.1 := (CategoryTheory.Prod.fst D E).map_inv f
  have hg₁ : (inv g).1 = inv g.1 := (CategoryTheory.Prod.fst D E).map_inv g
  have hf₂ : (inv f).2 = inv f.2 := (CategoryTheory.Prod.snd D E).map_inv f
  have hg₂ : (inv g).2 = inv g.2 := (CategoryTheory.Prod.snd D E).map_inv g
  constructor
  · rintro ⟨β, h₁, h₂⟩
    exact ⟨⟨⟨β.1.cast hf₁ hg₁, by simpa using congrArg Prod.fst h₁,
        by simpa using congrArg Prod.fst h₂⟩⟩,
      ⟨⟨β.2.cast hf₂ hg₂, by simpa using congrArg Prod.snd h₁,
        by simpa using congrArg Prod.snd h₂⟩⟩⟩
  · rintro ⟨⟨β₁, h₁₁, h₁₂⟩, ⟨β₂, h₂₁, h₂₂⟩⟩
    refine ⟨⟨(β₁.cast hf₁.symm hg₁.symm, β₂.cast hf₂.symm hg₂.symm),
      Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩⟩
    · simpa using h₁₁
    · simpa using h₂₁
    · simpa using h₁₂
    · simpa using h₂₂

end PseudoDoubleCategory.Prod

end Struct

section Lawful

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- The product `D × E` of two pseudo double categories is a pseudo double category. -/
instance instPseudoDoubleCategoryProd :
    PseudoDoubleCategory.{max u₁ u₂, max v₁ v₂, max w₁ w₂, max x₁ x₂} (D × E) where
  id_vcomp α := Prod.ext (PseudoDoubleCategory.id_vcomp α.1) (PseudoDoubleCategory.id_vcomp α.2)
  vcomp_id α := Prod.ext (PseudoDoubleCategory.vcomp_id α.1) (PseudoDoubleCategory.vcomp_id α.2)
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ :=
    Prod.ext (PseudoDoubleCategory.vcomp_assoc α.1 β.1 γ.1 _ _ _ _ _ _ _ _)
      (PseudoDoubleCategory.vcomp_assoc α.2 β.2 γ.2 _ _ _ _ _ _ _ _)
  unitCell_id a :=
    Prod.ext (PseudoDoubleCategory.unitCell_id a.1) (PseudoDoubleCategory.unitCell_id a.2)
  unitCell_comp f g _ :=
    Prod.ext (PseudoDoubleCategory.unitCell_comp f.1 g.1 _)
      (PseudoDoubleCategory.unitCell_comp f.2 g.2 _)
  hcomp_cellId m m' :=
    Prod.ext (PseudoDoubleCategory.hcomp_cellId m.1 m'.1)
      (PseudoDoubleCategory.hcomp_cellId m.2 m'.2)
  interchange α α' β β' _ _ _ :=
    Prod.ext (PseudoDoubleCategory.interchange α.1 α'.1 β.1 β'.1 _ _ _)
      (PseudoDoubleCategory.interchange α.2 α'.2 β.2 β'.2 _ _ _)
  leftUnitor_vcomp_inv m :=
    Prod.ext (PseudoDoubleCategory.leftUnitor_vcomp_inv m.1)
      (PseudoDoubleCategory.leftUnitor_vcomp_inv m.2)
  leftUnitorInv_vcomp m :=
    Prod.ext (PseudoDoubleCategory.leftUnitorInv_vcomp m.1)
      (PseudoDoubleCategory.leftUnitorInv_vcomp m.2)
  rightUnitor_vcomp_inv m :=
    Prod.ext (PseudoDoubleCategory.rightUnitor_vcomp_inv m.1)
      (PseudoDoubleCategory.rightUnitor_vcomp_inv m.2)
  rightUnitorInv_vcomp m :=
    Prod.ext (PseudoDoubleCategory.rightUnitorInv_vcomp m.1)
      (PseudoDoubleCategory.rightUnitorInv_vcomp m.2)
  associator_vcomp_inv m n p :=
    Prod.ext (PseudoDoubleCategory.associator_vcomp_inv m.1 n.1 p.1)
      (PseudoDoubleCategory.associator_vcomp_inv m.2 n.2 p.2)
  associatorInv_vcomp m n p :=
    Prod.ext (PseudoDoubleCategory.associatorInv_vcomp m.1 n.1 p.1)
      (PseudoDoubleCategory.associatorInv_vcomp m.2 n.2 p.2)
  leftUnitor_naturality α :=
    Prod.ext (PseudoDoubleCategory.leftUnitor_naturality α.1)
      (PseudoDoubleCategory.leftUnitor_naturality α.2)
  rightUnitor_naturality α :=
    Prod.ext (PseudoDoubleCategory.rightUnitor_naturality α.1)
      (PseudoDoubleCategory.rightUnitor_naturality α.2)
  associator_naturality α β γ :=
    Prod.ext (PseudoDoubleCategory.associator_naturality α.1 β.1 γ.1)
      (PseudoDoubleCategory.associator_naturality α.2 β.2 γ.2)
  pentagon m n p q :=
    Prod.ext (PseudoDoubleCategory.pentagon m.1 n.1 p.1 q.1)
      (PseudoDoubleCategory.pentagon m.2 n.2 p.2 q.2)
  triangle m n :=
    Prod.ext (PseudoDoubleCategory.triangle m.1 n.1) (PseudoDoubleCategory.triangle m.2 n.2)

namespace PseudoDoubleCategory.Prod

-- Declarations here whose first explicit argument lives in a product `D × E` are written with
-- full `_root_.TauCeti...` names: this namespace merely groups product lemmas and is not meant
-- for `Prod` dot notation, which the dot-notation namespace lint would otherwise assume.

/-- The equality globular isomorphism between pairs of loose arrows in `D × E` has forward cell the
pair of forward cells of the component equality globular isomorphisms. -/
theorem eqToIso_prod_hom {a b : D × E} {m₁ n₁ : Loose a.1 b.1} {m₂ n₂ : Loose a.2 b.2}
    (h₁ : m₁ = n₁) (h₂ : m₂ = n₂) :
    (GlobularIso.eqToIso (a := a) (b := b) (m := (m₁, m₂)) (n := (n₁, n₂)) (Prod.ext h₁ h₂)).hom =
      ((GlobularIso.eqToIso h₁).hom, (GlobularIso.eqToIso h₂).hom) := by
  subst h₁ h₂
  simp only [GlobularIso.eqToIso_rfl, CellIso.refl_hom]
  -- The identity cell in the product is the pair of component identity cells.
  rfl

-- The object maps are exposed so the dependent morphism equations below typecheck.
/-- First projection functor on globular hom-categories of `D × E`. -/
@[expose]
def _root_.TauCeti.PseudoDoubleCategory.Prod.fstLooseHom
    (a b : D × E) : LooseHom a b ⥤ LooseHom a.1 b.1 where
  obj m := Prod.fst m
  map α := Prod.fst α

/-- Second projection functor on globular hom-categories of `D × E`. -/
@[expose]
def _root_.TauCeti.PseudoDoubleCategory.Prod.sndLooseHom
    (a b : D × E) : LooseHom a b ⥤ LooseHom a.2 b.2 where
  obj m := Prod.snd m
  map α := Prod.snd α

/-- Pairing functor into the globular hom-category of `D × E`. -/
@[expose]
def _root_.TauCeti.PseudoDoubleCategory.Prod.prodLooseHom
    (a b : D × E) : LooseHom a.1 b.1 × LooseHom a.2 b.2 ⥤ LooseHom a b where
  obj m := (m.1, m.2)
  map α := (α.1, α.2)
  map_id _ := Prod.ext
    (by simp [LooseHom.id_def (a := a) (b := b)])
    (by simp [LooseHom.id_def (a := a) (b := b)])
  map_comp _ _ := Prod.ext
    (by simp [LooseHom.comp_def (a := a) (b := b)])
    (by simp [LooseHom.comp_def (a := a) (b := b)])

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.fstLooseHom_obj (a b : D × E) (m : LooseHom a b) :
    (fstLooseHom a b).obj m = Prod.fst m := (rfl)

@[simp]
theorem fstLooseHom_map {a b : D × E} {m n : LooseHom a b} (α : m ⟶ n) :
    (fstLooseHom a b).map α = Prod.fst α := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.sndLooseHom_obj (a b : D × E) (m : LooseHom a b) :
    (sndLooseHom a b).obj m = Prod.snd m := (rfl)

@[simp]
theorem sndLooseHom_map {a b : D × E} {m n : LooseHom a b} (α : m ⟶ n) :
    (sndLooseHom a b).map α = Prod.snd α := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.prodLooseHom_obj
    (a b : D × E) (m : LooseHom a.1 b.1 × LooseHom a.2 b.2) :
    (prodLooseHom a b).obj m = (m.1, m.2) := (rfl)

@[simp]
theorem prodLooseHom_map {a b : D × E} {m n : LooseHom a.1 b.1 × LooseHom a.2 b.2} (α : m ⟶ n) :
    (prodLooseHom a b).map α = (α.1, α.2) := (rfl)

/-- Equivalence identifying `LooseHom a b` in `D × E` with `LooseHom a.1 b.1 × LooseHom a.2 b.2`.
-/
def _root_.TauCeti.PseudoDoubleCategory.Prod.looseHomEquiv
    (a b : D × E) : LooseHom a b ≌ LooseHom a.1 b.1 × LooseHom a.2 b.2 :=
  IsoCat.toEquivalence
    { functor := (fstLooseHom a b).prod' (sndLooseHom a b)
      inverse := prodLooseHom a b
      unit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
      counit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl) }

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.looseHomEquiv_functor (a b : D × E) :
    (looseHomEquiv a b).functor = (fstLooseHom a b).prod' (sndLooseHom a b) := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.looseHomEquiv_inverse (a b : D × E) :
    (looseHomEquiv a b).inverse = prodLooseHom a b := (rfl)

-- The exposed object and 1-cell maps determine the types in the map and map₂ equations.
/-- Strict pseudofunctor from `LooseBicat (D × E)` to Mathlib's product bicategory
`LooseBicat D × LooseBicat E`. -/
@[expose]
def looseBicatToProd :
    StrictPseudofunctor (LooseBicat (D × E)) (LooseBicat D × LooseBicat E) :=
  StrictPseudofunctor.mk'
    { obj a := (⟨a.obj.1⟩, ⟨a.obj.2⟩)
      map m := (Prod.fst m, Prod.snd m)
      map₂ α := (Prod.fst α, Prod.snd α)
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_id := fun {a b} _ => CategoryTheory.Prod.hom_ext
        (by simp [LooseHom.id_def (a := a.obj) (b := b.obj),
          LooseHom.id_def (a := a.obj.1) (b := b.obj.1)])
        (by simp [LooseHom.id_def (a := a.obj) (b := b.obj),
          LooseHom.id_def (a := a.obj.2) (b := b.obj.2)])
      map₂_comp := fun {a b _ _ _} _ _ => CategoryTheory.Prod.hom_ext
        (by simp [Bicategory.prod_homCategory_comp_fst (LooseBicat D) (LooseBicat E)
          (⟨a.obj.1⟩, ⟨a.obj.2⟩) (⟨b.obj.1⟩, ⟨b.obj.2⟩),
          LooseHom.comp_def (a := a.obj) (b := b.obj),
          LooseHom.comp_def (a := a.obj.1) (b := b.obj.1)])
        (by simp [Bicategory.prod_homCategory_comp_snd (LooseBicat D) (LooseBicat E)
          (⟨a.obj.1⟩, ⟨a.obj.2⟩) (⟨b.obj.1⟩, ⟨b.obj.2⟩),
          LooseHom.comp_def (a := a.obj) (b := b.obj),
          LooseHom.comp_def (a := a.obj.2) (b := b.obj.2)])
      map₂_whisker_left _ _ _ _ := CategoryTheory.Prod.hom_ext (by simp) (by simp)
      map₂_whisker_right _ _ := CategoryTheory.Prod.hom_ext (by simp) (by simp)
      map₂_left_unitor _ := CategoryTheory.Prod.hom_ext (by simp) (by simp)
      map₂_right_unitor _ := CategoryTheory.Prod.hom_ext (by simp) (by simp)
      map₂_associator _ _ _ := CategoryTheory.Prod.hom_ext (by simp) (by simp) }

/-- Strict pseudofunctor from Mathlib's product bicategory `LooseBicat D × LooseBicat E` to
`LooseBicat (D × E)`. -/
@[expose]
def looseBicatOfProd :
    StrictPseudofunctor (LooseBicat D × LooseBicat E) (LooseBicat (D × E)) :=
  StrictPseudofunctor.mk'
    { obj a := ⟨(a.1.obj, a.2.obj)⟩
      map m := (m.1, m.2)
      map₂ α := (α.1, α.2)
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_id := fun {a b} _ => Prod.ext
        (by simp [LooseHom.id_def (a := (a.1.obj, a.2.obj)) (b := (b.1.obj, b.2.obj)),
          LooseHom.id_def (a := a.1.obj) (b := b.1.obj)])
        (by simp [LooseHom.id_def (a := (a.1.obj, a.2.obj)) (b := (b.1.obj, b.2.obj)),
          LooseHom.id_def (a := a.2.obj) (b := b.2.obj)])
      map₂_comp := fun {a b _ _ _} _ _ => Prod.ext
        (by simp [LooseHom.comp_def (a := (a.1.obj, a.2.obj)) (b := (b.1.obj, b.2.obj)),
          LooseHom.comp_def (a := a.1.obj) (b := b.1.obj)])
        (by simp [LooseHom.comp_def (a := (a.1.obj, a.2.obj)) (b := (b.1.obj, b.2.obj)),
          LooseHom.comp_def (a := a.2.obj) (b := b.2.obj)])
      map₂_whisker_left _ _ _ _ := Prod.ext (by simp) (by simp)
      map₂_whisker_right _ _ := Prod.ext (by simp) (by simp)
      map₂_left_unitor _ := Prod.ext (by simp) (by simp)
      map₂_right_unitor _ := Prod.ext (by simp) (by simp)
      map₂_associator _ _ _ := Prod.ext (by simp) (by simp) }

@[simp]
theorem looseBicatToProd_obj (a : LooseBicat (D × E)) :
    (looseBicatToProd (D := D) (E := E)).obj a = (⟨a.obj.1⟩, ⟨a.obj.2⟩) := (rfl)

@[simp]
theorem looseBicatToProd_map {a b : LooseBicat (D × E)} (m : a ⟶ b) :
    (looseBicatToProd (D := D) (E := E)).map m = (Prod.fst m, Prod.snd m) := (rfl)

@[simp]
theorem looseBicatToProd_map₂ {a b : LooseBicat (D × E)} {m n : a ⟶ b} (α : m ⟶ n) :
    (looseBicatToProd (D := D) (E := E)).map₂ α = (Prod.fst α, Prod.snd α) := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.Prod.looseBicatOfProd_obj
    (a : LooseBicat D × LooseBicat E) :
    (looseBicatOfProd (D := D) (E := E)).obj a = ⟨(a.1.obj, a.2.obj)⟩ := (rfl)

@[simp]
theorem looseBicatOfProd_map {a b : LooseBicat D × LooseBicat E} (m : a ⟶ b) :
    (looseBicatOfProd (D := D) (E := E)).map m = (m.1, m.2) := (rfl)

@[simp]
theorem looseBicatOfProd_map₂ {a b : LooseBicat D × LooseBicat E} {m n : a ⟶ b} (α : m ⟶ n) :
    (looseBicatOfProd (D := D) (E := E)).map₂ α = (α.1, α.2) := (rfl)

@[simp]
theorem looseBicatToProd_comp_looseBicatOfProd :
    (looseBicatToProd (D := D) (E := E)).comp looseBicatOfProd = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp]
theorem looseBicatOfProd_comp_looseBicatToProd :
    (looseBicatOfProd (D := D) (E := E)).comp looseBicatToProd = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem looseBicatToProd_obj_bijective :
    Function.Bijective (looseBicatToProd (D := D) (E := E)).obj :=
  ⟨fun ⟨⟨a₁, a₂⟩⟩ ⟨⟨b₁, b₂⟩⟩ h => by cases h; rfl,
    fun ⟨⟨a₁⟩, ⟨a₂⟩⟩ => ⟨⟨(a₁, a₂)⟩, rfl⟩⟩

end PseudoDoubleCategory.Prod

end Lawful

end TauCeti
