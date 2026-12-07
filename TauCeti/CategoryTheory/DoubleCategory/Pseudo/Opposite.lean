/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Tight and loose opposites of pseudo double categories

A pseudo double category `D` admits two fundamental duals:

* The **tight opposite** on `Dᵒᵖ` reverses the tight arrows and tight composition of cells while
  keeping loose arrows and loose composition in the same direction. Because tight composition of
  cells reverses, the coherence globular cells are replaced by their inverses and the globular
  hom-category `LooseHom a b` on `Dᵒᵖ` is equivalent to `(LooseHom a.unop b.unop)ᵒᵖ`.
* The **loose opposite** `TauCeti.LooseOp D` (with scoped notation `Dˡᵒᵖ`) keeps the tight category
  and tight composition of cells intact while reversing loose arrows and loose composition of cells.
  Its left and right unitors swap roles and its associator is inverted, so its loose bicategory
  `LooseBicat (LooseOp D)` is strictly isomorphic to the 1-cell opposite bicategory
  `(LooseBicat D)ᵒᵖ`.

## Main declarations

* `TauCeti.TightOp.instPseudoDoubleCategory`: the tight-opposite pseudo double category on `Dᵒᵖ`.
* `TauCeti.TightOp.looseHomEquivOp`: the equivalence `LooseHom a b ≌ (LooseHom a.unop b.unop)ᵒᵖ`
  for `a b : Dᵒᵖ`.
* `TauCeti.LooseOp`: the object wrapper for the loose opposite `Dˡᵒᵖ`, with its category structure
  and equivalence `TauCeti.LooseOp.categoryEquivalence : Dˡᵒᵖ ≌ D`.
* `TauCeti.LooseOp.instPseudoDoubleCategory`: the loose-opposite pseudo double category on `Dˡᵒᵖ`.
* `TauCeti.LooseOp.looseBicatToOp` and `TauCeti.LooseOp.looseBicatOfOp`: mutually inverse strict
  pseudofunctors identifying `LooseBicat (LooseOp D)` with `(LooseBicat D)ᵒᵖ`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Tight opposite -/

namespace TightOp

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- Loose arrows in the tight opposite `Dᵒᵖ` are loose arrows of `D` between the unopped
objects. -/
@[ext]
structure Loose (a b : Dᵒᵖ) : Type w where
  /-- Constructor from a loose arrow in `D`. -/
  op ::
  /-- The underlying loose arrow in `D`. -/
  unop : PseudoDoubleCategoryStruct.Loose a.unop b.unop

/-- Cells in the tight opposite `Dᵒᵖ` reverse their top/bottom loose arrows and tight frames. -/
@[ext]
structure Cell {a b c d : Dᵒᵖ} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) :
    Type x where
  /-- Constructor from a cell in `D` with reversed top/bottom and unopped frames. -/
  op ::
  /-- The underlying cell in `D`. -/
  unop : PseudoDoubleCategoryStruct.Cell n.unop m.unop f.unop g.unop

/-- The tight-opposite pseudo double category operations on `Dᵒᵖ`. -/
instance instPseudoDoubleCategoryStruct : PseudoDoubleCategoryStruct.{u, v, w, x} Dᵒᵖ where
  Loose := TightOp.Loose
  Cell := TightOp.Cell
  looseId a := ⟨looseId a.unop⟩
  looseComp m n := ⟨m.unop ⊙ n.unop⟩
  cellId m := ⟨cellId m.unop⟩
  vcomp α β hf hg :=
    ⟨vcomp β.unop α.unop (congrArg Quiver.Hom.unop hf) (congrArg Quiver.Hom.unop hg)⟩
  unitCell f := ⟨unitCell f.unop⟩
  hcomp α β := ⟨hcomp α.unop β.unop⟩
  leftUnitor m := ⟨leftUnitorInv m.unop⟩
  leftUnitorInv m := ⟨leftUnitor m.unop⟩
  rightUnitor m := ⟨rightUnitorInv m.unop⟩
  rightUnitorInv m := ⟨rightUnitor m.unop⟩
  associator m n p := ⟨associatorInv m.unop n.unop p.unop⟩
  associatorInv m n p := ⟨associator m.unop n.unop p.unop⟩

/-- View a loose arrow `m : Loose a b` of `D` as a loose arrow in `Loose (op a) (op b)` of `Dᵒᵖ`.
The body is exposed so `opLoose` computes in cell boundaries. -/
@[expose]
def opLoose {a b : D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    PseudoDoubleCategoryStruct.Loose (op a) (op b) :=
  Loose.op m

/-- View a cell `Cell m n f g` of `D` as a cell `Cell (opLoose n) (opLoose m) f.op g.op` in
`Dᵒᵖ`. -/
def opCell {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    PseudoDoubleCategoryStruct.Cell (opLoose n) (opLoose m) f.op g.op :=
  Cell.op α

/-- Equivalence between loose arrows in `Dᵒᵖ` and loose arrows in `D`. -/
def looseEquiv (a b : Dᵒᵖ) :
    PseudoDoubleCategoryStruct.Loose a b ≃ PseudoDoubleCategoryStruct.Loose a.unop b.unop where
  toFun m := Loose.unop m
  invFun m := Loose.op m
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem looseEquiv_apply (a b : Dᵒᵖ) (m : PseudoDoubleCategoryStruct.Loose a b) :
    looseEquiv a b m = Loose.unop m := (rfl)

@[simp]
theorem looseEquiv_symm_apply (a b : Dᵒᵖ) (m : PseudoDoubleCategoryStruct.Loose a.unop b.unop) :
    (looseEquiv a b).symm m = Loose.op m := (rfl)

/-- Equivalence between cells in `Dᵒᵖ` and cells in `D` with reversed top/bottom loose arrows. -/
def cellEquiv {a b c d : Dᵒᵖ}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) :
    PseudoDoubleCategoryStruct.Cell m n f g ≃
      PseudoDoubleCategoryStruct.Cell n.unop m.unop f.unop g.unop where
  toFun α := Cell.unop α
  invFun α := Cell.op α
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cellEquiv_apply {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    cellEquiv m n f g α = Cell.unop α := (rfl)

@[simp]
theorem cellEquiv_symm_apply {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell n.unop m.unop f.unop g.unop) :
    (cellEquiv m n f g).symm α = Cell.op α := (rfl)

/-- A cell `Cell m n f g` of `D` is equivalently a cell with boundary `(n, m, f.op, g.op)` in
`Dᵒᵖ`. -/
def cellEquivOp {a b c d : D}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) :
    PseudoDoubleCategoryStruct.Cell m n f g ≃
      PseudoDoubleCategoryStruct.Cell (opLoose n) (opLoose m) f.op g.op where
  toFun := opCell
  invFun α := Cell.unop α
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cellEquivOp_apply {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    cellEquivOp m n f g α = opCell α := (rfl)

@[simp]
theorem cellEquivOp_symm_apply {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : PseudoDoubleCategoryStruct.Cell (opLoose n) (opLoose m) f.op g.op) :
    (cellEquivOp m n f g).symm α = Cell.unop α := (rfl)

@[simp]
theorem unop_opLoose {a b : D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (opLoose m).unop = m := (rfl)

@[simp]
theorem opLoose_unop {a b : Dᵒᵖ} (m : PseudoDoubleCategoryStruct.Loose a b) :
    opLoose m.unop = m := (rfl)

theorem opLoose_inj {a b : D} {m n : PseudoDoubleCategoryStruct.Loose a b}
    (h : opLoose m = opLoose n) : m = n :=
  congrArg Loose.unop h

@[simp]
theorem unop_looseId (a : Dᵒᵖ) : (looseId a).unop = looseId a.unop := (rfl)

@[simp]
theorem unop_looseComp {a b c : Dᵒᵖ}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c) :
    (m ⊙ n).unop = m.unop ⊙ n.unop := (rfl)

@[simp]
theorem opLoose_looseId (a : D) : opLoose (looseId a) = looseId (op a) := (rfl)

@[simp]
theorem opLoose_looseComp {a b c : D}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c) :
    opLoose (m ⊙ n) = opLoose m ⊙ opLoose n := (rfl)

@[simp]
theorem unop_opCell {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    (opCell α).unop = α := (rfl)

@[simp]
theorem opCell_unop {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    opCell α.unop = α := (rfl)

theorem opCell_inj {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} {α β : PseudoDoubleCategoryStruct.Cell m n f g}
    (h : opCell α = opCell β) : α = β :=
  congrArg Cell.unop h

@[simp]
theorem unop_cellId {a b : Dᵒᵖ} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (cellId m).unop = cellId m.unop := (rfl)

@[simp]
theorem opCell_cellId {a b : D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    opCell (cellId m) = cellId (opLoose m) := (rfl)

@[simp]
theorem unop_vcomp {a b c d e e' : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {p : PseudoDoubleCategoryStruct.Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    (vcomp α β hf hg).unop =
      vcomp β.unop α.unop (congrArg Quiver.Hom.unop hf) (congrArg Quiver.Hom.unop hg) := (rfl)

@[simp]
theorem opCell_vcomp {a b c d e e' : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {p : PseudoDoubleCategoryStruct.Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    opCell (vcomp α β hf hg) =
      vcomp (opCell β) (opCell α) (congrArg Quiver.Hom.op hf) (congrArg Quiver.Hom.op hg) :=
  (rfl)

@[simp]
theorem unop_unitCell {a c : Dᵒᵖ} (f : a ⟶ c) : (unitCell f).unop = unitCell f.unop := (rfl)

@[simp]
theorem opCell_unitCell {a c : D} (f : a ⟶ c) :
    opCell (unitCell f) = unitCell f.op := (rfl)

@[simp]
theorem unop_hcomp {a b c a' b' c' : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {m' : PseudoDoubleCategoryStruct.Loose b c}
    {n : PseudoDoubleCategoryStruct.Loose a' b'} {n' : PseudoDoubleCategoryStruct.Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell m' n' g h) :
    (hcomp α β).unop = hcomp α.unop β.unop := (rfl)

@[simp]
theorem opCell_hcomp {a b c a' b' c' : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {m' : PseudoDoubleCategoryStruct.Loose b c}
    {n : PseudoDoubleCategoryStruct.Loose a' b'} {n' : PseudoDoubleCategoryStruct.Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell m' n' g h) :
    opCell (hcomp α β) = hcomp (opCell α) (opCell β) := (rfl)

@[simp]
theorem unop_leftUnitor {a b : Dᵒᵖ} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (leftUnitor m).unop = leftUnitorInv m.unop := (rfl)

@[simp]
theorem unop_leftUnitorInv {a b : Dᵒᵖ} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (leftUnitorInv m).unop = leftUnitor m.unop := (rfl)

@[simp]
theorem unop_rightUnitor {a b : Dᵒᵖ} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (rightUnitor m).unop = rightUnitorInv m.unop := (rfl)

@[simp]
theorem unop_rightUnitorInv {a b : Dᵒᵖ} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (rightUnitorInv m).unop = rightUnitor m.unop := (rfl)

@[simp]
theorem unop_associator {a b c d : Dᵒᵖ}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c)
    (p : PseudoDoubleCategoryStruct.Loose c d) :
    (associator m n p).unop = associatorInv m.unop n.unop p.unop := (rfl)

@[simp]
theorem unop_associatorInv {a b c d : Dᵒᵖ}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c)
    (p : PseudoDoubleCategoryStruct.Loose c d) :
    (associatorInv m n p).unop = associator m.unop n.unop p.unop := (rfl)

@[simp]
theorem unop_cast {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d}
    (α : PseudoDoubleCategoryStruct.Cell m n f g) (hf : f = f') (hg : g = g') :
    (α.cast hf hg).unop =
      α.unop.cast (congrArg Quiver.Hom.unop hf) (congrArg Quiver.Hom.unop hg) := by
  subst hf hg
  simp

@[simp]
theorem unop_globular_id {a b : Dᵒᵖ} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (Globular.id m).unop = Globular.id m.unop := by
  simp [Globular.id_def]

@[simp]
theorem unop_globular_comp {a b : Dᵒᵖ}
    {m n p : PseudoDoubleCategoryStruct.Loose a b} (α : Globular m n) (β : Globular n p) :
    (Globular.comp α β).unop = Globular.comp β.unop α.unop := by
  simp [Globular.comp_def]

@[simp]
theorem unop_globular_whiskerLeft {a b c : Dᵒᵖ}
    (m : PseudoDoubleCategoryStruct.Loose a b) {n n' : PseudoDoubleCategoryStruct.Loose b c}
    (β : Globular n n') :
    (Globular.whiskerLeft m β).unop = Globular.whiskerLeft m.unop β.unop := by
  simp [Globular.whiskerLeft_def]

@[simp]
theorem unop_globular_whiskerRight {a b c : Dᵒᵖ}
    {m m' : PseudoDoubleCategoryStruct.Loose a b} (α : Globular m m')
    (n : PseudoDoubleCategoryStruct.Loose b c) :
    (Globular.whiskerRight α n).unop = Globular.whiskerRight α.unop n.unop := by
  simp [Globular.whiskerRight_def]

/-- Invertible cells in `Dᵒᵖ` correspond to invertible cells in `D` with reversed top and bottom
loose arrows. -/
def cellIsoEquiv {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} :
    CellIso m n e₁ e₂ ≃ CellIso n.unop m.unop e₁.unop e₂.unop where
  toFun α :=
    { hom := α.hom.unop
      inv := α.inv.unop
      hom_inv_id := congrArg Cell.unop α.inv_hom_id
      inv_hom_id := congrArg Cell.unop α.hom_inv_id }
  invFun α :=
    { hom := ⟨α.hom⟩
      inv := ⟨α.inv⟩
      hom_inv_id := Cell.ext α.inv_hom_id
      inv_hom_id := Cell.ext α.hom_inv_id }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cellIsoEquiv_apply_hom {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    (cellIsoEquiv α).hom = α.hom.unop := (rfl)

@[simp]
theorem cellIsoEquiv_apply_inv {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    (cellIsoEquiv α).inv = α.inv.unop := (rfl)

@[simp]
theorem cellIsoEquiv_symm_apply_hom {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso n.unop m.unop e₁.unop e₂.unop) :
    (cellIsoEquiv.symm α).hom = ⟨α.hom⟩ := (rfl)

@[simp]
theorem cellIsoEquiv_symm_apply_inv {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso n.unop m.unop e₁.unop e₂.unop) :
    (cellIsoEquiv.symm α).inv = ⟨α.inv⟩ := (rfl)

@[simp]
theorem isIsoCell_iff {a b c d : Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g]
    (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    IsIsoCell α ↔ IsIsoCell α.unop := by
  constructor
  · rintro ⟨β, h₁, h₂⟩
    refine ⟨⟨β.unop.cast (CategoryTheory.unop_inv f) (CategoryTheory.unop_inv g), ?_, ?_⟩⟩
    · simpa using congrArg Cell.unop h₂
    · simpa using congrArg Cell.unop h₁
  · rintro ⟨β, h₁, h₂⟩
    refine ⟨⟨⟨β.cast (CategoryTheory.unop_inv f).symm (CategoryTheory.unop_inv g).symm⟩,
      Cell.ext ?_, Cell.ext ?_⟩⟩
    · simpa using h₂
    · simpa using h₁

theorem isIsoCell_opCell_iff {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g]
    (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    IsIsoCell (opCell α) ↔ IsIsoCell α :=
  isIsoCell_iff (opCell α)

end Struct

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The tight opposite `Dᵒᵖ` of a pseudo double category is a pseudo double category. -/
instance instPseudoDoubleCategory : PseudoDoubleCategory.{u, v, w, x} Dᵒᵖ where
  id_vcomp α := Cell.ext (PseudoDoubleCategory.vcomp_id α.unop)
  vcomp_id α := Cell.ext (PseudoDoubleCategory.id_vcomp α.unop)
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ :=
    Cell.ext (PseudoDoubleCategory.vcomp_assoc γ.unop β.unop α.unop _ _ _ _ _ _ _ _).symm
  unitCell_id a := Cell.ext (PseudoDoubleCategory.unitCell_id a.unop)
  unitCell_comp f g _ := Cell.ext (PseudoDoubleCategory.unitCell_comp g.unop f.unop _)
  hcomp_cellId m m' := Cell.ext (PseudoDoubleCategory.hcomp_cellId m.unop m'.unop)
  interchange α α' β β' _ _ _ :=
    Cell.ext (PseudoDoubleCategory.interchange α'.unop α.unop β'.unop β.unop _ _ _)
  leftUnitor_vcomp_inv m := Cell.ext (PseudoDoubleCategory.leftUnitor_vcomp_inv m.unop)
  leftUnitorInv_vcomp m := Cell.ext (PseudoDoubleCategory.leftUnitorInv_vcomp m.unop)
  rightUnitor_vcomp_inv m := Cell.ext (PseudoDoubleCategory.rightUnitor_vcomp_inv m.unop)
  rightUnitorInv_vcomp m := Cell.ext (PseudoDoubleCategory.rightUnitorInv_vcomp m.unop)
  associator_vcomp_inv m n p :=
    Cell.ext (PseudoDoubleCategory.associator_vcomp_inv m.unop n.unop p.unop)
  associatorInv_vcomp m n p :=
    Cell.ext (PseudoDoubleCategory.associatorInv_vcomp m.unop n.unop p.unop)
  leftUnitor_naturality α :=
    Cell.ext (PseudoDoubleCategory.leftUnitorInv_naturality α.unop).symm
  rightUnitor_naturality α :=
    Cell.ext (PseudoDoubleCategory.rightUnitorInv_naturality α.unop).symm
  associator_naturality α β γ :=
    Cell.ext (PseudoDoubleCategory.associatorInv_naturality α.unop β.unop γ.unop).symm
  pentagon m n p q := by
    apply Cell.ext
    have h := @Bicategory.pentagon_inv (LooseBicat D) _ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩
      m.unop n.unop p.unop q.unop
    dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category,
      Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
    simp only [LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def, Globular.comp_def] at h
    dsimp only [unop_vcomp, unop_hcomp, unop_associator, unop_cellId, unop_looseComp,
      CategoryTheory.unop_id]
    exact h
  triangle m n := by
    apply Cell.ext
    have h := @Bicategory.triangle_assoc_comp_left_inv (LooseBicat D) _ ⟨_⟩ ⟨_⟩ ⟨_⟩ m.unop n.unop
    dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
      LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
    simp only [LooseBicat.associator_inv, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def, Globular.comp_def] at h
    dsimp only [unop_vcomp, unop_hcomp, unop_associator, unop_leftUnitor, unop_rightUnitor,
      unop_cellId, unop_looseComp, unop_looseId, CategoryTheory.unop_id]
    exact h

/-- The functor from the globular hom-category `LooseHom a b` in `Dᵒᵖ` to the opposite of
`LooseHom a.unop b.unop` in `D`. The body is exposed so its object and morphism maps compute in
hom-category statements. -/
@[expose]
def looseHomToOp (a b : Dᵒᵖ) : LooseHom a b ⥤ (LooseHom a.unop b.unop)ᵒᵖ where
  obj m := op (Loose.unop (m : TightOp.Loose a b))
  map α := Quiver.Hom.op (V := LooseHom a.unop b.unop) (Cell.unop (α : TightOp.Cell _ _ _ _))
  map_id _ := Quiver.Hom.unop_inj (by simp)
  map_comp _ _ := Quiver.Hom.unop_inj (by simp)

/-- The functor from `(LooseHom a.unop b.unop)ᵒᵖ` in `D` to `LooseHom a b` in `Dᵒᵖ`. The body is
exposed so its object and morphism maps compute in hom-category statements. -/
@[expose]
def looseHomOfOp (a b : Dᵒᵖ) : (LooseHom a.unop b.unop)ᵒᵖ ⥤ LooseHom a b where
  obj m := Loose.op m.unop
  map α := Cell.op α.unop
  map_id m := Cell.ext (by
    let x : LooseHom a b := Loose.op m.unop
    exact (@LooseHom.id_def D _ _ a.unop b.unop m.unop).trans
      (congrArg (fun c : TightOp.Cell _ _ _ _ => c.unop)
        (@LooseHom.id_def Dᵒᵖ _ _ a b x)).symm)
  map_comp := fun {X Y Z} α β => Cell.ext (by
    let x : LooseHom a b := Loose.op X.unop
    let y : LooseHom a b := Loose.op Y.unop
    let z : LooseHom a b := Loose.op Z.unop
    exact (@LooseHom.comp_def D _ _ a.unop b.unop _ _ _ β.unop α.unop).trans
      (congrArg (fun c : TightOp.Cell _ _ _ _ => c.unop)
        (@LooseHom.comp_def Dᵒᵖ _ _ a b x y z
          (Cell.op α.unop) (Cell.op β.unop))).symm)

@[simp]
theorem looseHomToOp_obj (a b : Dᵒᵖ) (m : LooseHom a b) :
    (looseHomToOp a b).obj m = op (Loose.unop (m : TightOp.Loose a b)) := (rfl)

@[simp]
theorem looseHomToOp_map {a b : Dᵒᵖ} {m n : LooseHom a b} (α : m ⟶ n) :
    (looseHomToOp a b).map α =
      Quiver.Hom.op (V := LooseHom a.unop b.unop) (Cell.unop (α : TightOp.Cell _ _ _ _)) :=
  (rfl)

@[simp]
theorem looseHomOfOp_obj (a b : Dᵒᵖ) (m : (LooseHom a.unop b.unop)ᵒᵖ) :
    (looseHomOfOp a b).obj m = Loose.op m.unop := (rfl)

@[simp]
theorem looseHomOfOp_map {a b : Dᵒᵖ} {m n : (LooseHom a.unop b.unop)ᵒᵖ} (α : m ⟶ n) :
    (looseHomOfOp a b).map α = Cell.op α.unop := (rfl)

@[simp]
theorem looseHomToOp_comp_ofOp (a b : Dᵒᵖ) :
    looseHomToOp a b ⋙ looseHomOfOp a b = 𝟭 (LooseHom a b) :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

@[simp]
theorem looseHomOfOp_comp_toOp (a b : Dᵒᵖ) :
    looseHomOfOp a b ⋙ looseHomToOp a b = 𝟭 (LooseHom a.unop b.unop)ᵒᵖ :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- The globular hom-category `LooseHom a b` in `Dᵒᵖ` is isomorphic to
`(LooseHom a.unop b.unop)ᵒᵖ`. -/
def looseHomEquivOp (a b : Dᵒᵖ) : LooseHom a b ≌ (LooseHom a.unop b.unop)ᵒᵖ where
  functor := looseHomToOp a b
  inverse := looseHomOfOp a b
  unitIso := eqToIso (looseHomToOp_comp_ofOp a b).symm
  counitIso := eqToIso (looseHomOfOp_comp_toOp a b)
  functor_unitIso_comp _ := by
    rw [eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app, eqToHom_map, eqToHom_trans,
      eqToHom_refl]

end Lawful

end TightOp

/-! ### Loose opposite -/

/-- Type synonym for the objects of the loose opposite `Dˡᵒᵖ` of a pseudo double category `D`,
reversing the direction of loose arrows and loose composition while keeping the tight category
and tight composition unchanged. -/
@[ext]
structure LooseOp (D : Type u) : Type u where
  /-- Constructor from an object of `D`. -/
  lop ::
  /-- The underlying object of `D`. -/
  unlop : D

namespace LooseOp

@[inherit_doc] scoped notation:max D "ˡᵒᵖ" => LooseOp D

section Category

variable {D : Type u} [Category.{v} D]

/-- Tight morphisms in `LooseOp D` are morphisms between the underlying objects of `D`. -/
@[ext]
structure Hom (a b : LooseOp D) : Type v where
  /-- Constructor from a morphism in `D`. -/
  lop ::
  /-- The underlying morphism in `D`. -/
  unlop : a.unlop ⟶ b.unlop

/-- The tight category of `LooseOp D`, isomorphic to `D`. -/
instance instCategory : Category.{v} (LooseOp D) where
  Hom := Hom
  id a := ⟨𝟙 a.unlop⟩
  comp f g := ⟨f.unlop ≫ g.unlop⟩

/-- View a morphism `f : a ⟶ b` of `D` as a tight morphism `lop a ⟶ lop b` in `LooseOp D`. The
body is exposed so `lopHom` computes in cell frame signatures. -/
@[expose]
def lopHom {a b : D} (f : a ⟶ b) : lop a ⟶ lop b :=
  Hom.lop f

@[simp]
theorem unlop_id (a : LooseOp D) : (𝟙 a : a ⟶ a).unlop = 𝟙 a.unlop := (rfl)

@[simp]
theorem unlop_comp {a b c : LooseOp D} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).unlop = f.unlop ≫ g.unlop := (rfl)

@[simp]
theorem unlop_lopHom {a b : D} (f : a ⟶ b) : (lopHom f).unlop = f := (rfl)

@[simp]
theorem lopHom_unlop {a b : LooseOp D} (f : a ⟶ b) : lopHom f.unlop = f := (rfl)

theorem lopHom_inj {a b : D} {f g : a ⟶ b} (h : lopHom f = lopHom g) : f = g :=
  congrArg Hom.unlop h

@[simp]
theorem lopHom_id (a : D) : lopHom (𝟙 a) = 𝟙 (lop a) := (rfl)

@[simp]
theorem lopHom_comp {a b c : D} (f : a ⟶ b) (g : b ⟶ c) :
    lopHom (f ≫ g) = lopHom f ≫ lopHom g := (rfl)

/-- The underlying-object functor `LooseOp D ⥤ D` on tight categories. The body is exposed so
its object and morphism maps compute in isomorphism types. -/
@[expose]
def toFunctor : LooseOp D ⥤ D where
  obj a := a.unlop
  map f := f.unlop

/-- The inclusion functor `D ⥤ LooseOp D` on tight categories. The body is exposed so its object
and morphism maps compute in functor identities. -/
@[expose]
def ofFunctor : D ⥤ LooseOp D where
  obj a := lop a
  map f := lopHom f

@[simp]
theorem toFunctor_obj (a : LooseOp D) : (toFunctor (D := D)).obj a = a.unlop := (rfl)

@[simp]
theorem toFunctor_map {a b : LooseOp D} (f : a ⟶ b) :
    (toFunctor (D := D)).map f = f.unlop := (rfl)

@[simp]
theorem ofFunctor_obj (a : D) : (ofFunctor (D := D)).obj a = lop a := (rfl)

@[simp]
theorem ofFunctor_map {a b : D} (f : a ⟶ b) :
    (ofFunctor (D := D)).map f = lopHom f := (rfl)

@[simp]
theorem toFunctor_comp_ofFunctor : (toFunctor (D := D)) ⋙ ofFunctor = 𝟭 (LooseOp D) :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

@[simp]
theorem ofFunctor_comp_toFunctor : (ofFunctor (D := D)) ⋙ toFunctor = 𝟭 D :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- The tight category of `LooseOp D` is equivalent (indeed isomorphic) to `D`. -/
def categoryEquivalence : LooseOp D ≌ D where
  functor := toFunctor
  inverse := ofFunctor
  unitIso := eqToIso toFunctor_comp_ofFunctor.symm
  counitIso := eqToIso ofFunctor_comp_toFunctor
  functor_unitIso_comp _ := by
    rw [eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app, eqToHom_map, eqToHom_trans,
      eqToHom_refl]

instance isIso_unlop {a b : LooseOp D} (f : a ⟶ b) [IsIso f] : IsIso f.unlop :=
  toFunctor.map_isIso f

instance isIso_lopHom {a b : D} (f : a ⟶ b) [IsIso f] : IsIso (lopHom f) :=
  ofFunctor.map_isIso f

theorem isIso_of_isIso_unlop {a b : LooseOp D} (f : a ⟶ b) [IsIso f.unlop] : IsIso f := by
  simpa only [lopHom_unlop] using (inferInstance : IsIso (lopHom f.unlop))

@[simp]
theorem isIso_iff {a b : LooseOp D} (f : a ⟶ b) : IsIso f ↔ IsIso f.unlop :=
  ⟨fun _ => inferInstance, fun _ => isIso_of_isIso_unlop f⟩

@[simp]
theorem unlop_inv {a b : LooseOp D} (f : a ⟶ b) [IsIso f] : (inv f).unlop = inv f.unlop :=
  toFunctor.map_inv f

@[simp]
theorem lopHom_inv {a b : D} (f : a ⟶ b) [IsIso f] : lopHom (inv f) = inv (lopHom f) :=
  ofFunctor.map_inv f

end Category

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- Loose arrows from `a` to `b` in `LooseOp D` are loose arrows `Loose b.unlop a.unlop` in `D`.
-/
@[ext]
structure Loose (a b : LooseOp D) : Type w where
  /-- Constructor from a loose arrow in `D`. -/
  lop ::
  /-- The underlying loose arrow in `D`. -/
  unlop : PseudoDoubleCategoryStruct.Loose b.unlop a.unlop

/-- Cells in `LooseOp D` swap the left and right tight frames. -/
@[ext]
structure Cell {a b c d : LooseOp D} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) :
    Type x where
  /-- Constructor from a cell in `D` with left and right frames swapped. -/
  lop ::
  /-- The underlying cell in `D`. -/
  unlop : PseudoDoubleCategoryStruct.Cell m.unlop n.unlop g.unlop f.unlop

/-- The loose-opposite pseudo double category operations on `LooseOp D`. -/
instance instPseudoDoubleCategoryStruct : PseudoDoubleCategoryStruct.{u, v, w, x} (LooseOp D) where
  Loose := LooseOp.Loose
  Cell := LooseOp.Cell
  looseId a := ⟨looseId a.unlop⟩
  looseComp m n := ⟨n.unlop ⊙ m.unlop⟩
  cellId m := ⟨cellId m.unlop⟩
  vcomp α β hf hg := ⟨vcomp α.unlop β.unlop (congrArg Hom.unlop hg) (congrArg Hom.unlop hf)⟩
  unitCell f := ⟨unitCell f.unlop⟩
  hcomp α β := ⟨hcomp β.unlop α.unlop⟩
  leftUnitor m := ⟨rightUnitor m.unlop⟩
  leftUnitorInv m := ⟨rightUnitorInv m.unlop⟩
  rightUnitor m := ⟨leftUnitor m.unlop⟩
  rightUnitorInv m := ⟨leftUnitorInv m.unlop⟩
  associator m n p := ⟨associatorInv p.unlop n.unlop m.unlop⟩
  associatorInv m n p := ⟨associator p.unlop n.unlop m.unlop⟩

/-- View a loose arrow `m : Loose b a` of `D` as a loose arrow from `lop a` to `lop b` in
`LooseOp D`. The body is exposed so `lopLoose` computes in cell boundaries. -/
@[expose]
def lopLoose {a b : D} (m : PseudoDoubleCategoryStruct.Loose b a) :
    PseudoDoubleCategoryStruct.Loose (lop a) (lop b) :=
  Loose.lop m

/-- View a cell `Cell m n g f` of `D` as a cell
`Cell (lopLoose m) (lopLoose n) (lopHom f) (lopHom g)` in `LooseOp D`. -/
def lopCell {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose b a} {n : PseudoDoubleCategoryStruct.Loose d c}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n g f) :
    PseudoDoubleCategoryStruct.Cell (lopLoose m) (lopLoose n) (lopHom f) (lopHom g) :=
  Cell.lop α

/-- Equivalence between loose arrows in `LooseOp D` and reversed loose arrows in `D`. -/
def looseEquiv (a b : LooseOp D) :
    PseudoDoubleCategoryStruct.Loose a b ≃
      PseudoDoubleCategoryStruct.Loose b.unlop a.unlop where
  toFun m := Loose.unlop m
  invFun m := Loose.lop m
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem looseEquiv_apply (a b : LooseOp D) (m : PseudoDoubleCategoryStruct.Loose a b) :
    looseEquiv a b m = Loose.unlop m := (rfl)

@[simp]
theorem looseEquiv_symm_apply (a b : LooseOp D)
    (m : PseudoDoubleCategoryStruct.Loose b.unlop a.unlop) :
    (looseEquiv a b).symm m = Loose.lop m := (rfl)

/-- Equivalence between cells in `LooseOp D` and cells in `D` with left and right frames
swapped. -/
def cellEquiv {a b c d : LooseOp D}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) :
    PseudoDoubleCategoryStruct.Cell m n f g ≃
      PseudoDoubleCategoryStruct.Cell m.unlop n.unlop g.unlop f.unlop where
  toFun α := Cell.unlop α
  invFun α := Cell.lop α
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cellEquiv_apply {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    cellEquiv m n f g α = Cell.unlop α := (rfl)

@[simp]
theorem cellEquiv_symm_apply {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : PseudoDoubleCategoryStruct.Cell m.unlop n.unlop g.unlop f.unlop) :
    (cellEquiv m n f g).symm α = Cell.lop α := (rfl)

/-- A cell `Cell m n f g` of `D` is equivalently a cell with boundary
`(m, n, lopHom g, lopHom f)` in `LooseOp D`. -/
def cellEquivLop {a b c d : D}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) :
    PseudoDoubleCategoryStruct.Cell m n f g ≃
      PseudoDoubleCategoryStruct.Cell (lopLoose m) (lopLoose n) (lopHom g) (lopHom f) where
  toFun := lopCell
  invFun α := Cell.unlop α
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cellEquivLop_apply {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    cellEquivLop m n f g α = lopCell α := (rfl)

@[simp]
theorem cellEquivLop_symm_apply {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : PseudoDoubleCategoryStruct.Cell (lopLoose m) (lopLoose n) (lopHom g) (lopHom f)) :
    (cellEquivLop m n f g).symm α = Cell.unlop α := (rfl)

@[simp]
theorem unlop_lopLoose {a b : D} (m : PseudoDoubleCategoryStruct.Loose b a) :
    (lopLoose m).unlop = m := (rfl)

@[simp]
theorem lopLoose_unlop {a b : LooseOp D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    lopLoose m.unlop = m := (rfl)

theorem lopLoose_inj {a b : D} {m n : PseudoDoubleCategoryStruct.Loose b a}
    (h : lopLoose m = lopLoose n) : m = n :=
  congrArg Loose.unlop h

@[simp]
theorem unlop_looseId (a : LooseOp D) : (looseId a).unlop = looseId a.unlop := (rfl)

@[simp]
theorem unlop_looseComp {a b c : LooseOp D}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c) :
    (m ⊙ n).unlop = n.unlop ⊙ m.unlop := (rfl)

@[simp]
theorem lopLoose_looseId (a : D) : lopLoose (looseId a) = looseId (lop a) := (rfl)

@[simp]
theorem lopLoose_looseComp {a b c : D}
    (m : PseudoDoubleCategoryStruct.Loose b a) (n : PseudoDoubleCategoryStruct.Loose c b) :
    lopLoose (n ⊙ m) = lopLoose m ⊙ lopLoose n := (rfl)

@[simp]
theorem unlop_lopCell {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose b a} {n : PseudoDoubleCategoryStruct.Loose d c}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n g f) :
    (lopCell α).unlop = α := (rfl)

@[simp]
theorem lopCell_unlop {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    lopCell α.unlop = α := (rfl)

theorem lopCell_inj {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose b a} {n : PseudoDoubleCategoryStruct.Loose d c}
    {f : a ⟶ c} {g : b ⟶ d} {α β : PseudoDoubleCategoryStruct.Cell m n g f}
    (h : lopCell α = lopCell β) : α = β :=
  congrArg Cell.unlop h

@[simp]
theorem unlop_cellId {a b : LooseOp D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (cellId m).unlop = cellId m.unlop := (rfl)

@[simp]
theorem lopCell_cellId {a b : D} (m : PseudoDoubleCategoryStruct.Loose b a) :
    lopCell (cellId m) = cellId (lopLoose m) := (rfl)

@[simp]
theorem unlop_vcomp {a b c d e e' : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {p : PseudoDoubleCategoryStruct.Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    (vcomp α β hf hg).unlop =
      vcomp α.unlop β.unlop (congrArg Hom.unlop hg) (congrArg Hom.unlop hf) := (rfl)

@[simp]
theorem lopCell_vcomp {a b c d e e' : D}
    {m : PseudoDoubleCategoryStruct.Loose b a} {n : PseudoDoubleCategoryStruct.Loose d c}
    {p : PseudoDoubleCategoryStruct.Loose e' e}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : PseudoDoubleCategoryStruct.Cell m n g f)
    (β : PseudoDoubleCategoryStruct.Cell n p g' f') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    lopCell (vcomp α β hg hf) =
      vcomp (lopCell α) (lopCell β) (congrArg lopHom hf) (congrArg lopHom hg) := (rfl)

@[simp]
theorem unlop_unitCell {a c : LooseOp D} (f : a ⟶ c) : (unitCell f).unlop = unitCell f.unlop :=
  (rfl)

@[simp]
theorem lopCell_unitCell {a c : D} (f : a ⟶ c) :
    lopCell (unitCell f) = unitCell (lopHom f) := (rfl)

@[simp]
theorem unlop_hcomp {a b c a' b' c' : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {m' : PseudoDoubleCategoryStruct.Loose b c}
    {n : PseudoDoubleCategoryStruct.Loose a' b'} {n' : PseudoDoubleCategoryStruct.Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell m' n' g h) :
    (hcomp α β).unlop = hcomp β.unlop α.unlop := (rfl)

@[simp]
theorem lopCell_hcomp {a b c a' b' c' : D}
    {m : PseudoDoubleCategoryStruct.Loose b a} {m' : PseudoDoubleCategoryStruct.Loose c b}
    {n : PseudoDoubleCategoryStruct.Loose b' a'} {n' : PseudoDoubleCategoryStruct.Loose c' b'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : PseudoDoubleCategoryStruct.Cell m n g f)
    (β : PseudoDoubleCategoryStruct.Cell m' n' h g) :
    lopCell (hcomp β α) = hcomp (lopCell α) (lopCell β) := (rfl)

@[simp]
theorem unlop_leftUnitor {a b : LooseOp D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (leftUnitor m).unlop = rightUnitor m.unlop := (rfl)

@[simp]
theorem unlop_leftUnitorInv {a b : LooseOp D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (leftUnitorInv m).unlop = rightUnitorInv m.unlop := (rfl)

@[simp]
theorem unlop_rightUnitor {a b : LooseOp D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (rightUnitor m).unlop = leftUnitor m.unlop := (rfl)

@[simp]
theorem unlop_rightUnitorInv {a b : LooseOp D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (rightUnitorInv m).unlop = leftUnitorInv m.unlop := (rfl)

@[simp]
theorem unlop_associator {a b c d : LooseOp D}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c)
    (p : PseudoDoubleCategoryStruct.Loose c d) :
    (associator m n p).unlop = associatorInv p.unlop n.unlop m.unlop := (rfl)

@[simp]
theorem unlop_associatorInv {a b c d : LooseOp D}
    (m : PseudoDoubleCategoryStruct.Loose a b) (n : PseudoDoubleCategoryStruct.Loose b c)
    (p : PseudoDoubleCategoryStruct.Loose c d) :
    (associatorInv m n p).unlop = associator p.unlop n.unlop m.unlop := (rfl)

@[simp]
theorem unlop_cast {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d}
    (α : PseudoDoubleCategoryStruct.Cell m n f g) (hf : f = f') (hg : g = g') :
    (α.cast hf hg).unlop =
      α.unlop.cast (congrArg Hom.unlop hg) (congrArg Hom.unlop hf) := by
  subst hf hg
  simp

@[simp]
theorem unlop_globular_id {a b : LooseOp D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (Globular.id m).unlop = Globular.id m.unlop := by
  simp [Globular.id_def]

@[simp]
theorem unlop_globular_comp {a b : LooseOp D}
    {m n p : PseudoDoubleCategoryStruct.Loose a b} (α : Globular m n) (β : Globular n p) :
    (Globular.comp α β).unlop = Globular.comp α.unlop β.unlop := by
  simp [Globular.comp_def]

@[simp]
theorem unlop_globular_whiskerLeft {a b c : LooseOp D}
    (m : PseudoDoubleCategoryStruct.Loose a b) {n n' : PseudoDoubleCategoryStruct.Loose b c}
    (β : Globular n n') :
    (Globular.whiskerLeft m β).unlop = Globular.whiskerRight β.unlop m.unlop := by
  simp [Globular.whiskerLeft_def, Globular.whiskerRight_def]

@[simp]
theorem unlop_globular_whiskerRight {a b c : LooseOp D}
    {m m' : PseudoDoubleCategoryStruct.Loose a b} (α : Globular m m')
    (n : PseudoDoubleCategoryStruct.Loose b c) :
    (Globular.whiskerRight α n).unlop = Globular.whiskerLeft n.unlop α.unlop := by
  simp [Globular.whiskerLeft_def, Globular.whiskerRight_def]

/-- Invertible cells in `LooseOp D` correspond to invertible cells in `D` with left and right
frames swapped. -/
def cellIsoEquiv {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} :
    CellIso m n e₁ e₂ ≃
      CellIso m.unlop n.unlop (toFunctor.mapIso e₂) (toFunctor.mapIso e₁) where
  toFun α :=
    { hom := α.hom.unlop
      inv := α.inv.unlop
      hom_inv_id := congrArg Cell.unlop α.hom_inv_id
      inv_hom_id := congrArg Cell.unlop α.inv_hom_id }
  invFun α :=
    { hom := ⟨α.hom⟩
      inv := ⟨α.inv⟩
      hom_inv_id := Cell.ext α.hom_inv_id
      inv_hom_id := Cell.ext α.inv_hom_id }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cellIsoEquiv_apply_hom {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    (cellIsoEquiv α).hom = α.hom.unlop := (rfl)

@[simp]
theorem cellIsoEquiv_apply_inv {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    (cellIsoEquiv α).inv = α.inv.unlop := (rfl)

@[simp]
theorem cellIsoEquiv_symm_apply_hom {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m.unlop n.unlop (toFunctor.mapIso e₂) (toFunctor.mapIso e₁)) :
    (cellIsoEquiv.symm α).hom = ⟨α.hom⟩ := (rfl)

@[simp]
theorem cellIsoEquiv_symm_apply_inv {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m.unlop n.unlop (toFunctor.mapIso e₂) (toFunctor.mapIso e₁)) :
    (cellIsoEquiv.symm α).inv = ⟨α.inv⟩ := (rfl)

@[simp]
theorem isIsoCell_iff {a b c d : LooseOp D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g]
    (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    IsIsoCell α ↔ IsIsoCell α.unlop := by
  constructor
  · rintro ⟨β, h₁, h₂⟩
    refine ⟨⟨β.unlop.cast (unlop_inv g) (unlop_inv f), ?_, ?_⟩⟩
    · simpa using congrArg Cell.unlop h₁
    · simpa using congrArg Cell.unlop h₂
  · rintro ⟨β, h₁, h₂⟩
    refine ⟨⟨⟨β.cast (unlop_inv g).symm (unlop_inv f).symm⟩, Cell.ext ?_, Cell.ext ?_⟩⟩
    · simpa using h₁
    · simpa using h₂

theorem isIsoCell_lopCell_iff {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose b a} {n : PseudoDoubleCategoryStruct.Loose d c}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g]
    (α : PseudoDoubleCategoryStruct.Cell m n g f) :
    IsIsoCell (lopCell α) ↔ IsIsoCell α :=
  isIsoCell_iff (lopCell α)

end Struct

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The loose opposite `LooseOp D` of a pseudo double category is a pseudo double category. -/
instance instPseudoDoubleCategory : PseudoDoubleCategory.{u, v, w, x} (LooseOp D) where
  id_vcomp α := Cell.ext (PseudoDoubleCategory.id_vcomp α.unlop)
  vcomp_id α := Cell.ext (PseudoDoubleCategory.vcomp_id α.unlop)
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ :=
    Cell.ext (PseudoDoubleCategory.vcomp_assoc α.unlop β.unlop γ.unlop _ _ _ _ _ _ _ _)
  unitCell_id a := Cell.ext (PseudoDoubleCategory.unitCell_id a.unlop)
  unitCell_comp f g _ := Cell.ext (PseudoDoubleCategory.unitCell_comp f.unlop g.unlop _)
  hcomp_cellId m m' := Cell.ext (PseudoDoubleCategory.hcomp_cellId m'.unlop m.unlop)
  interchange α α' β β' _ _ _ :=
    Cell.ext (PseudoDoubleCategory.interchange β.unlop β'.unlop α.unlop α'.unlop _ _ _)
  leftUnitor_vcomp_inv m := Cell.ext (PseudoDoubleCategory.rightUnitor_vcomp_inv m.unlop)
  leftUnitorInv_vcomp m := Cell.ext (PseudoDoubleCategory.rightUnitorInv_vcomp m.unlop)
  rightUnitor_vcomp_inv m := Cell.ext (PseudoDoubleCategory.leftUnitor_vcomp_inv m.unlop)
  rightUnitorInv_vcomp m := Cell.ext (PseudoDoubleCategory.leftUnitorInv_vcomp m.unlop)
  associator_vcomp_inv m n p :=
    Cell.ext (PseudoDoubleCategory.associatorInv_vcomp p.unlop n.unlop m.unlop)
  associatorInv_vcomp m n p :=
    Cell.ext (PseudoDoubleCategory.associator_vcomp_inv p.unlop n.unlop m.unlop)
  leftUnitor_naturality α :=
    Cell.ext (PseudoDoubleCategory.rightUnitor_naturality α.unlop)
  rightUnitor_naturality α :=
    Cell.ext (PseudoDoubleCategory.leftUnitor_naturality α.unlop)
  associator_naturality α β γ :=
    Cell.ext (PseudoDoubleCategory.associatorInv_naturality γ.unlop β.unlop α.unlop)
  pentagon m n p q := by
    apply Cell.ext
    have h := @Bicategory.pentagon_inv (LooseBicat D) _ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩
      q.unlop p.unlop n.unlop m.unlop
    dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category,
      Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
    simp only [LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def, Globular.comp_def] at h
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _)
      (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _)] at h
    simp only [unlop_vcomp, unlop_hcomp, unlop_associator, unlop_cellId]
    exact h
  triangle m n := by
    apply Cell.ext
    have h := @Bicategory.triangle_assoc_comp_right (LooseBicat D) _ ⟨_⟩ ⟨_⟩ ⟨_⟩ n.unlop m.unlop
    dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
      LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
    simp only [LooseBicat.associator_inv, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def, Globular.comp_def] at h
    simp only [unlop_vcomp, unlop_hcomp, unlop_associator, unlop_leftUnitor,
      unlop_rightUnitor, unlop_cellId]
    exact h

/-- Strict pseudofunctor from `LooseBicat (LooseOp D)` to Mathlib's 1-cell opposite bicategory
`(LooseBicat D)ᵒᵖ`. The body is exposed so its object and 1-cell maps compute in downstream
bicategory statements. -/
@[expose]
def looseBicatToOp : StrictPseudofunctor (LooseBicat (LooseOp D)) (LooseBicat D)ᵒᵖ :=
  StrictPseudofunctor.mk'
    { obj a := op ⟨a.obj.unlop⟩
      map := fun {a b} m => op (Loose.unlop (m : LooseOp.Loose a.obj b.obj))
      map₂ := fun {a b _ _} α =>
        Bicategory.Opposite.op2 (Cell.unlop (α : LooseOp.Cell _ _ _ _))
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_id := fun {a b} m => congrArg Bicategory.Opposite.op2
        ((congrArg (fun x : LooseOp.Cell _ _ _ _ => x.unlop)
          (@LooseHom.id_def (LooseOp D) _ _ a.obj b.obj m)).trans
          (@LooseHom.id_def D _ _ b.obj.unlop a.obj.unlop
            (m : LooseOp.Loose a.obj b.obj).unlop).symm)
      map₂_comp := fun {a b _ _ _} α β => congrArg Bicategory.Opposite.op2
        ((congrArg (fun x : LooseOp.Cell _ _ _ _ => x.unlop)
          (@LooseHom.comp_def (LooseOp D) _ _ a.obj b.obj _ _ _ α β)).trans
          (@LooseHom.comp_def D _ _ b.obj.unlop a.obj.unlop _ _ _
            (α : LooseOp.Cell _ _ _ _).unlop (β : LooseOp.Cell _ _ _ _).unlop).symm)
      map₂_whisker_left _ _ _ _ := by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact congrArg Bicategory.Opposite.op2 (by simp)
      map₂_whisker_right _ _ := by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact congrArg Bicategory.Opposite.op2 (by simp)
      map₂_left_unitor _ := by
        simp only [eqToHom_refl, Category.id_comp]
        exact congrArg Bicategory.Opposite.op2 (by simp)
      map₂_right_unitor _ := by
        simp only [eqToHom_refl, Category.id_comp]
        exact congrArg Bicategory.Opposite.op2 (by simp)
      map₂_associator _ _ _ := by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact congrArg Bicategory.Opposite.op2 (by simp) }

/-- Strict pseudofunctor from Mathlib's 1-cell opposite bicategory `(LooseBicat D)ᵒᵖ` to
`LooseBicat (LooseOp D)`. The body is exposed so its object and 1-cell maps compute in downstream
bicategory statements. -/
@[expose]
def looseBicatOfOp : StrictPseudofunctor (LooseBicat D)ᵒᵖ (LooseBicat (LooseOp D)) :=
  StrictPseudofunctor.mk'
    { obj a := ⟨lop a.unop.obj⟩
      map := fun {a b} m =>
        (Loose.lop (m.unop : PseudoDoubleCategoryStruct.Loose b.unop.obj a.unop.obj) :
          PseudoDoubleCategoryStruct.Loose (lop a.unop.obj) (lop b.unop.obj))
      map₂ := fun {a b _ _} α =>
        (Cell.lop (α.unop2 : PseudoDoubleCategoryStruct.Cell _ _ _ _) :
          LooseOp.Cell _ _ _ _)
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_id := fun {a b} m => Cell.ext
        ((@LooseHom.id_def D _ _ b.unop.obj a.unop.obj m.unop).trans
          (congrArg (fun x : LooseOp.Cell _ _ _ _ => x.unlop)
            (@LooseHom.id_def (LooseOp D) _ _ (lop a.unop.obj) (lop b.unop.obj)
              (Loose.lop m.unop))).symm)
      map₂_comp := fun {a b f g h} α β => Cell.ext
        ((@LooseHom.comp_def D _ _ b.unop.obj a.unop.obj f.unop g.unop h.unop
          α.unop2 β.unop2).trans
          (congrArg (fun x : LooseOp.Cell _ _ _ _ => x.unlop)
            (@LooseHom.comp_def (LooseOp D) _ _ (lop a.unop.obj) (lop b.unop.obj)
              (Loose.lop f.unop) (Loose.lop g.unop) (Loose.lop h.unop)
              (Cell.lop α.unop2) (Cell.lop β.unop2))).symm)
      map₂_whisker_left _ _ _ _ := by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact Cell.ext (by simp)
      map₂_whisker_right _ _ := by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact Cell.ext (by simp)
      map₂_left_unitor _ := by
        simp only [eqToHom_refl, Category.id_comp]
        exact Cell.ext (by simp)
      map₂_right_unitor _ := by
        simp only [eqToHom_refl, Category.id_comp]
        exact Cell.ext (by simp)
      map₂_associator _ _ _ := by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact Cell.ext (by simp) }

@[simp]
theorem looseBicatToOp_obj (a : LooseBicat (LooseOp D)) :
    (looseBicatToOp (D := D)).obj a = op ⟨a.obj.unlop⟩ := (rfl)

@[simp]
theorem looseBicatToOp_map {a b : LooseBicat (LooseOp D)} (m : a ⟶ b) :
    (looseBicatToOp (D := D)).map m = op (Loose.unlop (m : LooseOp.Loose a.obj b.obj)) := (rfl)

@[simp]
theorem looseBicatToOp_map₂ {a b : LooseBicat (LooseOp D)} {m n : a ⟶ b} (α : m ⟶ n) :
    (looseBicatToOp (D := D)).map₂ α =
      Bicategory.Opposite.op2 (Cell.unlop (α : LooseOp.Cell _ _ _ _)) := (rfl)

@[simp]
theorem looseBicatOfOp_obj (a : (LooseBicat D)ᵒᵖ) :
    (looseBicatOfOp (D := D)).obj a = ⟨lop a.unop.obj⟩ := (rfl)

@[simp]
theorem looseBicatOfOp_map {a b : (LooseBicat D)ᵒᵖ} (m : a ⟶ b) :
    (looseBicatOfOp (D := D)).map m = Loose.lop m.unop := (rfl)

@[simp]
theorem looseBicatOfOp_map₂ {a b : (LooseBicat D)ᵒᵖ} {m n : a ⟶ b} (α : m ⟶ n) :
    (looseBicatOfOp (D := D)).map₂ α = Cell.lop α.unop2 := (rfl)

@[simp]
theorem looseBicatToOp_comp_ofOp :
    (looseBicatToOp (D := D)).comp looseBicatOfOp = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp]
theorem looseBicatOfOp_comp_toOp :
    (looseBicatOfOp (D := D)).comp looseBicatToOp = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem looseBicatToOp_obj_bijective : Function.Bijective (looseBicatToOp (D := D)).obj :=
  ⟨fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h => by cases h; rfl, fun ⟨⟨a⟩⟩ => ⟨⟨lop a⟩, rfl⟩⟩

@[simp]
theorem looseBicatToOp_mapFunctor_comp_ofOp (a b : LooseBicat (LooseOp D)) :
    looseBicatToOp.mapFunctor a b ⋙ looseBicatOfOp.mapFunctor _ _ = 𝟭 (a ⟶ b) :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

@[simp]
theorem looseBicatOfOp_mapFunctor_comp_toOp (a b : LooseBicat (LooseOp D)) :
    looseBicatOfOp.mapFunctor (looseBicatToOp.obj a) (looseBicatToOp.obj b) ⋙
        looseBicatToOp.mapFunctor a b =
      𝟭 (looseBicatToOp.obj a ⟶ looseBicatToOp.obj b) :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

private def looseBicatMapFunctorInv (a b : LooseBicat (LooseOp D)) :
    (looseBicatToOp.obj a ⟶ looseBicatToOp.obj b) ⥤ (a ⟶ b) where
  obj m := (Loose.lop m.unop : LooseOp.Loose a.obj b.obj)
  map α := (Cell.lop α.unop2 : LooseOp.Cell _ _ _ _)
  map_id X := Cell.ext (by
    let x : a ⟶ b := (Loose.lop X.unop : LooseOp.Loose a.obj b.obj)
    exact (@LooseHom.id_def D _ _ b.obj.unlop a.obj.unlop X.unop).trans
      (congrArg (fun c : LooseOp.Cell _ _ _ _ => c.unlop)
        (@LooseHom.id_def (LooseOp D) _ _ a.obj b.obj x)).symm)
  map_comp := fun {X Y Z} α β => Cell.ext (by
    let x : a ⟶ b := (Loose.lop X.unop : LooseOp.Loose a.obj b.obj)
    let y : a ⟶ b := (Loose.lop Y.unop : LooseOp.Loose a.obj b.obj)
    let z : a ⟶ b := (Loose.lop Z.unop : LooseOp.Loose a.obj b.obj)
    exact (@LooseHom.comp_def D _ _ b.obj.unlop a.obj.unlop _ _ _ α.unop2 β.unop2).trans
      (congrArg (fun c : LooseOp.Cell _ _ _ _ => c.unlop)
        (@LooseHom.comp_def (LooseOp D) _ _ a.obj b.obj x y z
          (Cell.lop α.unop2) (Cell.lop β.unop2))).symm)

/-- On each hom-category, `looseBicatToOp` induces an isomorphism (strict equivalence) of
categories. -/
def looseBicatMapFunctorEquiv (a b : LooseBicat (LooseOp D)) :
    (a ⟶ b) ≌ (looseBicatToOp.obj a ⟶ looseBicatToOp.obj b) where
  functor := looseBicatToOp.mapFunctor a b
  inverse := looseBicatMapFunctorInv a b
  unitIso := eqToIso (Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))
  counitIso := eqToIso (Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))
  functor_unitIso_comp _ := by
    rw [eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app, eqToHom_map, eqToHom_trans,
      eqToHom_refl]

end Lawful

end LooseOp

end TauCeti
