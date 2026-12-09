/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Basic
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The quintet double category of a strict bicategory

The quintet double category has the objects and arrows of a strict bicategory in both
directions. A square with boundary `(p, q, l, r)` is a genuine 2-cell
`p ≫ r ⟶ l ≫ q`. Both pastings use whiskering and composition of 2-cells, with the
associators recording the parenthesization. Strictness makes the boundaries into ordinary
categories; it does not require the 2-cells to be invertible or equal.

Removing identity vertical boundaries identifies horizontal globular quintet cells with
the original 2-cells. This gives a fully faithful evaluation functor on each hom-category.

Vertical globular evaluation identifies a square with the reversed 2-cell between
its vertical boundaries. It is a fully faithful functor into the opposite hom-category,
so invertible reversed 2-cells lift to invertible vertical globular cells.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Corollary 3.14.
-/

public section

universe w v u

namespace TauCeti.StrictDoubleCategory

open CategoryTheory
open scoped Bicategory

namespace Quintet

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

private def data (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] :
    DoubleCategoryStruct.{w} B (StrictBicategory.category B) (StrictBicategory.category B) where
  Cell p q l r := p ≫ r ⟶ l ≫ q
  hId f := (λ_ f).hom ≫ (ρ_ f).inv
  vId f := (ρ_ f).hom ≫ (λ_ f).inv
  hComp {_ _ _ _ _ _ p q r t l m n} α β :=
    (α_ p q n).hom ≫ p ◁ β ≫ (α_ p m t).inv ≫ α ▷ t ≫ (α_ l r t).hom
  vComp {_ _ _ _ _ _ p q r l m n t} α β :=
    (α_ p m t).inv ≫ α ▷ t ≫ (α_ l q t).hom ≫ l ◁ β ≫ (α_ l n r).inv

private theorem cast_eq {a b c d : B} {p p' : a ⟶ b} {q q' : c ⟶ d}
    {l l' : a ⟶ c} {r r' : b ⟶ d} (hp : p = p') (hq : q = q')
    (hl : l = l') (hr : r = r') (α : (data B).Cell p q l r) :
    α.cast hp hq hl hr =
      p' ◁ eqToHom hr.symm ≫ eqToHom hp.symm ▷ r ≫ α ≫
        eqToHom hl ▷ q ≫ l' ◁ eqToHom hq := by
  subst hp hq hl hr
  dsimp only [data] at α ⊢
  simp

private theorem hId_hComp {a b c d : B} {p : a ⟶ b} {q : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d}
    (α : (data B).Cell p q l r) :
    (data B).hComp ((data B).hId l) α = DoubleCategoryStruct.Cell.cast (D := data B)
      (Bicategory.Strict.id_comp p).symm (Bicategory.Strict.id_comp q).symm rfl rfl α := by
  rw [Quintet.cast_eq]
  dsimp only [Quintet.data] at α ⊢
  dsimp only [edgeId, edgeComp]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp]
  rw [← eqToIso.hom (Bicategory.Strict.id_comp p),
    ← eqToIso.inv (Bicategory.Strict.id_comp q),
    ← Bicategory.Strict.leftUnitor_eqToIso, ← Bicategory.Strict.leftUnitor_eqToIso]
  bicategory

private theorem hComp_hId {a b c d : B} {p : a ⟶ b} {q : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d}
    (α : (data B).Cell p q l r) :
    (data B).hComp α ((data B).hId r) = DoubleCategoryStruct.Cell.cast (D := data B)
      (Bicategory.Strict.comp_id p).symm (Bicategory.Strict.comp_id q).symm rfl rfl α := by
  rw [Quintet.cast_eq]
  dsimp only [Quintet.data] at α ⊢
  dsimp only [edgeId, edgeComp]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp]
  rw [← eqToIso.hom (Bicategory.Strict.comp_id p),
    ← eqToIso.inv (Bicategory.Strict.comp_id q),
    ← Bicategory.Strict.rightUnitor_eqToIso, ← Bicategory.Strict.rightUnitor_eqToIso]
  bicategory

private theorem vId_vComp {a b c d : B} {p : a ⟶ b} {q : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d}
    (α : (data B).Cell p q l r) :
    (data B).vComp ((data B).vId p) α = DoubleCategoryStruct.Cell.cast (D := data B) rfl rfl
      (Bicategory.Strict.id_comp l).symm (Bicategory.Strict.id_comp r).symm α := by
  rw [Quintet.cast_eq]
  dsimp only [Quintet.data] at α ⊢
  dsimp only [edgeId, edgeComp]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]
  rw [← eqToIso.hom (Bicategory.Strict.id_comp r),
    ← eqToIso.inv (Bicategory.Strict.id_comp l),
    ← Bicategory.Strict.leftUnitor_eqToIso, ← Bicategory.Strict.leftUnitor_eqToIso]
  bicategory

private theorem vComp_vId {a b c d : B} {p : a ⟶ b} {q : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d}
    (α : (data B).Cell p q l r) :
    (data B).vComp α ((data B).vId q) = DoubleCategoryStruct.Cell.cast (D := data B) rfl rfl
      (Bicategory.Strict.comp_id l).symm (Bicategory.Strict.comp_id r).symm α := by
  rw [Quintet.cast_eq]
  dsimp only [Quintet.data] at α ⊢
  dsimp only [edgeId, edgeComp]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]
  rw [← eqToIso.hom (Bicategory.Strict.comp_id r),
    ← eqToIso.inv (Bicategory.Strict.comp_id l),
    ← Bicategory.Strict.rightUnitor_eqToIso, ← Bicategory.Strict.rightUnitor_eqToIso]
  bicategory

private theorem hComp_assoc {a b c d e f g k : B} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {p' : e ⟶ f} {q' : f ⟶ g} {r' : g ⟶ k} {l : a ⟶ e} {m : b ⟶ f}
    {n : c ⟶ g} {t : d ⟶ k} (α : (data B).Cell p p' l m) (β : (data B).Cell q q' m n)
    (γ : (data B).Cell r r' n t) :
    (data B).hComp ((data B).hComp α β) γ = DoubleCategoryStruct.Cell.cast (D := data B)
      (Bicategory.Strict.assoc p q r).symm (Bicategory.Strict.assoc p' q' r').symm rfl rfl
      ((data B).hComp α ((data B).hComp β γ)) := by
  rw [Quintet.cast_eq]
  dsimp only [Quintet.data] at α β γ ⊢
  dsimp only [edgeComp]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp]
  rw [← eqToIso.hom (Bicategory.Strict.assoc p q r),
    ← eqToIso.inv (Bicategory.Strict.assoc p' q' r'),
    ← Bicategory.Strict.associator_eqToIso, ← Bicategory.Strict.associator_eqToIso]
  bicategory

private theorem vComp_assoc {a b c d e f g k : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {t : g ⟶ k} {l : a ⟶ c} {m : c ⟶ e} {n : e ⟶ g} {l' : b ⟶ d}
    {m' : d ⟶ f} {n' : f ⟶ k} (α : (data B).Cell p q l l') (β : (data B).Cell q r m m')
    (γ : (data B).Cell r t n n') :
    (data B).vComp ((data B).vComp α β) γ = DoubleCategoryStruct.Cell.cast (D := data B) rfl rfl
      (Bicategory.Strict.assoc l m n).symm (Bicategory.Strict.assoc l' m' n').symm
      ((data B).vComp α ((data B).vComp β γ)) := by
  rw [Quintet.cast_eq]
  dsimp only [Quintet.data] at α β γ ⊢
  dsimp only [edgeComp]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]
  rw [← eqToIso.hom (Bicategory.Strict.assoc l' m' n'),
    ← eqToIso.inv (Bicategory.Strict.assoc l m n),
    ← Bicategory.Strict.associator_eqToIso, ← Bicategory.Strict.associator_eqToIso]
  bicategory

private theorem interchange {a b c d e f g k i : B} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e}
    {t : e ⟶ f} {x : g ⟶ k} {y : k ⟶ i} {l : a ⟶ d} {m : b ⟶ e}
    {n : c ⟶ f} {l' : d ⟶ g} {m' : e ⟶ k} {n' : f ⟶ i}
    (α : (data B).Cell p r l m) (β : (data B).Cell q t m n)
    (γ : (data B).Cell r x l' m') (δ : (data B).Cell t y m' n') :
    (data B).vComp ((data B).hComp α β) ((data B).hComp γ δ) =
      (data B).hComp ((data B).vComp α γ) ((data B).vComp β δ) := by
  dsimp only [Quintet.data] at α β γ δ ⊢
  dsimp only [edgeComp]
  let first := (α_ p q (n ≫ n')).hom ≫ p ◁ (α_ q n n').inv ≫
    p ◁ (β ▷ n') ≫ p ◁ (α_ m t n').hom ≫ (α_ p m (t ≫ n')).inv
  let last := (α_ l r (m' ≫ y)).hom ≫ l ◁ (α_ r m' y).inv ≫
    l ◁ (γ ▷ y) ≫ l ◁ (α_ l' x y).hom ≫ (α_ l l' (x ≫ y)).inv
  calc
    _ = first ≫ α ▷ (t ≫ n') ≫ (l ≫ r) ◁ δ ≫ last := by
      dsimp only [first, last]
      bicategory
    _ = first ≫ (p ≫ m) ◁ δ ≫ α ▷ (m' ≫ y) ≫ last := by
      rw [Bicategory.whisker_exchange_assoc]
    _ = _ := by
      dsimp only [first, last]
      bicategory

private theorem hId_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (data B).hId (f ≫ g) = (data B).vComp ((data B).hId f) ((data B).hId g) := by
  dsimp only [Quintet.data, edgeComp]
  bicategory

private theorem vId_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (data B).vId (f ≫ g) = (data B).hComp ((data B).vId f) ((data B).vId g) := by
  dsimp only [Quintet.data, edgeComp]
  bicategory

private theorem hId_id (a : B) : (data B).hId (𝟙 a) = (data B).vId (𝟙 a) := by
  dsimp only [Quintet.data, edgeId]
  bicategory

end Quintet

/-- The quintet double category of a strict bicategory. Squares are 2-cells from the
top-then-right composite to the left-then-bottom composite. -/
def quintet (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] :
    StrictDoubleCategory.{w} B (StrictBicategory.category B) (StrictBicategory.category B) where
  toDoubleCategoryStruct := Quintet.data B
  hId_hComp := Quintet.hId_hComp
  hComp_hId := Quintet.hComp_hId
  vId_vComp := Quintet.vId_vComp
  vComp_vId := Quintet.vComp_vId
  hComp_assoc := Quintet.hComp_assoc
  vComp_assoc := Quintet.vComp_assoc
  interchange := Quintet.interchange
  hId_comp := Quintet.hId_comp
  vId_comp := Quintet.vId_comp
  hId_id := Quintet.hId_id

namespace quintet

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Quintet squares are exactly the 2-cells with the indicated composite source and target.
The inverse constructs a square from any such 2-cell. -/
def cellEquiv {a b c d : B} (p : a ⟶ b) (q : c ⟶ d) (l : a ⟶ c) (r : b ⟶ d) :
    (quintet B).Cell p q l r ≃ (p ≫ r ⟶ l ≫ q) := Equiv.refl _

/-- A quintet square is determined by its underlying 2-cell. -/
@[ext]
theorem cell_ext {a b c d : B} {p : a ⟶ b} {q : c ⟶ d} {l : a ⟶ c} {r : b ⟶ d}
    {α β : (quintet B).Cell p q l r}
    (h : cellEquiv p q l r α = cellEquiv p q l r β) : α = β :=
  (cellEquiv p q l r).injective h

/-- The horizontal identity square uses the left and inverse right unitors. -/
@[simp]
theorem cellEquiv_hId {a b : B} (f : a ⟶ b) :
    cellEquiv (𝟙 a) (𝟙 b) f f ((quintet B).hId f) = (λ_ f).hom ≫ (ρ_ f).inv :=
  (rfl)

/-- The vertical identity square uses the right and inverse left unitors. -/
@[simp]
theorem cellEquiv_vId {a b : B} (f : a ⟶ b) :
    cellEquiv f f (𝟙 a) (𝟙 b) ((quintet B).vId f) = (ρ_ f).hom ≫ (λ_ f).inv :=
  (rfl)

/-- Horizontal pasting first applies the right square, then the left square. -/
@[simp]
theorem cellEquiv_hComp {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : a ⟶ d} {m : b ⟶ e} {n : c ⟶ f}
    (α : (quintet B).Cell p r l m) (β : (quintet B).Cell q t m n) :
    cellEquiv (p ≫ q) (r ≫ t) l n ((quintet B).hComp α β) =
      (α_ p q n).hom ≫ p ◁ cellEquiv q t m n β ≫ (α_ p m t).inv ≫
        cellEquiv p r l m α ▷ t ≫ (α_ l r t).hom :=
  (rfl)

/-- Vertical pasting first applies the upper square, then the lower square. -/
@[simp]
theorem cellEquiv_vComp {a b c d e f : B} {p : a ⟶ b} {q : c ⟶ d}
    {r : e ⟶ f} {l : a ⟶ c} {m : b ⟶ d} {n : c ⟶ e} {t : d ⟶ f}
    (α : (quintet B).Cell p q l m) (β : (quintet B).Cell q r n t) :
    cellEquiv p r (l ≫ n) (m ≫ t) ((quintet B).vComp α β) =
      (α_ p m t).inv ≫ cellEquiv p q l m α ▷ t ≫ (α_ l q t).hom ≫
        l ◁ cellEquiv q r n t β ≫ (α_ l n r).inv :=
  (rfl)

/-- Changing a quintet boundary conjugates its 2-cell by the corresponding equality maps.
This formula keeps the four boundary changes separate, so it also applies when only one
boundary changes. -/
theorem cellEquiv_cast {a b c d : B} {p p' : a ⟶ b} {q q' : c ⟶ d}
    {l l' : a ⟶ c} {r r' : b ⟶ d} (hp : p = p') (hq : q = q')
    (hl : l = l') (hr : r = r') (α : (quintet B).Cell p q l r) :
    cellEquiv p' q' l' r' (α.cast hp hq hl hr) =
      p' ◁ eqToHom hr.symm ≫ eqToHom hp.symm ▷ r ≫ cellEquiv p q l r α ≫
        eqToHom hl ▷ q ≫ l' ◁ eqToHom hq :=
  Quintet.cast_eq hp hq hl hr α

/-- Remove the identity vertical boundaries of a horizontal globular quintet cell.
The unitors identify its source `p ≫ 𝟙` with `p` and its target `𝟙 ≫ q` with `q`. -/
def horizontalCellEquiv {a b : B} (p q : (quintet B).HorizontalGlobular a b) :
    (p ⟶ q) ≃ (p.edge ⟶ q.edge) :=
  (HorizontalGlobular.homEquiv p q).trans
    ((cellEquiv p.edge q.edge (𝟙 a) (𝟙 b)).trans
      (Iso.homCongr (ρ_ p.edge) (λ_ q.edge)))

/-- The globular identification inserts the inverse right and forward left unitor. -/
@[simp]
theorem horizontalCellEquiv_apply {a b : B}
    {p q : (quintet B).HorizontalGlobular a b} (α : p ⟶ q) :
    horizontalCellEquiv p q α =
      (ρ_ p.edge).inv ≫ cellEquiv p.edge q.edge (𝟙 a) (𝟙 b) α.cell ≫
        (λ_ q.edge).hom := by
  simp [horizontalCellEquiv, Iso.homCongr]

/-- Inserting identity vertical boundaries uses the forward right and inverse left unitor. -/
@[simp]
theorem horizontalCellEquiv_symm_apply_cell {a b : B}
    (p q : (quintet B).HorizontalGlobular a b) (α : p.edge ⟶ q.edge) :
    cellEquiv p.edge q.edge (𝟙 a) (𝟙 b) ((horizontalCellEquiv p q).symm α).cell =
      (ρ_ p.edge).hom ≫ α ≫ (λ_ q.edge).inv := by
  simp [horizontalCellEquiv, Iso.homCongr]

/-- Evaluate horizontal globular quintet cells as the original 2-cells.
The object map is exposed because it indexes the mapped 2-cells. -/
@[expose]
def horizontalEvaluation (a b : B) : (quintet B).HorizontalGlobular a b ⥤ (a ⟶ b) where
  obj p := p.edge
  map α := horizontalCellEquiv _ _ α
  map_id p := by
    rw [horizontalCellEquiv_apply, HorizontalGlobular.id_cell, cellEquiv_vId]
    simp
  map_comp {p q r} α β := by
    rw [horizontalCellEquiv_apply, HorizontalGlobular.comp_cell, cellEquiv_cast,
      cellEquiv_vComp, horizontalCellEquiv_apply, horizontalCellEquiv_apply]
    simp only [edgeId, eqToHom_refl, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    erw [← eqToIso.hom (Bicategory.Strict.id_comp (𝟙 a)),
      ← eqToIso.inv (Bicategory.Strict.id_comp (𝟙 b)),
      ← Bicategory.Strict.leftUnitor_eqToIso, ← Bicategory.Strict.leftUnitor_eqToIso]
    bicategory

@[simp]
theorem horizontalEvaluation_obj {a b : B} (p : (quintet B).HorizontalGlobular a b) :
    (horizontalEvaluation a b).obj p = p.edge := (rfl)

@[simp]
theorem horizontalEvaluation_map {a b : B}
    {p q : (quintet B).HorizontalGlobular a b} (α : p ⟶ q) :
    (horizontalEvaluation a b).map α = horizontalCellEquiv p q α := (rfl)

/-- Globular evaluation is bijective on 2-cells. -/
def fullyFaithfulHorizontalEvaluation (a b : B) : (horizontalEvaluation a b).FullyFaithful where
  preimage α := (horizontalCellEquiv _ _).symm α
  map_preimage α := (horizontalCellEquiv _ _).apply_symm_apply α
  preimage_map α := (horizontalCellEquiv _ _).symm_apply_apply α

instance {a b : B} : (horizontalEvaluation a b).Full :=
  (fullyFaithfulHorizontalEvaluation a b).full

instance {a b : B} : (horizontalEvaluation a b).Faithful :=
  (fullyFaithfulHorizontalEvaluation a b).faithful

/-- A vertical globular square is a reversed 2-cell between its vertical boundaries.
The inverse inserts the left and inverse right unitors. -/
def verticalCellEquiv {a b : B} (l r : a ⟶ b) :
    (quintet B).Cell (𝟙 a) (𝟙 b) l r ≃ (r ⟶ l) :=
  (cellEquiv (𝟙 a) (𝟙 b) l r).trans
    (Iso.homCongr (λ_ r) (ρ_ l))

theorem verticalCellEquiv_apply {a b : B} (l r : a ⟶ b)
    (α : (quintet B).Cell (𝟙 a) (𝟙 b) l r) :
    verticalCellEquiv l r α =
      (λ_ r).inv ≫ cellEquiv (𝟙 a) (𝟙 b) l r α ≫ (ρ_ l).hom := (rfl)

/-- Vertical pasting is horizontal composition of the reversed 2-cells. -/
@[simp]
theorem verticalCellEquiv_vComp {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (α : (quintet B).Cell (𝟙 a) (𝟙 b) f f')
    (β : (quintet B).Cell (𝟙 b) (𝟙 c) g g') :
    verticalCellEquiv (f ≫ g) (f' ≫ g') ((quintet B).vComp α β) =
      verticalCellEquiv f f' α ▷ g' ≫ f ◁ verticalCellEquiv g g' β := by
  simp only [verticalCellEquiv_apply, cellEquiv_vComp]
  bicategory

theorem cellEquiv_verticalCellEquiv_symm {a b : B} (l r : a ⟶ b) (α : r ⟶ l) :
    cellEquiv (𝟙 a) (𝟙 b) l r ((verticalCellEquiv l r).symm α) =
      (λ_ r).hom ≫ α ≫ (ρ_ l).inv := (rfl)

/-- Vertical globular evaluation reverses 2-cells: horizontal pasting is composition
in the opposite hom-category. The body is exposed so that mapped boundary objects compute. -/
@[expose]
def verticalGlobularEvaluation (a b : B) :
    (quintet B).VerticalGlobular a b ⥤ (a ⟶ b)ᵒᵖ where
  obj l := Opposite.op l.edge
  map {l r} α := (verticalCellEquiv l.edge r.edge α.cell).op
  map_id l := by
    apply Quiver.Hom.unop_inj
    simp only [verticalCellEquiv_apply, VerticalGlobular.homEquiv_id,
      ← VerticalGlobular.homEquiv_apply, cellEquiv_hId]
    simp
  map_comp {l m r} α β := by
    apply Quiver.Hom.unop_inj
    simp only [Quiver.Hom.unop_op, CategoryTheory.unop_comp, verticalCellEquiv_apply,
      ← VerticalGlobular.homEquiv_apply, VerticalGlobular.homEquiv_comp,
      cellEquiv_cast, cellEquiv_hComp]
    dsimp only [edgeId]
    have hi (x : B) :
        eqToHom (Category.id_comp (self := StrictBicategory.category B) (𝟙 x)).symm =
          (λ_ (𝟙 x)).inv := by
      rw [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso]
      rfl
    have hh (x : B) :
        eqToHom (Category.id_comp (self := StrictBicategory.category B) (𝟙 x)) =
          (λ_ (𝟙 x)).hom := by
      rw [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso]
      rfl
    simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
      Category.id_comp, hi, hh]
    bicategory

@[simp]
theorem verticalGlobularEvaluation_obj {a b : B} (l : (quintet B).VerticalGlobular a b) :
    (verticalGlobularEvaluation a b).obj l = Opposite.op l.edge := (rfl)

@[simp]
theorem verticalGlobularEvaluation_map_unop {a b : B}
    {l r : (quintet B).VerticalGlobular a b} (α : l ⟶ r) :
    ((verticalGlobularEvaluation a b).map α).unop = verticalCellEquiv l.edge r.edge α.cell :=
  (rfl)

/-- All reversed 2-cells arise uniquely from vertical globular quintet squares. -/
def fullyFaithfulVerticalGlobularEvaluation (a b : B) :
    (verticalGlobularEvaluation (B := B) a b).FullyFaithful where
  preimage {l r} α := ⟨(verticalCellEquiv l.edge r.edge).symm α.unop⟩
  map_preimage _ := Quiver.Hom.unop_inj (Equiv.apply_symm_apply _ _)
  preimage_map _ := HorizontalGlobular.hom_ext (Equiv.symm_apply_apply _ _)

instance (a b : B) : (verticalGlobularEvaluation (B := B) a b).Full :=
  (fullyFaithfulVerticalGlobularEvaluation a b).full

instance (a b : B) : (verticalGlobularEvaluation (B := B) a b).Faithful :=
  (fullyFaithfulVerticalGlobularEvaluation a b).faithful

section BoundaryChange

variable {a b c d : B} {p p' : a ⟶ b} {q q' : c ⟶ d}
  {l l' : a ⟶ c} {r r' : b ⟶ d}

/-- Prepending a horizontal globular 2-cell on the top precomposes a quintet square by that
2-cell, whiskered by the right boundary. -/
@[simp]
theorem cellEquiv_prependTop (σ : (⟨p'⟩ : (quintet B).HorizontalGlobular a b) ⟶ ⟨p⟩)
    (α : (quintet B).Cell p q l r) :
    cellEquiv p' q l r ((quintet B).prependTop σ α) =
      horizontalCellEquiv _ _ σ ▷ r ≫ cellEquiv p q l r α := by
  rw [prependTop_def, cellEquiv_cast, cellEquiv_vComp, horizontalCellEquiv_apply]
  dsimp only [edgeId]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]
  rw [← eqToIso.hom (Bicategory.Strict.id_comp l),
    ← eqToIso.inv (Bicategory.Strict.id_comp r),
    ← Bicategory.Strict.leftUnitor_eqToIso, ← Bicategory.Strict.leftUnitor_eqToIso]
  bicategory

/-- Appending a horizontal globular 2-cell on the bottom postcomposes a quintet square by that
2-cell, whiskered by the left boundary. -/
@[simp]
theorem cellEquiv_appendBottom (σ : (⟨q⟩ : (quintet B).HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (α : (quintet B).Cell p q l r) :
    cellEquiv p q' l r ((quintet B).appendBottom σ α) =
      cellEquiv p q l r α ≫ l ◁ horizontalCellEquiv _ _ σ := by
  rw [appendBottom_def, cellEquiv_cast, cellEquiv_vComp, horizontalCellEquiv_apply]
  dsimp only [edgeId]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]
  rw [← eqToIso.hom (Bicategory.Strict.comp_id l),
    ← eqToIso.inv (Bicategory.Strict.comp_id r),
    ← Bicategory.Strict.rightUnitor_eqToIso, ← Bicategory.Strict.rightUnitor_eqToIso]
  bicategory

/-- Prepending a vertical globular 2-cell on the left postcomposes the square by its reversed
component, whiskered by the bottom boundary. -/
@[simp]
theorem cellEquiv_prependLeft (τ : (⟨l'⟩ : (quintet B).VerticalGlobular a c) ⟶ ⟨l⟩)
    (α : (quintet B).Cell p q l r) :
    cellEquiv p q l' r ((quintet B).prependLeft τ α) =
      cellEquiv p q l r α ≫ verticalCellEquiv l' l τ.cell ▷ q := by
  rw [prependLeft_def]
  erw [cellEquiv_cast, cellEquiv_hComp]
  erw [verticalCellEquiv_apply]
  dsimp only [edgeId]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp]
  erw [← eqToIso.inv (Bicategory.Strict.id_comp p),
    ← eqToIso.hom (Bicategory.Strict.id_comp q),
    ← Bicategory.Strict.leftUnitor_eqToIso, ← Bicategory.Strict.leftUnitor_eqToIso]
  bicategory

/-- Appending a vertical globular 2-cell on the right precomposes the square by its reversed
component, whiskered by the top boundary. -/
@[simp]
theorem cellEquiv_appendRight (τ : (⟨r⟩ : (quintet B).VerticalGlobular b d) ⟶ ⟨r'⟩)
    (α : (quintet B).Cell p q l r) :
    cellEquiv p q l r' ((quintet B).appendRight τ α) =
      p ◁ verticalCellEquiv r r' τ.cell ≫ cellEquiv p q l r α := by
  rw [appendRight_def]
  erw [cellEquiv_cast, cellEquiv_hComp]
  erw [verticalCellEquiv_apply]
  dsimp only [edgeId]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp]
  erw [← eqToIso.inv (Bicategory.Strict.comp_id p),
    ← eqToIso.hom (Bicategory.Strict.comp_id q),
    ← Bicategory.Strict.rightUnitor_eqToIso, ← Bicategory.Strict.rightUnitor_eqToIso]
  bicategory

/-- Changing the top boundary precomposes a quintet square by the inverse globular
2-cell, whiskered by the right boundary. -/
@[simp]
theorem cellEquiv_changeTop (e : (quintet B).HorizontalIso p p')
    (α : (quintet B).Cell p q l r) :
    cellEquiv p' q l r ((quintet B).changeTop e α) =
      horizontalCellEquiv _ _ e.inv ▷ r ≫ cellEquiv p q l r α := by
  rw [changeTop_eq_prependTop, cellEquiv_prependTop]

/-- Changing the bottom boundary postcomposes by the evaluated globular 2-cell,
whiskered by the left boundary. -/
@[simp]
theorem cellEquiv_changeBottom (e : (quintet B).HorizontalIso q q')
    (α : (quintet B).Cell p q l r) :
    cellEquiv p q' l r ((quintet B).changeBottom e α) =
      cellEquiv p q l r α ≫ l ◁ horizontalCellEquiv _ _ e.hom := by
  rw [changeBottom_eq_appendBottom, cellEquiv_appendBottom]

/-- The inverse vertical globular cell changes the left boundary. Its reversed
component postcomposes the square, whiskered by the bottom boundary. -/
@[simp]
theorem cellEquiv_changeLeft (e : (quintet B).VerticalIso l l')
    (α : (quintet B).Cell p q l r) :
    cellEquiv p q l' r ((quintet B).changeLeft e α) =
      cellEquiv p q l r α ≫ verticalCellEquiv l' l e.inv.cell ▷ q := by
  rw [changeLeft_eq_prependLeft, cellEquiv_prependLeft]

/-- The forward vertical globular cell changes the right boundary. Its reversed
component precomposes the square, whiskered by the top boundary. -/
@[simp]
theorem cellEquiv_changeRight (e : (quintet B).VerticalIso r r')
    (α : (quintet B).Cell p q l r) :
    cellEquiv p q l r' ((quintet B).changeRight e α) =
      p ◁ verticalCellEquiv r r' e.hom.cell ≫ cellEquiv p q l r α := by
  rw [changeRight_eq_appendRight, cellEquiv_appendRight]

end BoundaryChange

end quintet

end TauCeti.StrictDoubleCategory
