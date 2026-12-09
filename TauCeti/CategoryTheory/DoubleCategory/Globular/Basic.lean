/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Products.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Transpose

/-!
# Globular cells of a strict double category

A horizontal globular cell of a strict double category `D` is a cell whose two vertical
boundaries are identity edges:

```text
       p
  a ──────→ b
  ‖         ‖
  ‖    α    ‖
  ‖         ‖
  a ──────→ b
       q
```

For fixed objects `a` and `b`, the horizontal edges `a ⟶ b` and the horizontal globular cells
between them form a category `D.HorizontalGlobular a b`, composed by vertical pasting and read
from top to bottom. Horizontal pasting is a functor `D.hCompFunctor` from the product of two
such categories, and restricting it to the vertical identity cell of a fixed edge gives the
whiskering functors `D.hWhiskerLeft` and `D.hWhiskerRight`.

Dually, a vertical globular cell has identity horizontal boundaries; these form the category
`D.VerticalGlobular a b` of vertical edges `a ⟶ b`, composed by horizontal pasting and read from
left to right. It is the horizontal globular category of the transpose of `D`, so that every
construction on horizontal globular cells applies to vertical ones.

Isomorphisms in these categories are the invertible globular cells, through which a represented
double category compares an edge path with a single generating edge. Pasting an arbitrary
globular cell onto a side of an arbitrary cell replaces that boundary edge along the globular
morphism; pasting an invertible globular cell gives the special case of changing a boundary along
an isomorphism.

## Main declarations

* `TauCeti.StrictDoubleCategory.HorizontalGlobular` and its `Category` instance;
* `TauCeti.StrictDoubleCategory.hCompFunctor`: horizontal pasting of horizontal globular cells,
  as a functor in both arguments;
* `TauCeti.StrictDoubleCategory.hWhiskerLeft` and `TauCeti.StrictDoubleCategory.hWhiskerRight`;
* `TauCeti.StrictDoubleCategory.VerticalGlobular`, with `VerticalGlobular.homEquiv_comp`
  describing its composition by horizontal pasting;
* `TauCeti.StrictDoubleCategory.HorizontalIso` and `TauCeti.StrictDoubleCategory.VerticalIso`:
  invertible globular cells;
* `TauCeti.StrictDoubleCategory.prependTop`, `appendBottom`, `prependLeft` and `appendRight`:
  pasting an arbitrary globular cell onto a side of a square, functorially in the globular
  morphism. `prependTop_vComp`, `appendBottom_vComp`, `prependLeft_hComp` and `appendRight_hComp`
  move a boundary action onto the participating cell of a pasting, and
  `vComp_appendBottom_eq_vComp_prependTop` and `hComp_appendRight_eq_hComp_prependLeft` move a
  globular cell across a shared boundary. Actions on distinct boundaries commute:
  `appendBottom_prependTop` and `appendRight_prependLeft` for opposite boundaries, and
  `prependLeft_prependTop`, `appendRight_prependTop`, `appendRight_appendBottom` and
  `prependLeft_appendBottom` for adjacent ones;
* `TauCeti.StrictDoubleCategory.changeTop`, `changeBottom`, `changeLeft` and `changeRight`:
  replacing a boundary of a cell along an invertible globular cell, obtained by applying the
  arbitrary boundary actions to the isomorphism components. `changeTop_vComp`, `changeBottom_vComp`,
  `changeLeft_hComp` and `changeRight_hComp` move a change of an outer edge of a pasting onto the
  cell carrying that edge, and `vComp_changeBottom_changeTop` and `hComp_changeRight_changeLeft`
  show that changing a shared edge on both sides leaves a pasting unchanged. Changes of two
  different boundaries commute: `changeBottom_changeTop` and `changeRight_changeLeft` for opposite
  boundaries, and `changeLeft_changeTop`, `changeRight_changeTop`, `changeRight_changeBottom` and
  `changeLeft_changeBottom` for adjacent ones.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; arXiv:2506.23651.
-/

public section

universe s u h v

namespace TauCeti

open CategoryTheory DoubleCategoryStruct

namespace StrictDoubleCategory

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

/-- The horizontal edges from `a` to `b` of a strict double category `D`, as the objects of the
category of horizontal globular cells between them. -/
@[ext]
structure HorizontalGlobular (D : StrictDoubleCategory.{s} O H V) (a b : O) : Type h where
  /-- Regard a horizontal edge as an object of the horizontal globular category. -/
  mk ::
  /-- The underlying horizontal edge. -/
  edge : Edge H a b

/-- A horizontal globular cell from `p` to `q`: a cell with top `p`, bottom `q` and identity
vertical boundaries. -/
@[ext]
structure HorizontalGlobular.Hom {a b : O} (p q : D.HorizontalGlobular a b) where
  /-- The underlying cell of `D`. -/
  cell : D.Cell p.edge q.edge (edgeId V a) (edgeId V b)

/-- The horizontal globular cells between horizontal edges `a ⟶ b`, composed by vertical
pasting. The composite cell has vertical boundaries `𝟙 ≫ 𝟙`, which are transported back to
the identity edges. -/
instance (a b : O) : Category.{s} (D.HorizontalGlobular a b) where
  Hom := HorizontalGlobular.Hom D
  id p := ⟨D.vId p.edge⟩
  comp α β := ⟨(D.vComp α.cell β.cell).cast rfl rfl (Category.id_comp (self := V) _)
    (Category.id_comp (self := V) _)⟩
  id_comp α := by
    ext
    simp
  comp_id α := by
    ext
    simp
  assoc α β γ := by
    ext
    simp [vComp_assoc]

namespace HorizontalGlobular

variable {D} {a b : O}

@[ext]
theorem hom_ext {p q : D.HorizontalGlobular a b} {α β : p ⟶ q} (h : α.cell = β.cell) :
    α = β :=
  Hom.ext h

@[simp]
theorem id_cell (p : D.HorizontalGlobular a b) : (𝟙 p : p ⟶ p).cell = D.vId p.edge :=
  rfl

@[simp]
theorem comp_cell {p q r : D.HorizontalGlobular a b} (α : p ⟶ q) (β : q ⟶ r) :
    (α ≫ β).cell = (D.vComp α.cell β.cell).cast rfl rfl (Category.id_comp (self := V) _)
      (Category.id_comp (self := V) _) :=
  rfl

/-- Horizontal globular cells from `p` to `q` are the cells of `D` with boundary
`(p, q, 𝟙, 𝟙)`. -/
def homEquiv (p q : D.HorizontalGlobular a b) :
    (p ⟶ q) ≃ D.Cell p.edge q.edge (edgeId V a) (edgeId V b) where
  toFun α := α.cell
  invFun α := ⟨α⟩

@[simp]
theorem homEquiv_apply {p q : D.HorizontalGlobular a b} (α : p ⟶ q) :
    homEquiv p q α = α.cell :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply_cell {p q : D.HorizontalGlobular a b}
    (α : D.Cell p.edge q.edge (edgeId V a) (edgeId V b)) :
    ((homEquiv p q).symm α).cell = α :=
  (rfl)

end HorizontalGlobular

variable {a b c : O}

/-- Horizontal pasting of horizontal globular cells, as a functor of both arguments: composition
on edges and horizontal pasting on cells. -/
@[expose]
def hCompFunctor :
    D.HorizontalGlobular a b × D.HorizontalGlobular b c ⥤ D.HorizontalGlobular a c where
  obj p := ⟨edgeComp H p.1.edge p.2.edge⟩
  map α := ⟨D.hComp α.1.cell α.2.cell⟩
  map_id p := by
    ext
    rw [prod_id, HorizontalGlobular.id_cell, HorizontalGlobular.id_cell,
      HorizontalGlobular.id_cell, D.vId_comp]
  map_comp α β := by
    ext
    rw [prod_comp, HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell,
      HorizontalGlobular.comp_cell, hComp_cast_cast, ← D.interchange]

@[simp]
theorem hCompFunctor_obj (p : D.HorizontalGlobular a b × D.HorizontalGlobular b c) :
    D.hCompFunctor.obj p = ⟨edgeComp H p.1.edge p.2.edge⟩ :=
  rfl

@[simp]
theorem hCompFunctor_map_cell {p q : D.HorizontalGlobular a b × D.HorizontalGlobular b c}
    (α : p ⟶ q) : (D.hCompFunctor.map α).cell = D.hComp α.1.cell α.2.cell :=
  rfl

/-- Right whiskering of horizontal globular cells by a horizontal edge `r`: composition with
`r` on edges, and horizontal pasting with the vertical identity cell of `r` on cells. It is the
restriction of `D.hCompFunctor` to the identity of `r` in the second argument. -/
@[expose]
def hWhiskerRight (r : Edge H b c) : D.HorizontalGlobular a b ⥤ D.HorizontalGlobular a c :=
  Prod.sectL _ (⟨r⟩ : D.HorizontalGlobular b c) ⋙ D.hCompFunctor

/-- Left whiskering of horizontal globular cells by a horizontal edge `p`: composition with
`p` on edges, and horizontal pasting with the vertical identity cell of `p` on cells. It is the
restriction of `D.hCompFunctor` to the identity of `p` in the first argument. -/
@[expose]
def hWhiskerLeft (p : Edge H a b) : D.HorizontalGlobular b c ⥤ D.HorizontalGlobular a c :=
  Prod.sectR (⟨p⟩ : D.HorizontalGlobular a b) _ ⋙ D.hCompFunctor

@[simp]
theorem hWhiskerRight_obj (r : Edge H b c) (p : D.HorizontalGlobular a b) :
    (D.hWhiskerRight r).obj p = ⟨edgeComp H p.edge r⟩ :=
  rfl

@[simp]
theorem hWhiskerRight_map_cell (r : Edge H b c) {p q : D.HorizontalGlobular a b} (α : p ⟶ q) :
    ((D.hWhiskerRight r).map α).cell = D.hComp α.cell (D.vId r) :=
  rfl

@[simp]
theorem hWhiskerLeft_obj (p : Edge H a b) (q : D.HorizontalGlobular b c) :
    (D.hWhiskerLeft p).obj q = ⟨edgeComp H p q.edge⟩ :=
  rfl

@[simp]
theorem hWhiskerLeft_map_cell (p : Edge H a b) {q r : D.HorizontalGlobular b c} (α : q ⟶ r) :
    ((D.hWhiskerLeft p).map α).cell = D.hComp (D.vId p) α.cell :=
  rfl

namespace HorizontalGlobular

variable {D} {a b : O}

/-- Equality of horizontal edges, viewed as a globular morphism, transports the identity cell. -/
@[simp]
theorem eqToHom_cell {p q : D.HorizontalGlobular a b} (h : p = q) :
    (eqToHom h).cell = (D.vId p.edge).cast rfl (congrArg edge h) rfl rfl := by
  cases h
  rfl

/-- Precomposition by an equality morphism transports the top boundary of a globular cell. -/
@[simp high]
theorem eqToHom_comp_cell {p p' q : D.HorizontalGlobular a b} (h : p = p') (α : p' ⟶ q) :
    (eqToHom h ≫ α).cell = α.cell.cast (congrArg edge h).symm rfl rfl rfl := by
  cases h
  simp

/-- Equality morphisms on both sides transport the top and bottom boundaries of a cell. -/
theorem eqToHom_comp_eqToHom_cell {p p' q q' : D.HorizontalGlobular a b}
    (h : p = p') (α : p' ⟶ q) (h' : q = q') :
    (eqToHom h ≫ α ≫ eqToHom h').cell =
      α.cell.cast (congrArg edge h).symm (congrArg edge h') rfl rfl := by
  cases h
  cases h'
  simp

/-- Postcomposition by an equality morphism transports the bottom boundary of a globular cell. -/
@[simp high]
theorem comp_eqToHom_cell {p q q' : D.HorizontalGlobular a b} (α : p ⟶ q) (h : q = q') :
    (α ≫ eqToHom h).cell = α.cell.cast rfl (congrArg edge h) rfl rfl := by
  cases h
  simp

/-- Heterogeneously equal horizontal globular morphisms between equal edges have
heterogeneously equal underlying cells. -/
theorem cell_heq {p₁ p₂ q₁ q₂ : D.HorizontalGlobular a b} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {α : p₁ ⟶ q₁} {β : p₂ ⟶ q₂} (h : HEq α β) :
    HEq α.cell β.cell := by
  subst hp hq
  cases h
  rfl

end HorizontalGlobular

/-- An invertible horizontal globular cell between the horizontal edges `p` and `q`: an
isomorphism from `p` to `q` in the horizontal globular category. -/
abbrev HorizontalIso (p q : Edge H a b) : Type s :=
  (⟨p⟩ : D.HorizontalGlobular a b) ≅ ⟨q⟩

/-- The vertical edges from `a` to `b` of a strict double category `D`, as the objects of the
category of vertical globular cells between them: cells with identity horizontal boundaries,
composed by horizontal pasting. It is the horizontal globular category of the transpose of
`D`. -/
abbrev VerticalGlobular (a b : O) : Type v :=
  D.transpose.HorizontalGlobular a b

namespace VerticalGlobular

variable {D} {a b : O}

/-- Vertical globular cells from `l` to `r` are the cells of `D` with boundary
`(𝟙, 𝟙, l, r)`. -/
def homEquiv (l r : D.VerticalGlobular a b) :
    (l ⟶ r) ≃ D.Cell (edgeId H a) (edgeId H b) l.edge r.edge :=
  HorizontalGlobular.homEquiv l r

theorem homEquiv_apply {l r : D.VerticalGlobular a b} (α : l ⟶ r) :
    homEquiv l r α = α.cell :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply_cell {l r : D.VerticalGlobular a b}
    (α : D.Cell (edgeId H a) (edgeId H b) l.edge r.edge) :
    ((homEquiv l r).symm α).cell = α :=
  (rfl)

@[simp]
theorem homEquiv_id (l : D.VerticalGlobular a b) : homEquiv l l (𝟙 l) = D.hId l.edge := by
  rw [homEquiv_apply, HorizontalGlobular.id_cell]
  exact DoubleCategoryStruct.transpose_vId D.toDoubleCategoryStruct l.edge

/-- Composition of vertical globular cells is horizontal pasting, transported back from the
horizontal boundaries `𝟙 ≫ 𝟙` to identity edges. -/
@[simp]
theorem homEquiv_comp {l r t : D.VerticalGlobular a b} (α : l ⟶ r) (β : r ⟶ t) :
    homEquiv l t (α ≫ β) = (D.hComp (homEquiv l r α) (homEquiv r t β)).cast
      (Category.id_comp (self := H) _) (Category.id_comp (self := H) _) rfl rfl := by
  rw [homEquiv_apply, homEquiv_apply, homEquiv_apply, HorizontalGlobular.comp_cell]
  exact (DoubleCategoryStruct.transpose_cast D.toDoubleCategoryStruct _ _ _ _ _).trans
    (congrArg _ (DoubleCategoryStruct.transpose_vComp D.toDoubleCategoryStruct α.cell β.cell))

end VerticalGlobular

/-- An invertible vertical globular cell between the vertical edges `l` and `r`: an isomorphism
from `l` to `r` in the vertical globular category. -/
abbrev VerticalIso (l r : Edge V a b) : Type s :=
  D.transpose.HorizontalIso l r

section BoundaryChange

variable {a b c d : O} {p p' p'' : Edge H a b} {q q' q'' : Edge H c d} {l l' l'' : Edge V a c}
  {r r' r'' : Edge V b d}

/-- Paste a horizontal globular cell `σ : p' ⟶ p` onto the top boundary of a cell. -/
def prependTop (σ : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩) (α : D.Cell p q l r) :
    D.Cell p' q l r :=
  (D.vComp σ.cell α).cast rfl rfl (Category.id_comp (self := V) l)
    (Category.id_comp (self := V) r)

/-- Paste a horizontal globular cell `σ : q ⟶ q'` onto the bottom boundary of a cell. -/
def appendBottom (σ : (⟨q⟩ : D.HorizontalGlobular c d) ⟶ ⟨q'⟩) (α : D.Cell p q l r) :
    D.Cell p q' l r :=
  (D.vComp α σ.cell).cast rfl rfl (Category.comp_id (self := V) l)
    (Category.comp_id (self := V) r)

/-- Paste a vertical globular cell `τ : l' ⟶ l` onto the left boundary of a cell. It is
`prependTop` in the transpose. -/
def prependLeft (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩) (α : D.Cell p q l r) :
    D.Cell p q l' r :=
  D.transpose.prependTop τ α

/-- Paste a vertical globular cell `τ : r ⟶ r'` onto the right boundary of a cell. It is
`appendBottom` in the transpose. -/
def appendRight (τ : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩) (α : D.Cell p q l r) :
    D.Cell p q l r' :=
  D.transpose.appendBottom τ α

/-- Prepending on the left is prepending on the top in the transpose. -/
theorem prependLeft_eq_transpose_prependTop (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩)
    (α : D.Cell p q l r) :
    D.prependLeft τ α = D.transpose.prependTop τ α := (rfl)

/-- Appending on the right is appending on the bottom in the transpose. -/
theorem appendRight_eq_transpose_appendBottom (τ : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩)
    (α : D.Cell p q l r) :
    D.appendRight τ α = D.transpose.appendBottom τ α := (rfl)

/-- Prepending on the top pastes the globular cell above. -/
theorem prependTop_def (σ : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩) (α : D.Cell p q l r) :
    D.prependTop σ α = (D.vComp σ.cell α).cast rfl rfl (Category.id_comp (self := V) l)
      (Category.id_comp (self := V) r) := (rfl)

/-- Appending on the bottom pastes the globular cell below. -/
theorem appendBottom_def (σ : (⟨q⟩ : D.HorizontalGlobular c d) ⟶ ⟨q'⟩) (α : D.Cell p q l r) :
    D.appendBottom σ α = (D.vComp α σ.cell).cast rfl rfl (Category.comp_id (self := V) l)
      (Category.comp_id (self := V) r) := (rfl)

/-- Prepending on the left pastes the vertical globular cell on the left, by horizontal pasting
in `D`. -/
theorem prependLeft_def (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩) (α : D.Cell p q l r) :
    D.prependLeft τ α = (D.hComp τ.cell α).cast (Category.id_comp (self := H) p)
      (Category.id_comp (self := H) q) rfl rfl :=
  (D.transpose.prependTop_def τ α).trans
    (DoubleCategoryStruct.transpose_cast D.toDoubleCategoryStruct _ _ _ _ _)

/-- Appending on the right pastes the vertical globular cell on the right, by horizontal pasting
in `D`. -/
theorem appendRight_def (τ : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩) (α : D.Cell p q l r) :
    D.appendRight τ α = (D.hComp α τ.cell).cast (Category.comp_id (self := H) p)
      (Category.comp_id (self := H) q) rfl rfl :=
  (D.transpose.appendBottom_def τ α).trans
    (DoubleCategoryStruct.transpose_cast D.toDoubleCategoryStruct _ _ _ _ _)

@[simp]
theorem prependTop_id (α : D.Cell p q l r) :
    D.prependTop (𝟙 (⟨p⟩ : D.HorizontalGlobular a b)) α = α := by
  simp [prependTop_def]

@[simp]
theorem appendBottom_id (α : D.Cell p q l r) :
    D.appendBottom (𝟙 (⟨q⟩ : D.HorizontalGlobular c d)) α = α := by
  simp [appendBottom_def]

@[simp]
theorem prependTop_comp (σ' : (⟨p''⟩ : D.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σ : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩) (α : D.Cell p q l r) :
    D.prependTop (σ' ≫ σ) α = D.prependTop σ' (D.prependTop σ α) := by
  simp [prependTop_def, vComp_assoc]

@[simp]
theorem appendBottom_comp (σ : (⟨q⟩ : D.HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (σ' : (⟨q'⟩ : D.HorizontalGlobular c d) ⟶ ⟨q''⟩) (α : D.Cell p q l r) :
    D.appendBottom (σ ≫ σ') α = D.appendBottom σ' (D.appendBottom σ α) := by
  simp [appendBottom_def, vComp_assoc]

@[simp]
theorem prependLeft_id (α : D.Cell p q l r) :
    D.prependLeft (𝟙 (⟨l⟩ : D.VerticalGlobular a c)) α = α :=
  D.transpose.prependTop_id α

@[simp]
theorem appendRight_id (α : D.Cell p q l r) :
    D.appendRight (𝟙 (⟨r⟩ : D.VerticalGlobular b d)) α = α :=
  D.transpose.appendBottom_id α

@[simp]
theorem prependLeft_comp (τ' : (⟨l''⟩ : D.VerticalGlobular a c) ⟶ ⟨l'⟩)
    (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩) (α : D.Cell p q l r) :
    D.prependLeft (τ' ≫ τ) α = D.prependLeft τ' (D.prependLeft τ α) :=
  D.transpose.prependTop_comp τ' τ α

@[simp]
theorem appendRight_comp (τ : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩)
    (τ' : (⟨r'⟩ : D.VerticalGlobular b d) ⟶ ⟨r''⟩) (α : D.Cell p q l r) :
    D.appendRight (τ ≫ τ') α = D.appendRight τ' (D.appendRight τ α) :=
  D.transpose.appendBottom_comp τ τ' α

/-- Prepending an equality morphism on the top boundary transports the cell along that
equality. -/
@[simp]
theorem prependTop_eqToHom (h : (⟨p'⟩ : D.HorizontalGlobular a b) = ⟨p⟩)
    (α : D.Cell p q l r) :
    D.prependTop (eqToHom h) α = α.cast (congrArg HorizontalGlobular.edge h).symm rfl rfl rfl := by
  cases h
  simp

/-- Appending an equality morphism on the bottom boundary transports the cell along that
equality. -/
@[simp]
theorem appendBottom_eqToHom (h : (⟨q⟩ : D.HorizontalGlobular c d) = ⟨q'⟩)
    (α : D.Cell p q l r) :
    D.appendBottom (eqToHom h) α = α.cast rfl (congrArg HorizontalGlobular.edge h) rfl rfl := by
  cases h
  simp

/-- Prepending an equality morphism on the left boundary transports the cell along that
equality. -/
@[simp]
theorem prependLeft_eqToHom (h : (⟨l'⟩ : D.VerticalGlobular a c) = ⟨l⟩) (α : D.Cell p q l r) :
    D.prependLeft (eqToHom h) α =
      α.cast rfl rfl (congrArg HorizontalGlobular.edge h).symm rfl :=
  (D.transpose.prependTop_eqToHom h α).trans
    (DoubleCategoryStruct.transpose_cast D.toDoubleCategoryStruct _ _ _ _ _)

/-- Appending an equality morphism on the right boundary transports the cell along that
equality. -/
@[simp]
theorem appendRight_eqToHom (h : (⟨r⟩ : D.VerticalGlobular b d) = ⟨r'⟩) (α : D.Cell p q l r) :
    D.appendRight (eqToHom h) α =
      α.cast rfl rfl rfl (congrArg HorizontalGlobular.edge h) :=
  (D.transpose.appendBottom_eqToHom h α).trans
    (DoubleCategoryStruct.transpose_cast D.toDoubleCategoryStruct _ _ _ _ _)

/-- Prepending on the top boundary commutes with equality transport of the other boundaries. -/
@[simp]
theorem prependTop_cast (σ : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩)
    (hq : q = q') (hl : l = l') (hr : r = r') (α : D.Cell p q l r) :
    D.prependTop σ (α.cast rfl hq hl hr) = (D.prependTop σ α).cast rfl hq hl hr := by
  subst hq hl hr
  rfl

/-- Appending on the bottom boundary commutes with equality transport of the other
boundaries. -/
@[simp]
theorem appendBottom_cast (σ : (⟨q⟩ : D.HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (hp : p = p') (hl : l = l') (hr : r = r') (α : D.Cell p q l r) :
    D.appendBottom σ (α.cast hp rfl hl hr) = (D.appendBottom σ α).cast hp rfl hl hr := by
  subst hp hl hr
  rfl

/-- Prepending on the left boundary commutes with equality transport of the other boundaries. -/
@[simp]
theorem prependLeft_cast (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩)
    (hp : p = p') (hq : q = q') (hr : r = r') (α : D.Cell p q l r) :
    D.prependLeft τ (α.cast hp hq rfl hr) = (D.prependLeft τ α).cast hp hq rfl hr := by
  subst hp hq hr
  rfl

/-- Appending on the right boundary commutes with equality transport of the other
boundaries. -/
@[simp]
theorem appendRight_cast (τ : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩)
    (hp : p = p') (hq : q = q') (hl : l = l') (α : D.Cell p q l r) :
    D.appendRight τ (α.cast hp hq hl rfl) = (D.appendRight τ α).cast hp hq hl rfl := by
  subst hp hq hl
  rfl

/-- Prepending a horizontal globular cell onto the vertical identity yields its underlying
cell. -/
@[simp]
theorem prependTop_vId (σ : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩) :
    D.prependTop σ (D.vId p) = σ.cell := by
  simp [prependTop_def]

/-- Appending a horizontal globular cell onto the vertical identity yields its underlying
cell. -/
@[simp]
theorem appendBottom_vId (σ : (⟨q⟩ : D.HorizontalGlobular c d) ⟶ ⟨q'⟩) :
    D.appendBottom σ (D.vId q) = σ.cell := by
  simp [appendBottom_def]

/-- Prepending a vertical globular cell onto the horizontal identity yields its underlying
cell. -/
@[simp]
theorem prependLeft_hId (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩) :
    D.prependLeft τ (D.hId l) = τ.cell :=
  D.transpose.prependTop_vId τ

/-- Appending a vertical globular cell onto the horizontal identity yields its underlying
cell. -/
@[simp]
theorem appendRight_hId (τ : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩) :
    D.appendRight τ (D.hId r) = τ.cell :=
  D.transpose.appendBottom_vId τ

/-- Prepending on the top boundary of a vertical pasting prepends onto its upper cell. -/
theorem prependTop_vComp {x y : O} {s : Edge H x y} {n : Edge V c x} {t : Edge V d y}
    (σ : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩) (α : D.Cell p q l r) (β : D.Cell q s n t) :
    D.prependTop σ (D.vComp α β) = D.vComp (D.prependTop σ α) β := by
  simp only [prependTop_def, vComp_cast_top, vComp_assoc, Cell.cast_cast]

/-- Appending on the bottom boundary of a vertical pasting appends onto its lower cell. -/
theorem appendBottom_vComp {x y : O} {s s' : Edge H x y} {n : Edge V c x} {t : Edge V d y}
    (σ : (⟨s⟩ : D.HorizontalGlobular x y) ⟶ ⟨s'⟩) (α : D.Cell p q l r) (β : D.Cell q s n t) :
    D.appendBottom σ (D.vComp α β) = D.vComp α (D.appendBottom σ β) := by
  simp only [appendBottom_def, vComp_cast_bottom, vComp_assoc, Cell.cast_cast]

/-- Prepending on the left boundary of a horizontal pasting prepends onto its left cell. -/
theorem prependLeft_hComp {x y : O} {s : Edge H b x} {t : Edge H d y} {n : Edge V x y}
    (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩) (α : D.Cell p q l r) (β : D.Cell s t r n) :
    D.prependLeft τ (D.hComp α β) = D.hComp (D.prependLeft τ α) β :=
  D.transpose.prependTop_vComp τ α β

/-- Appending on the right boundary of a horizontal pasting appends onto its right cell. -/
theorem appendRight_hComp {x y : O} {s : Edge H b x} {t : Edge H d y} {n n' : Edge V x y}
    (τ : (⟨n⟩ : D.VerticalGlobular x y) ⟶ ⟨n'⟩) (α : D.Cell p q l r) (β : D.Cell s t r n) :
    D.appendRight τ (D.hComp α β) = D.hComp α (D.appendRight τ β) :=
  D.transpose.appendBottom_vComp τ α β

/-- Moving a horizontal globular cell across the shared boundary of a vertical pasting preserves
the composite. -/
theorem vComp_appendBottom_eq_vComp_prependTop {x y : O} {s : Edge H x y} {n : Edge V c x}
    {t : Edge V d y} (σ : (⟨q⟩ : D.HorizontalGlobular c d) ⟶ ⟨q'⟩) (α : D.Cell p q l r)
    (β : D.Cell q' s n t) :
    D.vComp (D.appendBottom σ α) β = D.vComp α (D.prependTop σ β) := by
  simp only [appendBottom_def, prependTop_def, vComp_cast_top, vComp_cast_bottom, vComp_assoc,
    Cell.cast_cast]

/-- Moving a vertical globular cell across the shared boundary of a horizontal pasting preserves
the composite. -/
theorem hComp_appendRight_eq_hComp_prependLeft {x y : O} {s : Edge H b x} {t : Edge H d y}
    {n : Edge V x y} (τ : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩) (α : D.Cell p q l r)
    (β : D.Cell s t r' n) :
    D.hComp (D.appendRight τ α) β = D.hComp α (D.prependLeft τ β) :=
  D.transpose.vComp_appendBottom_eq_vComp_prependTop τ α β

/-- Prepending on the top and appending on the bottom commute. -/
theorem appendBottom_prependTop (σ : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩)
    (σ' : (⟨q⟩ : D.HorizontalGlobular c d) ⟶ ⟨q'⟩) (α : D.Cell p q l r) :
    D.appendBottom σ' (D.prependTop σ α) = D.prependTop σ (D.appendBottom σ' α) := by
  simp only [prependTop_def, appendBottom_def, vComp_cast_top, vComp_cast_bottom, vComp_assoc,
    Cell.cast_cast]

/-- Prepending on the left and appending on the right commute. -/
theorem appendRight_prependLeft (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩)
    (τ' : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩) (α : D.Cell p q l r) :
    D.appendRight τ' (D.prependLeft τ α) = D.prependLeft τ (D.appendRight τ' α) :=
  D.transpose.appendBottom_prependTop τ τ' α

/-- Prepending on the top and on the left commute. -/
theorem prependLeft_prependTop (σ : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩)
    (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩) (α : D.Cell p q l r) :
    D.prependLeft τ (D.prependTop σ α) = D.prependTop σ (D.prependLeft τ α) := by
  rw [prependLeft_def, prependTop_def, prependLeft_def, prependTop_def,
    ← VerticalGlobular.homEquiv_apply τ]
  generalize σ.cell = σc
  generalize VerticalGlobular.homEquiv _ _ τ = τc
  have hσ : (D.hComp (D.vId (edgeId H a)) σc).cast (Category.id_comp (self := H) p')
      (Category.id_comp (self := H) p) rfl rfl = σc := by
    simp
  have hτ : (D.vComp (D.vId (edgeId H a)) τc).cast rfl rfl (Category.id_comp (self := V) l')
      (Category.id_comp (self := V) l) = τc := by
    simp
  conv_lhs => rw [← hτ]
  conv_rhs => rw [← hσ]
  rw [hComp_cast_cast, vComp_cast_cast, ← D.interchange, Cell.cast_cast, Cell.cast_cast]

/-- Prepending on the top and appending on the right commute. -/
theorem appendRight_prependTop (σ : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩)
    (τ : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩) (α : D.Cell p q l r) :
    D.appendRight τ (D.prependTop σ α) = D.prependTop σ (D.appendRight τ α) := by
  rw [appendRight_def, prependTop_def, appendRight_def, prependTop_def,
    ← VerticalGlobular.homEquiv_apply τ]
  generalize σ.cell = σc
  generalize VerticalGlobular.homEquiv _ _ τ = τc
  have hσ : (D.hComp σc (D.vId (edgeId H b))).cast (Category.comp_id (self := H) p')
      (Category.comp_id (self := H) p) rfl rfl = σc := by
    simp
  have hτ : (D.vComp (D.vId (edgeId H b)) τc).cast rfl rfl (Category.id_comp (self := V) r)
      (Category.id_comp (self := V) r') = τc := by
    simp
  conv_lhs => rw [← hτ]
  conv_rhs => rw [← hσ]
  rw [hComp_cast_cast, vComp_cast_cast, ← D.interchange, Cell.cast_cast, Cell.cast_cast]

/-- Appending on the bottom and appending on the right commute. -/
theorem appendRight_appendBottom (σ : (⟨q⟩ : D.HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (τ : (⟨r⟩ : D.VerticalGlobular b d) ⟶ ⟨r'⟩) (α : D.Cell p q l r) :
    D.appendRight τ (D.appendBottom σ α) = D.appendBottom σ (D.appendRight τ α) := by
  rw [appendRight_def, appendBottom_def, appendRight_def, appendBottom_def,
    ← VerticalGlobular.homEquiv_apply τ]
  generalize σ.cell = σc
  generalize VerticalGlobular.homEquiv _ _ τ = τc
  have hσ : (D.hComp σc (D.vId (edgeId H d))).cast (Category.comp_id (self := H) q)
      (Category.comp_id (self := H) q') rfl rfl = σc := by
    simp
  have hτ : (D.vComp τc (D.vId (edgeId H d))).cast rfl rfl (Category.comp_id (self := V) r)
      (Category.comp_id (self := V) r') = τc := by
    simp
  conv_lhs => rw [← hτ]
  conv_rhs => rw [← hσ]
  rw [hComp_cast_cast, vComp_cast_cast, ← D.interchange, Cell.cast_cast, Cell.cast_cast]

/-- Appending on the bottom and prepending on the left commute. -/
theorem prependLeft_appendBottom (σ : (⟨q⟩ : D.HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (τ : (⟨l'⟩ : D.VerticalGlobular a c) ⟶ ⟨l⟩) (α : D.Cell p q l r) :
    D.prependLeft τ (D.appendBottom σ α) = D.appendBottom σ (D.prependLeft τ α) :=
  (D.transpose.appendRight_prependTop τ σ α).symm

/-- Replace the top boundary `p` of a cell by `p'` along an invertible horizontal globular cell
`e : p ≅ p'`, by pasting the inverse of `e` on top of the cell. -/
def changeTop (e : D.HorizontalIso p p') (α : D.Cell p q l r) : D.Cell p' q l r :=
  D.prependTop e.inv α

/-- Replace the bottom boundary `q` of a cell by `q'` along an invertible horizontal globular cell
`e : q ≅ q'`, by pasting `e` below the cell. -/
def changeBottom (e : D.HorizontalIso q q') (α : D.Cell p q l r) : D.Cell p q' l r :=
  D.appendBottom e.hom α

/-- Replace the left boundary `l` of a cell by `l'` along an invertible vertical globular cell
`e : l ≅ l'`, by pasting the inverse of `e` to the left of the cell. It is the change of top
boundary in the transpose. -/
def changeLeft (e : D.VerticalIso l l') (α : D.Cell p q l r) : D.Cell p q l' r :=
  D.prependLeft e.inv α

/-- Replace the right boundary `r` of a cell by `r'` along an invertible vertical globular cell
`e : r ≅ r'`, by pasting `e` to the right of the cell. It is the change of bottom boundary in the
transpose. -/
def changeRight (e : D.VerticalIso r r') (α : D.Cell p q l r) : D.Cell p q l r' :=
  D.appendRight e.hom α

/-- Changing the top boundary is prepending the inverse globular cell. -/
theorem changeTop_eq_prependTop (e : D.HorizontalIso p p') (α : D.Cell p q l r) :
    D.changeTop e α = D.prependTop e.inv α := (rfl)

/-- Changing the bottom boundary is appending the forward globular cell. -/
theorem changeBottom_eq_appendBottom (e : D.HorizontalIso q q') (α : D.Cell p q l r) :
    D.changeBottom e α = D.appendBottom e.hom α := (rfl)

/-- Changing the left boundary is prepending the inverse vertical globular cell. -/
theorem changeLeft_eq_prependLeft (e : D.VerticalIso l l') (α : D.Cell p q l r) :
    D.changeLeft e α = D.prependLeft e.inv α := (rfl)

/-- Changing the right boundary is appending the forward vertical globular cell. -/
theorem changeRight_eq_appendRight (e : D.VerticalIso r r') (α : D.Cell p q l r) :
    D.changeRight e α = D.appendRight e.hom α := (rfl)

/-- Changing the left boundary is changing the top boundary in the transpose. -/
theorem changeLeft_eq_transpose_changeTop (e : D.VerticalIso l l') (α : D.Cell p q l r) :
    D.changeLeft e α = D.transpose.changeTop e α := (rfl)

/-- Changing the right boundary is changing the bottom boundary in the transpose. -/
theorem changeRight_eq_transpose_changeBottom (e : D.VerticalIso r r') (α : D.Cell p q l r) :
    D.changeRight e α = D.transpose.changeBottom e α := (rfl)

/-- Changing the top boundary pastes the inverse globular cell on top. -/
theorem changeTop_def (e : D.HorizontalIso p p') (α : D.Cell p q l r) :
    D.changeTop e α = (D.vComp e.inv.cell α).cast rfl rfl (Category.id_comp (self := V) l)
      (Category.id_comp (self := V) r) :=
  D.prependTop_def e.inv α

/-- Changing the bottom boundary pastes the globular cell below. -/
theorem changeBottom_def (e : D.HorizontalIso q q') (α : D.Cell p q l r) :
    D.changeBottom e α = (D.vComp α e.hom.cell).cast rfl rfl (Category.comp_id (self := V) l)
      (Category.comp_id (self := V) r) :=
  D.appendBottom_def e.hom α

/-- Changing the left boundary pastes the inverse vertical globular cell on the left, by
horizontal pasting in `D`. -/
theorem changeLeft_def (e : D.VerticalIso l l') (α : D.Cell p q l r) :
    D.changeLeft e α = (D.hComp e.inv.cell α).cast (Category.id_comp (self := H) p)
      (Category.id_comp (self := H) q) rfl rfl :=
  D.prependLeft_def e.inv α

/-- Changing the right boundary pastes the vertical globular cell on the right, by horizontal
pasting in `D`. -/
theorem changeRight_def (e : D.VerticalIso r r') (α : D.Cell p q l r) :
    D.changeRight e α = (D.hComp α e.hom.cell).cast (Category.comp_id (self := H) p)
      (Category.comp_id (self := H) q) rfl rfl :=
  D.appendRight_def e.hom α

@[simp]
theorem changeTop_refl (α : D.Cell p q l r) : D.changeTop (Iso.refl _) α = α :=
  D.prependTop_id α

@[simp]
theorem changeBottom_refl (α : D.Cell p q l r) : D.changeBottom (Iso.refl _) α = α :=
  D.appendBottom_id α

@[simp]
theorem changeTop_trans (e : D.HorizontalIso p p') (e' : D.HorizontalIso p' p'')
    (α : D.Cell p q l r) : D.changeTop (e ≪≫ e') α = D.changeTop e' (D.changeTop e α) :=
  D.prependTop_comp e'.inv e.inv α

@[simp]
theorem changeBottom_trans (e : D.HorizontalIso q q') (e' : D.HorizontalIso q' q'')
    (α : D.Cell p q l r) :
    D.changeBottom (e ≪≫ e') α = D.changeBottom e' (D.changeBottom e α) :=
  D.appendBottom_comp e.hom e'.hom α

@[simp]
theorem changeTop_symm_changeTop (e : D.HorizontalIso p p') (α : D.Cell p q l r) :
    D.changeTop e.symm (D.changeTop e α) = α := by
  rw [← changeTop_trans, Iso.self_symm_id, changeTop_refl]

@[simp]
theorem changeTop_changeTop_symm (e : D.HorizontalIso p p') (α : D.Cell p' q l r) :
    D.changeTop e (D.changeTop e.symm α) = α := by
  rw [← changeTop_trans, Iso.symm_self_id, changeTop_refl]

@[simp]
theorem changeBottom_symm_changeBottom (e : D.HorizontalIso q q') (α : D.Cell p q l r) :
    D.changeBottom e.symm (D.changeBottom e α) = α := by
  rw [← changeBottom_trans, Iso.self_symm_id, changeBottom_refl]

@[simp]
theorem changeBottom_changeBottom_symm (e : D.HorizontalIso q q') (α : D.Cell p q' l r) :
    D.changeBottom e (D.changeBottom e.symm α) = α := by
  rw [← changeBottom_trans, Iso.symm_self_id, changeBottom_refl]

@[simp]
theorem changeLeft_refl (α : D.Cell p q l r) : D.changeLeft (Iso.refl _) α = α :=
  D.prependLeft_id α

@[simp]
theorem changeRight_refl (α : D.Cell p q l r) : D.changeRight (Iso.refl _) α = α :=
  D.appendRight_id α

@[simp]
theorem changeLeft_trans (e : D.VerticalIso l l') (e' : D.VerticalIso l' l'')
    (α : D.Cell p q l r) : D.changeLeft (e ≪≫ e') α = D.changeLeft e' (D.changeLeft e α) :=
  D.prependLeft_comp e'.inv e.inv α

@[simp]
theorem changeRight_trans (e : D.VerticalIso r r') (e' : D.VerticalIso r' r'')
    (α : D.Cell p q l r) : D.changeRight (e ≪≫ e') α = D.changeRight e' (D.changeRight e α) :=
  D.appendRight_comp e.hom e'.hom α

@[simp]
theorem changeLeft_symm_changeLeft (e : D.VerticalIso l l') (α : D.Cell p q l r) :
    D.changeLeft e.symm (D.changeLeft e α) = α :=
  D.transpose.changeTop_symm_changeTop e α

@[simp]
theorem changeLeft_changeLeft_symm (e : D.VerticalIso l l') (α : D.Cell p q l' r) :
    D.changeLeft e (D.changeLeft e.symm α) = α :=
  D.transpose.changeTop_changeTop_symm e α

@[simp]
theorem changeRight_symm_changeRight (e : D.VerticalIso r r') (α : D.Cell p q l r) :
    D.changeRight e.symm (D.changeRight e α) = α :=
  D.transpose.changeBottom_symm_changeBottom e α

@[simp]
theorem changeRight_changeRight_symm (e : D.VerticalIso r r') (α : D.Cell p q l r') :
    D.changeRight e (D.changeRight e.symm α) = α :=
  D.transpose.changeBottom_changeBottom_symm e α

/-- Changing the top boundary along the globular isomorphism induced by an equality of edges
transports the cell along that equality. -/
@[simp]
theorem changeTop_eqToIso (h : (⟨p⟩ : D.HorizontalGlobular a b) = ⟨p'⟩) (α : D.Cell p q l r) :
    D.changeTop (eqToIso h) α = α.cast (congrArg HorizontalGlobular.edge h) rfl rfl rfl := by
  rw [changeTop_eq_prependTop, eqToIso.inv, prependTop_eqToHom]

/-- Changing the bottom boundary along the globular isomorphism induced by an equality of edges
transports the cell along that equality. -/
@[simp]
theorem changeBottom_eqToIso (h : (⟨q⟩ : D.HorizontalGlobular c d) = ⟨q'⟩)
    (α : D.Cell p q l r) :
    D.changeBottom (eqToIso h) α = α.cast rfl (congrArg HorizontalGlobular.edge h) rfl rfl :=
  D.appendBottom_eqToHom h α

/-- Changing the top boundary commutes with equality transport of the other boundaries. -/
@[simp]
theorem changeTop_cast (e : D.HorizontalIso p p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : D.Cell p q l r) :
    D.changeTop e (α.cast rfl hq hl hr) = (D.changeTop e α).cast rfl hq hl hr :=
  D.prependTop_cast e.inv hq hl hr α

/-- Changing the bottom boundary commutes with equality transport of the other boundaries. -/
@[simp]
theorem changeBottom_cast (e : D.HorizontalIso q q') (hp : p = p') (hl : l = l') (hr : r = r')
    (α : D.Cell p q l r) :
    D.changeBottom e (α.cast hp rfl hl hr) = (D.changeBottom e α).cast hp rfl hl hr :=
  D.appendBottom_cast e.hom hp hl hr α

/-- Changing the left boundary commutes with equality transport of the other boundaries. -/
@[simp]
theorem changeLeft_cast (e : D.VerticalIso l l') (hp : p = p') (hq : q = q') (hr : r = r')
    (α : D.Cell p q l r) :
    D.changeLeft e (α.cast hp hq rfl hr) = (D.changeLeft e α).cast hp hq rfl hr :=
  D.prependLeft_cast e.inv hp hq hr α

/-- Changing the right boundary commutes with equality transport of the other boundaries. -/
@[simp]
theorem changeRight_cast (e : D.VerticalIso r r') (hp : p = p') (hq : q = q') (hl : l = l')
    (α : D.Cell p q l r) :
    D.changeRight e (α.cast hp hq hl rfl) = (D.changeRight e α).cast hp hq hl rfl :=
  D.appendRight_cast e.hom hp hq hl α

/-- Changing the left boundary along the globular isomorphism induced by an equality of edges
transports the cell along that equality. -/
@[simp]
theorem changeLeft_eqToIso (h : (⟨l⟩ : D.VerticalGlobular a c) = ⟨l'⟩) (α : D.Cell p q l r) :
    D.changeLeft (eqToIso h) α = α.cast rfl rfl (congrArg HorizontalGlobular.edge h) rfl := by
  rw [changeLeft_eq_prependLeft, eqToIso.inv, prependLeft_eqToHom]

/-- Changing the right boundary along the globular isomorphism induced by an equality of edges
transports the cell along that equality. -/
@[simp]
theorem changeRight_eqToIso (h : (⟨r⟩ : D.VerticalGlobular b d) = ⟨r'⟩) (α : D.Cell p q l r) :
    D.changeRight (eqToIso h) α = α.cast rfl rfl rfl (congrArg HorizontalGlobular.edge h) :=
  D.appendRight_eqToHom h α

/-- Changing the top boundary of a vertical pasting changes the top boundary of its upper
cell. -/
theorem changeTop_vComp {x y : O} {s : Edge H x y} {n : Edge V c x} {t : Edge V d y}
    (e : D.HorizontalIso p p') (α : D.Cell p q l r) (β : D.Cell q s n t) :
    D.changeTop e (D.vComp α β) = D.vComp (D.changeTop e α) β :=
  D.prependTop_vComp e.inv α β

/-- Changing the bottom boundary of a vertical pasting changes the bottom boundary of its lower
cell. -/
theorem changeBottom_vComp {x y : O} {s s' : Edge H x y} {n : Edge V c x} {t : Edge V d y}
    (e : D.HorizontalIso s s') (α : D.Cell p q l r) (β : D.Cell q s n t) :
    D.changeBottom e (D.vComp α β) = D.vComp α (D.changeBottom e β) :=
  D.appendBottom_vComp e.hom α β

/-- Changing the left boundary of a horizontal pasting changes the left boundary of its left
cell. -/
theorem changeLeft_hComp {x y : O} {s : Edge H b x} {t : Edge H d y} {n : Edge V x y}
    (e : D.VerticalIso l l') (α : D.Cell p q l r) (β : D.Cell s t r n) :
    D.changeLeft e (D.hComp α β) = D.hComp (D.changeLeft e α) β :=
  D.prependLeft_hComp e.inv α β

/-- Changing the right boundary of a horizontal pasting changes the right boundary of its right
cell. -/
theorem changeRight_hComp {x y : O} {s : Edge H b x} {t : Edge H d y} {n n' : Edge V x y}
    (e : D.VerticalIso n n') (α : D.Cell p q l r) (β : D.Cell s t r n) :
    D.changeRight e (D.hComp α β) = D.hComp α (D.changeRight e β) :=
  D.appendRight_hComp e.hom α β

/-- Pasting an invertible globular cell `e` on top of a cell whose top boundary was changed along
`e` recovers the original cell, up to the unit law on the vertical boundaries. This is
`changeTop_symm_changeTop` written as a pasting. -/
theorem vComp_hom_cell_changeTop {x y : O} {s : Edge H x y} {n : Edge V c x} {t : Edge V d y}
    (e : D.HorizontalIso q q') (β : D.Cell q s n t) :
    D.vComp e.hom.cell (D.changeTop e β) =
      β.cast rfl rfl (Category.id_comp (self := V) n).symm
        (Category.id_comp (self := V) t).symm := by
  have h := D.changeTop_def e.symm (D.changeTop e β)
  rw [changeTop_symm_changeTop, Iso.symm_inv, eq_comm, Cell.cast_eq_iff] at h
  exact h

/-- Pasting an invertible vertical globular cell `e` to the left of a cell whose left boundary
was changed along `e` recovers the original cell, up to the unit law on the horizontal
boundaries. -/
theorem hComp_hom_cell_changeLeft {x y : O} {s : Edge H b x} {t : Edge H d y} {n : Edge V x y}
    (e : D.VerticalIso r r') (β : D.Cell s t r n) :
    D.hComp e.hom.cell (D.changeLeft e β) =
      β.cast (Category.id_comp (self := H) s).symm (Category.id_comp (self := H) t).symm rfl
        rfl :=
  (D.transpose.vComp_hom_cell_changeTop e β).trans
    (DoubleCategoryStruct.transpose_cast D.toDoubleCategoryStruct _ _ _ _ _)

/-- Changing both horizontal boundaries of a vertical identity along the same isomorphism
produces the identity on the new boundary. -/
@[simp]
theorem changeBottom_changeTop_vId {a b : O} {p p' : Edge H a b}
    (e : D.HorizontalIso p p') :
    D.changeBottom e (D.changeTop e (D.vId p)) = D.vId p' := by
  have h := congrArg HorizontalGlobular.Hom.cell e.inv_hom_id
  simpa only [changeTop_def, changeBottom_def, HorizontalGlobular.comp_cell,
    HorizontalGlobular.id_cell, vComp_cast_top, vComp_vId, Cell.cast_cast] using h

/-- Changing both vertical boundaries of a horizontal identity along the same isomorphism
produces the identity on the new boundary. -/
@[simp]
theorem changeRight_changeLeft_hId {a b : O} {l l' : Edge V a b}
    (e : D.VerticalIso l l') :
    D.changeRight e (D.changeLeft e (D.hId l)) = D.hId l' :=
  D.transpose.changeBottom_changeTop_vId e

/-- Changing the edge shared by two vertically pasted cells along the same invertible globular
cell, at the bottom of the upper cell and at the top of the lower cell, does not change their
vertical pasting. -/
@[simp]
theorem vComp_changeBottom_changeTop {x y : O} {s : Edge H x y} {n : Edge V c x}
    {t : Edge V d y} (e : D.HorizontalIso q q') (α : D.Cell p q l r) (β : D.Cell q s n t) :
    D.vComp (D.changeBottom e α) (D.changeTop e β) = D.vComp α β := by
  rw [changeBottom_eq_appendBottom, vComp_appendBottom_eq_vComp_prependTop,
    changeTop_eq_prependTop, ← prependTop_comp, Iso.hom_inv_id, prependTop_id]

/-- Changing the edge shared by two horizontally pasted cells along the same invertible globular
cell, on the right of the left cell and on the left of the right cell, does not change their
horizontal pasting. -/
@[simp]
theorem hComp_changeRight_changeLeft {x y : O} {s : Edge H b x} {t : Edge H d y}
    {n : Edge V x y} (e : D.VerticalIso r r') (α : D.Cell p q l r) (β : D.Cell s t r n) :
    D.hComp (D.changeRight e α) (D.changeLeft e β) = D.hComp α β :=
  D.transpose.vComp_changeBottom_changeTop e α β

/-- Changing the top and the bottom boundary of a cell commute. -/
theorem changeBottom_changeTop (e : D.HorizontalIso p p') (e' : D.HorizontalIso q q')
    (α : D.Cell p q l r) :
    D.changeBottom e' (D.changeTop e α) = D.changeTop e (D.changeBottom e' α) :=
  D.appendBottom_prependTop e.inv e'.hom α

/-- Changing the left and the right boundary of a cell commute. -/
theorem changeRight_changeLeft (e : D.VerticalIso l l') (e' : D.VerticalIso r r')
    (α : D.Cell p q l r) :
    D.changeRight e' (D.changeLeft e α) = D.changeLeft e (D.changeRight e' α) :=
  D.appendRight_prependLeft e.inv e'.hom α

/-- Changing the top and the left boundary of a cell commute. -/
theorem changeLeft_changeTop (e : D.HorizontalIso p p') (e' : D.VerticalIso l l')
    (α : D.Cell p q l r) :
    D.changeLeft e' (D.changeTop e α) = D.changeTop e (D.changeLeft e' α) :=
  D.prependLeft_prependTop e.inv e'.inv α

/-- Changing the top and the right boundary of a cell commute. -/
theorem changeRight_changeTop (e : D.HorizontalIso p p') (e' : D.VerticalIso r r')
    (α : D.Cell p q l r) :
    D.changeRight e' (D.changeTop e α) = D.changeTop e (D.changeRight e' α) :=
  D.appendRight_prependTop e.inv e'.hom α

/-- Changing the bottom and the right boundary of a cell commute. -/
theorem changeRight_changeBottom (e : D.HorizontalIso q q') (e' : D.VerticalIso r r')
    (α : D.Cell p q l r) :
    D.changeRight e' (D.changeBottom e α) = D.changeBottom e (D.changeRight e' α) :=
  D.appendRight_appendBottom e.hom e'.hom α

/-- Changing the bottom and the left boundary of a cell commute. -/
theorem changeLeft_changeBottom (e : D.HorizontalIso q q') (e' : D.VerticalIso l l')
    (α : D.Cell p q l r) :
    D.changeLeft e' (D.changeBottom e α) = D.changeBottom e (D.changeLeft e' α) :=
  D.prependLeft_appendBottom e.hom e'.inv α

end BoundaryChange

end StrictDoubleCategory

end TauCeti

namespace TauCeti.StrictDoubleFunctor

open CategoryTheory TauCeti.StrictDoubleCategory TauCeti.DoubleCategoryStruct

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁} {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

/-- A strict double functor acts on horizontal globular hom-categories. Vertical identity
boundaries are identified using preservation of vertical identities. -/
-- Exposure lets the boundary types of mapped cells compute.
@[expose]
def horizontalGlobularFunctor (F : StrictDoubleFunctor D₁ D₂) (a b : O₁) :
    D₁.HorizontalGlobular a b ⥤ D₂.HorizontalGlobular (F.obj a) (F.obj b) where
  obj p := ⟨F.hMap p.edge⟩
  map α := ⟨(F.map α.cell).cast rfl rfl (F.vMap_id a) (F.vMap_id b)⟩
  map_id p := by
    ext
    simp
  map_comp α β := by
    ext
    simp [HorizontalGlobular.comp_cell]

/-- The horizontal globular functor acts on objects by mapping the underlying horizontal edge. -/
@[simp]
theorem horizontalGlobularFunctor_obj (F : StrictDoubleFunctor D₁ D₂) (a b : O₁)
    (p : D₁.HorizontalGlobular a b) :
    (F.horizontalGlobularFunctor a b).obj p = ⟨F.hMap p.edge⟩ :=
  (rfl)

theorem horizontalGlobularFunctor_obj_edge (F : StrictDoubleFunctor D₁ D₂) (a b : O₁)
    (p : D₁.HorizontalGlobular a b) :
    ((F.horizontalGlobularFunctor a b).obj p).edge = F.hMap p.edge :=
  (rfl)

@[simp]
theorem horizontalGlobularFunctor_map_cell (F : StrictDoubleFunctor D₁ D₂) {a b : O₁}
    {p q : D₁.HorizontalGlobular a b} (α : p ⟶ q) :
    ((F.horizontalGlobularFunctor a b).map α).cell =
      (F.map α.cell).cast rfl rfl (F.vMap_id a) (F.vMap_id b) :=
  (rfl)

/-- If a strict double functor sends the underlying cell of a horizontal globular isomorphism
`e₁` to a boundary cast of `e₂`, then `horizontalGlobularFunctor.mapIso` identifies `e₁` with
`e₂` conjugated by the corresponding horizontal equality isomorphisms. -/
theorem horizontalGlobularFunctor_mapIso_eq_of_map_hom_cell (F : StrictDoubleFunctor D₁ D₂)
    {a b : O₁} {p₁ q₁ : Edge H₁ a b} {p₂ q₂ : Edge H₂ (F.obj a) (F.obj b)}
    (hp : F.hMap p₁ = p₂) (hq : F.hMap q₁ = q₂)
    (e₁ : D₁.HorizontalIso p₁ q₁) (e₂ : D₂.HorizontalIso p₂ q₂)
    (h : F.map e₁.hom.cell =
      e₂.hom.cell.cast hp.symm hq.symm (F.vMap_id a).symm (F.vMap_id b).symm) :
    (F.horizontalGlobularFunctor a b).mapIso e₁ =
      eqToIso (HorizontalGlobular.ext hp) ≪≫ e₂ ≪≫ eqToIso (HorizontalGlobular.ext hq).symm := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  rw [Functor.mapIso_hom, horizontalGlobularFunctor_map_cell, h, Cell.cast_cast]
  dsimp only [horizontalGlobularFunctor]
  simp only [Iso.trans_hom, eqToIso.hom, HorizontalGlobular.eqToHom_comp_eqToHom_cell]

/-- A strict double functor preserves composition of horizontal globular cells, allowing
independently specified target cells with equal horizontal boundaries. -/
theorem map_horizontalGlobular_comp_cell_heq (F : StrictDoubleFunctor D₁ D₂) {a b : O₁}
    {p q r : D₁.HorizontalGlobular a b} (α : p ⟶ q) (β : q ⟶ r)
    {p' q' r' : D₂.HorizontalGlobular (F.obj a) (F.obj b)} (α' : p' ⟶ q') (β' : q' ⟶ r')
    (hp : F.hMap p.edge = p'.edge) (hq : F.hMap q.edge = q'.edge)
    (hr : F.hMap r.edge = r'.edge) (hα : F.map α.cell ≍ α'.cell) (hβ : F.map β.cell ≍ β'.cell) :
    F.map (α ≫ β).cell ≍ (α' ≫ β').cell := by
  simp only [HorizontalGlobular.comp_cell]
  simp only [map_cast, map_vComp]
  grind [Cell.cast_heq, F.vMap_id]

/-- Equality morphisms are preserved after identifying their source and target boundaries. -/
theorem map_horizontalGlobular_eqToHom_cell_heq (F : StrictDoubleFunctor D₁ D₂) {a b : O₁}
    {p q : D₁.HorizontalGlobular a b} {p' q' : D₂.HorizontalGlobular (F.obj a) (F.obj b)}
    (h : p = q) (h' : p' = q') (hp : F.hMap p.edge = p'.edge) :
    F.map (eqToHom h).cell ≍ (eqToHom h').cell := by
  cases h
  cases h'
  simp only [HorizontalGlobular.eqToHom_cell, map_cast, map_vId]
  have hid := congr_arg_heq (fun r ↦ D₂.vId r) hp
  grind [Cell.cast_heq]

/-- A strict double functor preserves left whiskering of horizontal globular cells.
The boundary equalities identify the target edge and the target globular cell. -/
theorem map_hWhiskerLeft_cell_heq (F : StrictDoubleFunctor D₁ D₂) {a b c : O₁}
    (p : Edge H₁ a b) {q r : D₁.HorizontalGlobular b c} (α : q ⟶ r)
    {p' : Edge H₂ (F.obj a) (F.obj b)}
    {q' r' : D₂.HorizontalGlobular (F.obj b) (F.obj c)} (β : q' ⟶ r')
    (hp : F.hMap p = p') (hq : F.hMap q.edge = q'.edge)
    (hr : F.hMap r.edge = r'.edge) (hα : F.map α.cell ≍ β.cell) :
    F.map ((D₁.hWhiskerLeft p).map α).cell ≍ ((D₂.hWhiskerLeft p').map β).cell := by
  simp only [hWhiskerLeft_map_cell, hWhiskerLeft_obj]
  simp only [map_hComp, map_vId]
  grind [Cell.cast_heq, F.vMap_id, F.hMap_comp]

/-- A strict double functor preserves right whiskering of horizontal globular cells.
The boundary equalities allow the target edge and cell to be given independently, and the
heterogeneous cell equality absorbs the transports of the vertical identity boundaries. -/
theorem map_hWhiskerRight_cell_heq (F : StrictDoubleFunctor D₁ D₂) {a b c : O₁}
    (r : Edge H₁ b c) {p q : D₁.HorizontalGlobular a b} (α : p ⟶ q)
    {r' : Edge H₂ (F.obj b) (F.obj c)}
    {p' q' : D₂.HorizontalGlobular (F.obj a) (F.obj b)} (β : p' ⟶ q')
    (hr : F.hMap r = r') (hp : F.hMap p.edge = p'.edge)
    (hq : F.hMap q.edge = q'.edge) (hα : F.map α.cell ≍ β.cell) :
    F.map ((D₁.hWhiskerRight r).map α).cell ≍ ((D₂.hWhiskerRight r').map β).cell := by
  simp only [hWhiskerRight_map_cell, hWhiskerRight_obj]
  simp only [map_hComp, map_vId]
  grind [Cell.cast_heq, F.vMap_id, F.hMap_comp]

/-- The identity double functor acts identically on each globular hom-category. -/
@[simp]
theorem id_horizontalGlobularFunctor (a b : O₁) :
    (StrictDoubleFunctor.id D₁).horizontalGlobularFunctor a b =
      𝟭 (D₁.HorizontalGlobular a b) :=
  (rfl)

/-- The action on globular hom-categories preserves composition of double functors. -/
@[simp]
theorem comp_horizontalGlobularFunctor {O₃ : Type u₃} {H₃ : Category.{h₃} O₃}
    {V₃ : Category.{v₃} O₃} {D₃ : StrictDoubleCategory.{s₃} O₃ H₃ V₃}
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₃) (a b : O₁) :
    (F.comp G).horizontalGlobularFunctor a b =
      F.horizontalGlobularFunctor a b ⋙ G.horizontalGlobularFunctor (F.obj a) (F.obj b) := by
  -- Compute the object maps before applying dependent functor extensionality.
  dsimp only [horizontalGlobularFunctor, StrictDoubleFunctor.comp]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro p
    rfl
  · intro p q α
    apply HorizontalGlobular.hom_ext
    simp

end TauCeti.StrictDoubleFunctor
