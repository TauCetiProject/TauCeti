/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
public import TauCeti.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.CommSq

/-!
# The category of loose arrows of a pseudo double category

Given a pseudo double category `D`, the loose arrows and cells between them form a category
`TauCeti.LooseArrow D` (often written `D₁`), equipped with source, target, unit, and loose
composition functors and natural isomorphisms for the unitors and associator whose components
lie over identities in `D`.

## Main declarations

* `TauCeti.LooseArrow` and `TauCeti.LooseArrow.Hom`: the category of loose arrows of `D`, whose
  morphisms are cells `(left, right, cell)` composed via `vcomp`, with heterogeneous equality
  and `eqToHom` transport lemmas (`Hom.hext`, `Hom.comp_cell_heq`, `Hom.vcomp_heq_of_comp_eq`,
  `Hom.vcomp_eq_iff_comp_eq`, `Hom.comp_comp_cell_heq`).
* `TauCeti.PseudoDoubleCategory.src`, `TauCeti.PseudoDoubleCategory.tgt`,
  `TauCeti.PseudoDoubleCategory.srcTgt`, and `TauCeti.PseudoDoubleCategory.unit`: the source,
  target, source–target, and loose-unit functors, satisfying strict functorial equations such as
  `unit D ⋙ src D = 𝟭 D` and `unit D ⋙ tgt D = 𝟭 D`.
* `TauCeti.LooseArrow.isIso_iff` and `TauCeti.LooseArrow.isIso_mk_id_id_iff`: a morphism in
  `LooseArrow D` is an isomorphism iff both tight frames are isomorphisms and its cell is
  invertible (`IsIsoCell`).
* `TauCeti.LooseArrow.ComposablePair`, `TauCeti.LooseArrow.ComposableTriple`,
  `TauCeti.PseudoDoubleCategory.hcompFunctor`, `TauCeti.PseudoDoubleCategory.leftUnitorNatIso`,
  `TauCeti.PseudoDoubleCategory.rightUnitorNatIso`, and
  `TauCeti.PseudoDoubleCategory.associatorNatIso`: composable pairs and triples of loose arrows,
  the loose composition functor, and the unitor and associator natural isomorphisms whose
  components lie over identities in `D`.
* `TauCeti.LooseArrow.isHomLift_src_iff`, `TauCeti.LooseArrow.isHomLift_tgt_iff`,
  `TauCeti.LooseArrow.isHomLift_srcTgt_iff`, and `TauCeti.LooseArrow.isHomLift_srcTgt_iff_heq`:
  `Functor.IsHomLift` characterizations for `src`, `tgt`, and `srcTgt`.
* `TauCeti.LooseArrow.homLiftEquivCell`: the bijection between `srcTgt`-lifts of `(f, g)` and
  cells framed by `(f, g)`.
* `TauCeti.LooseArrow.fiberEquivLooseHom`: the equivalence between
  `Functor.Fiber (srcTgt D) (a, b)` and `LooseHom a b`, whose functors `fiberToLooseHom` and
  `looseHomToFiber` carry `Functor.IsEquivalence` instances.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 2.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### The category of loose arrows -/

/-- An object of the category of loose arrows of a pseudo double category `D`: a source object,
a target object, and a loose arrow between them. -/
structure LooseArrow (D : Type u) [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D] where
  /-- The source object of the loose arrow. -/
  src : D
  /-- The target object of the loose arrow. -/
  tgt : D
  /-- The underlying loose arrow. -/
  loose : Loose src tgt

namespace LooseArrow

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- Two objects of `LooseArrow D` are equal when their endpoints are equal and their loose
arrows are heterogeneously equal. -/
theorem ext' {X Y : LooseArrow.{u, v, w, x} D} (hs : X.src = Y.src) (ht : X.tgt = Y.tgt)
    (hm : X.loose ≍ Y.loose) : X = Y := by
  cases X; cases Y; cases hs; cases ht; cases hm; rfl

/-- Two loose arrows are equal when their endpoints agree and their loose arrows agree after
endpoint transport. -/
@[ext (iff := false)]
theorem ext {X Y : LooseArrow.{u, v, w, x} D} (hs : X.src = Y.src) (ht : X.tgt = Y.tgt)
    (hm : X.loose.cast hs ht = Y.loose) : X = Y :=
  ext' hs ht ((Loose.cast_eq_iff_heq _ _ hs ht).mp hm)

/-- A morphism in `LooseArrow D`: a pair of tight frames together with a cell between the
underlying loose arrows. -/
structure Hom (X Y : LooseArrow.{u, v, w, x} D) where
  /-- The left tight frame. -/
  left : X.src ⟶ Y.src
  /-- The right tight frame. -/
  right : X.tgt ⟶ Y.tgt
  /-- The underlying cell. -/
  cell : Cell X.loose Y.loose left right

/-- Morphisms of loose arrows are equal when their tight frames are equal and their cells are
heterogeneously equal. -/
theorem Hom.ext' {X Y : LooseArrow.{u, v, w, x} D} {φ ψ : Hom X Y} (hl : φ.left = ψ.left)
    (hr : φ.right = ψ.right) (hc : HEq φ.cell ψ.cell) : φ = ψ := by
  cases φ; cases ψ; cases hl; cases hr; cases hc; rfl

/-- Morphisms of loose arrows are equal when their tight frames are equal and their cells agree
after frame transport. -/
@[ext (iff := false)]
theorem Hom.ext {X Y : LooseArrow.{u, v, w, x} D} {φ ψ : Hom X Y} (hl : φ.left = ψ.left)
    (hr : φ.right = ψ.right) (hc : φ.cell.cast hl hr = ψ.cell) : φ = ψ :=
  Hom.ext' hl hr ((Cell.cast_eq_iff_heq φ.cell ψ.cell hl hr).mp hc)

/-- Morphisms `φ : Hom X Y` and `ψ : Hom X' Y'` of loose arrows are heterogeneously equal when
their source and target loose arrows are equal (`X = X'` and `Y = Y'`) and their left tight
frames, right tight frames, and underlying cells are heterogeneously equal. -/
theorem Hom.hext {X X' Y Y' : LooseArrow.{u, v, w, x} D} (hX : X = X') (hY : Y = Y')
    {φ : Hom X Y} {ψ : Hom X' Y'} (hl : φ.left ≍ ψ.left) (hr : φ.right ≍ ψ.right)
    (hc : φ.cell ≍ ψ.cell) : φ ≍ ψ := by
  subst hX hY
  exact heq_of_eq (Hom.ext' (eq_of_heq hl) (eq_of_heq hr) hc)

/-- Heterogeneously equal morphisms `φ : Hom X Y` and `ψ : Hom X' Y'` of loose arrows over equal
source and target loose arrows (`X = X'` and `Y = Y'`) have heterogeneously equal underlying
cells. -/
theorem Hom.cell_heq_of_heq {X X' Y Y' : LooseArrow.{u, v, w, x} D} (hX : X = X') (hY : Y = Y')
    {φ : Hom X Y} {ψ : Hom X' Y'} (h : φ ≍ ψ) : φ.cell ≍ ψ.cell := by
  subst hX hY
  cases eq_of_heq h
  rfl

end Struct

section Category

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The category of loose arrows of a pseudo double category, with morphisms composed by tight
composition of cells. -/
instance category : Category.{max v x} (LooseArrow.{u, v, w, x} D) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.src, 𝟙 X.tgt, cellId X.loose⟩
  comp φ ψ := ⟨φ.left ≫ ψ.left, φ.right ≫ ψ.right, vcomp φ.cell ψ.cell rfl rfl⟩
  id_comp φ := Hom.ext (Category.id_comp _) (Category.id_comp _) <| by
    rw [PseudoDoubleCategory.cast_vcomp]
    exact PseudoDoubleCategory.id_vcomp φ.cell
  comp_id φ := Hom.ext (Category.comp_id _) (Category.comp_id _) <| by
    rw [PseudoDoubleCategory.cast_vcomp]
    exact PseudoDoubleCategory.vcomp_id φ.cell
  assoc φ ψ χ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) <| by
    rw [PseudoDoubleCategory.cast_vcomp]
    exact PseudoDoubleCategory.vcomp_assoc φ.cell ψ.cell χ.cell _ _ _ _ _ _ _ _

/-- Morphisms in `LooseArrow D` are equal when their tight frames are equal and their cells agree
after frame transport. -/
@[ext (iff := false)]
theorem hom_ext {X Y : LooseArrow.{u, v, w, x} D} {φ ψ : X ⟶ Y} (hl : φ.left = ψ.left)
    (hr : φ.right = ψ.right) (hc : φ.cell.cast hl hr = ψ.cell) : φ = ψ :=
  Hom.ext hl hr hc

@[simp]
theorem id_left (X : LooseArrow.{u, v, w, x} D) : (𝟙 X : X ⟶ X).left = 𝟙 X.src := (rfl)

@[simp]
theorem id_right (X : LooseArrow.{u, v, w, x} D) : (𝟙 X : X ⟶ X).right = 𝟙 X.tgt := (rfl)

@[simp]
theorem id_cell (X : LooseArrow.{u, v, w, x} D) : (𝟙 X : X ⟶ X).cell = cellId X.loose := (rfl)

@[simp]
theorem comp_left {X Y Z : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).left = φ.left ≫ ψ.left := (rfl)

@[simp]
theorem comp_right {X Y Z : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).right = φ.right ≫ ψ.right := (rfl)

@[simp]
theorem comp_cell {X Y Z : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).cell = vcomp φ.cell ψ.cell rfl rfl := (rfl)

/-- The left vertical component of `eqToHom h` in `LooseArrow D` is `eqToHom` of the
equality on `src`. -/
@[simp]
theorem eqToHom_left {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {X Y : LooseArrow D} (h : X = Y) :
    (eqToHom h).left = eqToHom (congrArg LooseArrow.src h) := by
  subst h; rfl

/-- The right vertical component of `eqToHom h` in `LooseArrow D` is `eqToHom` of the
equality on `tgt`. -/
@[simp]
theorem eqToHom_right {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {X Y : LooseArrow D} (h : X = Y) :
    (eqToHom h).right = eqToHom (congrArg LooseArrow.tgt h) := by
  subst h; rfl

/-- Precomposing by equality transport preserves the underlying cell up to
heterogeneous equality. -/
theorem eqToHom_cell_vcomp_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {X Y Z : LooseArrow D} (h : X = Y) (φ : Y ⟶ Z) :
    (eqToHom h ≫ φ).cell ≍ φ.cell := by
  subst h; rw [eqToHom_refl, Category.id_comp]

/-- The underlying cell of a composite `φ ≫ ψ` in `LooseArrow D` is heterogeneously equal to
the vertical composite of any cells heterogeneously equal to `φ.cell` and `ψ.cell` over matching
tight frames. -/
theorem Hom.comp_cell_heq {X Y Z : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    {f₁ : X.src ⟶ Y.src} {g₁ : X.tgt ⟶ Y.tgt} {f₂ : Y.src ⟶ Z.src} {g₂ : Y.tgt ⟶ Z.tgt}
    {c : Cell X.loose Y.loose f₁ g₁} {d : Cell Y.loose Z.loose f₂ g₂}
    (hf₁ : φ.left = f₁) (hg₁ : φ.right = g₁) (hc : φ.cell ≍ c)
    (hf₂ : ψ.left = f₂) (hg₂ : ψ.right = g₂) (hd : ψ.cell ≍ d)
    {f : X.src ⟶ Z.src} {g : X.tgt ⟶ Z.tgt} (hf : f₁ ≫ f₂ = f) (hg : g₁ ≫ g₂ = g) :
    (φ ≫ ψ).cell ≍ vcomp c d hf hg := by
  rw [comp_cell]
  exact PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl hf₁ hg₁ hf₂ hg₂ hc hd rfl rfl hf hg

/-- Equal composites of two morphisms in `LooseArrow D` yield heterogeneously equal vertical
composites of any cells heterogeneously equal to their underlying cells. -/
theorem Hom.vcomp_heq_of_comp_eq {X Y Z W : LooseArrow.{u, v, w, x} D}
    {φ₁ : X ⟶ Y} {ψ₁ : Y ⟶ Z} {φ₂ : X ⟶ W} {ψ₂ : W ⟶ Z} (h : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂)
    {f₁ : X.src ⟶ Y.src} {g₁ : X.tgt ⟶ Y.tgt} {f₁' : Y.src ⟶ Z.src} {g₁' : Y.tgt ⟶ Z.tgt}
    {f₂ : X.src ⟶ W.src} {g₂ : X.tgt ⟶ W.tgt} {f₂' : W.src ⟶ Z.src} {g₂' : W.tgt ⟶ Z.tgt}
    {c₁ : Cell X.loose Y.loose f₁ g₁} (hf₁ : φ₁.left = f₁) (hg₁ : φ₁.right = g₁)
    (hc₁ : φ₁.cell ≍ c₁)
    {d₁ : Cell Y.loose Z.loose f₁' g₁'} (hf₁' : ψ₁.left = f₁') (hg₁' : ψ₁.right = g₁')
    (hd₁ : ψ₁.cell ≍ d₁)
    {c₂ : Cell X.loose W.loose f₂ g₂} (hf₂ : φ₂.left = f₂) (hg₂ : φ₂.right = g₂)
    (hc₂ : φ₂.cell ≍ c₂)
    {d₂ : Cell W.loose Z.loose f₂' g₂'} (hf₂' : ψ₂.left = f₂') (hg₂' : ψ₂.right = g₂')
    (hd₂ : ψ₂.cell ≍ d₂)
    {fL fR : X.src ⟶ Z.src} {gL gR : X.tgt ⟶ Z.tgt}
    (hfL : f₁ ≫ f₁' = fL) (hgL : g₁ ≫ g₁' = gL)
    (hfR : f₂ ≫ f₂' = fR) (hgR : g₂ ≫ g₂' = gR) :
    vcomp c₁ d₁ hfL hgL ≍ vcomp c₂ d₂ hfR hgR :=
  (Hom.comp_cell_heq φ₁ ψ₁ hf₁ hg₁ hc₁ hf₁' hg₁' hd₁ hfL hgL).symm.trans
    ((congr_arg_heq Hom.cell h).trans
      (Hom.comp_cell_heq φ₂ ψ₂ hf₂ hg₂ hc₂ hf₂' hg₂' hd₂ hfR hgR))

/-- A vertical composition equation between a globular-then-cell composite and a
cell-then-globular composite holds iff the corresponding composites of morphisms in
`LooseArrow D` are equal. -/
theorem Hom.vcomp_eq_iff_comp_eq {a b c d : D}
    {m p : Loose a b} {n n' : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α₁ : Globular m p) (α₂ : Cell p n' f g)
    (β₁ : Cell m n f g) (β₂ : Globular n n') :
    vcomp α₁ α₂ (Category.id_comp f) (Category.id_comp g) =
        vcomp β₁ β₂ (Category.comp_id f) (Category.comp_id g) ↔
      (show (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n'⟩ from
        (show (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a, b, p⟩ from ⟨𝟙 a, 𝟙 b, α₁⟩) ≫
          (show (⟨a, b, p⟩ : LooseArrow D) ⟶ ⟨c, d, n'⟩ from ⟨f, g, α₂⟩)) =
        ((show (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩ from ⟨f, g, β₁⟩) ≫
          (show (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨c, d, n'⟩ from ⟨𝟙 c, 𝟙 d, β₂⟩)) := by
  constructor
  · intro h
    refine Hom.ext' ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Category.id_comp _)
      (Category.id_comp _)).trans ((heq_of_eq h).trans (PseudoDoubleCategory.vcomp_heq_vcomp
        _ _ (Category.comp_id _) (Category.comp_id _) rfl rfl))
  · intro h
    have hc := congr_arg_heq (fun φ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n'⟩ => φ.cell) h
    exact eq_of_heq ((PseudoDoubleCategory.vcomp_heq_vcomp _ _ (Category.id_comp _)
      (Category.id_comp _) rfl rfl).trans (hc.trans (PseudoDoubleCategory.vcomp_heq_vcomp
        _ _ rfl rfl (Category.comp_id _) (Category.comp_id _))))

/-- The underlying cell of a threefold composite in `LooseArrow D` with identity tight frames is
heterogeneously equal to the globular composite of the corresponding globular cells. -/
theorem Hom.comp_comp_cell_heq {a b : D} {m₁ m₂ m₃ m₄ : Loose a b}
    (c₁ : Globular m₁ m₂) (c₂ : Globular m₂ m₃) (c₃ : Globular m₃ m₄)
    (φ : (⟨a, b, m₁⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨a, b, m₂⟩)
    (ψ : (⟨a, b, m₂⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨a, b, m₃⟩)
    (χ : (⟨a, b, m₃⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨a, b, m₄⟩)
    (hc₁ : φ.cell ≍ c₁) (hc₂ : ψ.cell ≍ c₂) (hc₃ : χ.cell ≍ c₃)
    (hφL : φ.left = 𝟙 a) (hφR : φ.right = 𝟙 b)
    (hψL : ψ.left = 𝟙 a) (hψR : ψ.right = 𝟙 b)
    (hχL : χ.left = 𝟙 a) (hχR : χ.right = 𝟙 b) :
    (φ ≫ ψ ≫ χ).cell ≍ Globular.comp c₁ (Globular.comp c₂ c₃) := by
  have h23 : (ψ ≫ χ).cell ≍ Globular.comp c₂ c₃ := by
    rw [Globular.comp_def]
    exact Hom.comp_cell_heq ψ χ hψL hψR hc₂ hχL hχR hc₃ (Category.id_comp _) (Category.id_comp _)
  rw [Globular.comp_def]
  exact Hom.comp_cell_heq φ (ψ ≫ χ) hφL hφR hc₁
    (by rw [comp_left, hψL, hχL, Category.id_comp])
    (by rw [comp_right, hψR, hχR, Category.id_comp])
    h23 (Category.id_comp _) (Category.id_comp _)

end Category

end LooseArrow

/-! ### Source, target, and unit functors -/

namespace PseudoDoubleCategory

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The source functor `LooseArrow D ⥤ D`. -/
@[expose]
def src : LooseArrow.{u, v, w, x} D ⥤ D where
  obj X := X.src
  map φ := φ.left

/-- The target functor `LooseArrow D ⥤ D`. -/
@[expose]
def tgt : LooseArrow.{u, v, w, x} D ⥤ D where
  obj X := X.tgt
  map φ := φ.right

/-- The source–target functor `LooseArrow D ⥤ D × D`. -/
@[expose]
def srcTgt : LooseArrow.{u, v, w, x} D ⥤ D × D where
  obj X := (X.src, X.tgt)
  map φ := (φ.left, φ.right)

/-- The loose-unit functor `D ⥤ LooseArrow D` sending an object to its loose identity and a
tight arrow to its unit cell. -/
@[expose]
def unit : D ⥤ LooseArrow.{u, v, w, x} D where
  obj a := ⟨a, a, looseId a⟩
  map f := ⟨f, f, unitCell f⟩
  map_id a := LooseArrow.Hom.ext rfl rfl (by simp)
  map_comp f g := LooseArrow.Hom.ext rfl rfl (by simp)

@[simp]
theorem src_obj (X : LooseArrow.{u, v, w, x} D) : (src D).obj X = X.src := (rfl)

@[simp]
theorem src_map {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) : (src D).map φ = φ.left := (rfl)

@[simp]
theorem tgt_obj (X : LooseArrow.{u, v, w, x} D) : (tgt D).obj X = X.tgt := (rfl)

@[simp]
theorem tgt_map {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) : (tgt D).map φ = φ.right := (rfl)

@[simp]
theorem srcTgt_obj (X : LooseArrow.{u, v, w, x} D) :
    (srcTgt D).obj X = (X.src, X.tgt) := (rfl)

@[simp]
theorem srcTgt_map {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) :
    (srcTgt D).map φ = (φ.left, φ.right) := (rfl)

@[simp]
theorem unit_obj (a : D) : (unit D).obj a = ⟨a, a, looseId a⟩ := (rfl)

@[simp]
theorem unit_map {a b : D} (f : a ⟶ b) : (unit D).map f = ⟨f, f, unitCell f⟩ := (rfl)

theorem srcTgt_comp_fst :
    srcTgt.{u, v, w, x} D ⋙ CategoryTheory.Prod.fst D D = src.{u, v, w, x} D := rfl

theorem srcTgt_comp_snd :
    srcTgt.{u, v, w, x} D ⋙ CategoryTheory.Prod.snd D D = tgt.{u, v, w, x} D := rfl

theorem unit_comp_src : unit.{u, v, w, x} D ⋙ src.{u, v, w, x} D = 𝟭 D := rfl

theorem unit_comp_tgt : unit.{u, v, w, x} D ⋙ tgt.{u, v, w, x} D = 𝟭 D := rfl

theorem unit_comp_srcTgt : unit.{u, v, w, x} D ⋙ srcTgt.{u, v, w, x} D = Functor.diag D := rfl

end PseudoDoubleCategory

/-! ### Characterization of isomorphisms in `LooseArrow D` -/

section Iso

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- An invertible cell induces an isomorphism in `LooseArrow D`. -/
def CellIso.toLooseArrowIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ≅ ⟨c, d, n⟩ where
  hom := ⟨e₁.hom, e₂.hom, α.hom⟩
  inv := ⟨e₁.inv, e₂.inv, α.inv⟩
  hom_inv_id := LooseArrow.Hom.ext e₁.hom_inv_id e₂.hom_inv_id <| by
    rw [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp]
    exact α.hom_inv_id
  inv_hom_id := LooseArrow.Hom.ext e₁.inv_hom_id e₂.inv_hom_id <| by
    rw [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp]
    exact α.inv_hom_id

@[simp]
theorem CellIso.toLooseArrowIso_hom {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    α.toLooseArrowIso.hom = ⟨e₁.hom, e₂.hom, α.hom⟩ := (rfl)

@[simp]
theorem CellIso.toLooseArrowIso_inv {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    α.toLooseArrowIso.inv = ⟨e₁.inv, e₂.inv, α.inv⟩ := (rfl)

theorem CellIso.toLooseArrowIso_hom_left {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    α.toLooseArrowIso.hom.left = e₁.hom := (rfl)

theorem CellIso.toLooseArrowIso_hom_right {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    α.toLooseArrowIso.hom.right = e₂.hom := (rfl)

theorem CellIso.toLooseArrowIso_inv_left {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    α.toLooseArrowIso.inv.left = e₁.inv := (rfl)

theorem CellIso.toLooseArrowIso_inv_right {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) :
    α.toLooseArrowIso.inv.right = e₂.inv := (rfl)

namespace LooseArrow

/-- Equal morphisms have equal cells after transporting their tight frames. -/
theorem cell_cast_eq_of_eq {X Y : LooseArrow.{u, v, w, x} D} {φ ψ : X ⟶ Y} (h : φ = ψ) :
    φ.cell.cast (congrArg Hom.left h) (congrArg Hom.right h) = ψ.cell := by
  subst h
  exact Cell.cast_rfl _

/-- An equation of composites of loose-arrow morphisms is equivalent to the equation of
underlying cells with the specified composite frames. -/
theorem mk_comp_mk_eq_mk_iff {X Y Z : LooseArrow.{u, v, w, x} D}
    {f : X.src ⟶ Y.src} {g : X.tgt ⟶ Y.tgt} {f' : Y.src ⟶ Z.src} {g' : Y.tgt ⟶ Z.tgt}
    {h : X.src ⟶ Z.src} {k : X.tgt ⟶ Z.tgt}
    {α : Cell X.loose Y.loose f g} {β : Cell Y.loose Z.loose f' g'}
    {θ : Cell X.loose Z.loose h k} (hf : f ≫ f' = h) (hg : g ≫ g' = k) :
    ((⟨f, g, α⟩ : X ⟶ Y) ≫ ⟨f', g', β⟩ : X ⟶ Z) = ⟨h, k, θ⟩ ↔
      vcomp α β hf hg = θ := by
  constructor
  · intro heq
    simpa only [comp_cell, PseudoDoubleCategory.cast_vcomp] using cell_cast_eq_of_eq heq
  · intro heq
    exact Hom.ext hf hg (by simpa only [comp_cell, PseudoDoubleCategory.cast_vcomp] using heq)

/-- A composite equal to the identity has identity underlying cell, after frame transport. -/
theorem vcomp_cell_eq_id_of_comp_eq_id {X Y : LooseArrow.{u, v, w, x} D}
    (φ : X ⟶ Y) (ψ : Y ⟶ X) (h : φ ≫ ψ = 𝟙 X) :
    vcomp φ.cell ψ.cell (congrArg Hom.left h) (congrArg Hom.right h) = cellId X.loose := by
  simpa only [comp_cell, PseudoDoubleCategory.cast_vcomp, id_cell] using cell_cast_eq_of_eq h

/-- An isomorphism in `LooseArrow D` yields an invertible cell between the underlying loose
arrows. -/
def isoToCellIso {X Y : LooseArrow.{u, v, w, x} D} (e : X ≅ Y) :
    CellIso X.loose Y.loose ((PseudoDoubleCategory.src D).mapIso e)
      ((PseudoDoubleCategory.tgt D).mapIso e) where
  hom := e.hom.cell
  inv := e.inv.cell
  hom_inv_id := vcomp_cell_eq_id_of_comp_eq_id e.hom e.inv e.hom_inv_id
  inv_hom_id := vcomp_cell_eq_id_of_comp_eq_id e.inv e.hom e.inv_hom_id

@[simp]
theorem isoToCellIso_hom {X Y : LooseArrow.{u, v, w, x} D} (e : X ≅ Y) :
    (isoToCellIso e).hom = e.hom.cell := (rfl)

@[simp]
theorem isoToCellIso_inv {X Y : LooseArrow.{u, v, w, x} D} (e : X ≅ Y) :
    (isoToCellIso e).inv = e.inv.cell := (rfl)

instance isIso_left {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) [IsIso φ] :
    IsIso φ.left :=
  (PseudoDoubleCategory.src D).map_isIso φ

instance isIso_right {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) [IsIso φ] :
    IsIso φ.right :=
  (PseudoDoubleCategory.tgt D).map_isIso φ

instance isIsoCell_cell {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) [IsIso φ] :
    IsIsoCell φ.cell :=
  (isoToCellIso (asIso φ)).isIsoCell

/-- A morphism in `LooseArrow D` with invertible tight frames and invertible cell is an
isomorphism. -/
theorem isIso_of_isIsoCell {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y)
    [IsIso φ.left] [IsIso φ.right] [IsIsoCell φ.cell] : IsIso φ := by
  refine ⟨⟨⟨inv φ.left, inv φ.right, invCell φ.cell⟩, ?_, ?_⟩⟩
  · exact Hom.ext (IsIso.hom_inv_id _) (IsIso.hom_inv_id _) <| by
      rw [comp_cell, PseudoDoubleCategory.cast_vcomp]
      exact vcomp_invCell φ.cell
  · exact Hom.ext (IsIso.inv_hom_id _) (IsIso.inv_hom_id _) <| by
      rw [comp_cell, PseudoDoubleCategory.cast_vcomp]
      exact invCell_vcomp φ.cell

/-- A morphism in `LooseArrow D` is an isomorphism iff both tight frames are isomorphisms and its
cell is invertible. -/
theorem isIso_iff {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) :
    IsIso φ ↔ ∃ (_ : IsIso φ.left) (_ : IsIso φ.right), IsIsoCell φ.cell :=
  ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
    fun ⟨_, _, _⟩ => isIso_of_isIsoCell φ⟩

/-- A globular cell bundled as a morphism in `LooseArrow D` with identity tight frames is an
isomorphism iff the cell is invertible. -/
@[simp]
theorem isIso_mk_id_id_iff {a b : D} {m n : Loose a b} (γ : Globular m n) :
    IsIso (X := (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D)) (Y := ⟨a, b, n⟩)
      (Hom.mk (𝟙 a) (𝟙 b) γ) ↔ IsIsoCell γ := by
  rw [isIso_iff]
  exact ⟨fun ⟨_, _, h⟩ => h,
    fun h => ⟨inferInstanceAs (IsIso (𝟙 a)), inferInstanceAs (IsIso (𝟙 b)), h⟩⟩

@[simp]
theorem inv_left {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) [IsIso φ] :
    (inv φ).left = inv φ.left :=
  (PseudoDoubleCategory.src D).map_inv φ

@[simp]
theorem inv_right {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) [IsIso φ] :
    (inv φ).right = inv φ.right :=
  (PseudoDoubleCategory.tgt D).map_inv φ

@[simp]
theorem inv_cell_cast {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) [IsIso φ] :
    (inv φ).cell.cast (inv_left φ) (inv_right φ) = invCell φ.cell := by
  refine (invCell_eq_of_vcomp_eq_id φ.cell _ ?_).symm
  simpa only [PseudoDoubleCategory.vcomp_cast_right] using
    vcomp_cell_eq_id_of_comp_eq_id φ (inv φ) (IsIso.hom_inv_id φ)

end LooseArrow

/-- Vertical pasting of two commuting squares of cells commutes. -/
theorem PseudoDoubleCategory.vcomp_vcomp_eq_vcomp_vcomp
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : D}
    {m₁ : Loose a₁ b₁} {n₁ : Loose c₁ d₁}
    {m₂ : Loose a₂ b₂} {n₂ : Loose c₂ d₂}
    {m₃ : Loose a₃ b₃} {n₃ : Loose c₃ d₃}
    {u₁ : a₁ ⟶ c₁} {v₁ : b₁ ⟶ d₁} {u₂ : a₂ ⟶ c₂} {v₂ : b₂ ⟶ d₂} {u₃ : a₃ ⟶ c₃} {v₃ : b₃ ⟶ d₃}
    {f₁ : a₁ ⟶ a₂} {f₂ : b₁ ⟶ b₂} {f₁' : a₂ ⟶ a₃} {f₂' : b₂ ⟶ b₃}
    {g₁ : c₁ ⟶ c₂} {g₂ : d₁ ⟶ d₂} {g₁' : c₂ ⟶ c₃} {g₂' : d₂ ⟶ d₃}
    {f₁₂ : a₁ ⟶ a₃} {f₂₂ : b₁ ⟶ b₃} {g₁₂ : c₁ ⟶ c₃} {g₂₂ : d₁ ⟶ d₃}
    {h₁L : a₁ ⟶ c₂} {h₁R : b₁ ⟶ d₂} {h₂L : a₂ ⟶ c₃} {h₂R : b₂ ⟶ d₃}
    {hL : a₁ ⟶ c₃} {hR : b₁ ⟶ d₃}
    {X : Cell m₁ n₁ u₁ v₁} {Y : Cell m₂ n₂ u₂ v₂} {Z : Cell m₃ n₃ u₃ v₃}
    {φ : Cell m₁ m₂ f₁ f₂} {φ' : Cell m₂ m₃ f₁' f₂'}
    {ψ : Cell n₁ n₂ g₁ g₂} {ψ' : Cell n₂ n₃ g₁' g₂'}
    {hu₁ : u₁ ≫ g₁ = h₁L} {hv₁ : v₁ ≫ g₂ = h₁R}
    {hf₁ : f₁ ≫ u₂ = h₁L} {hg₁ : f₂ ≫ v₂ = h₁R}
    {hu₂ : u₂ ≫ g₁' = h₂L} {hv₂ : v₂ ≫ g₂' = h₂R}
    {hf₂ : f₁' ≫ u₃ = h₂L} {hg₂ : f₂' ≫ v₃ = h₂R}
    {hgl : g₁ ≫ g₁' = g₁₂} {hgr : g₂ ≫ g₂' = g₂₂}
    {hfl : f₁ ≫ f₁' = f₁₂} {hfr : f₂ ≫ f₂' = f₂₂}
    {hL₁ : u₁ ≫ g₁₂ = hL} {hR₁ : v₁ ≫ g₂₂ = hR}
    {hL₂ : f₁₂ ≫ u₃ = hL} {hR₂ : f₂₂ ≫ v₃ = hR}
    (h₁ : vcomp X ψ hu₁ hv₁ = vcomp φ Y hf₁ hg₁)
    (h₂ : vcomp Y ψ' hu₂ hv₂ = vcomp φ' Z hf₂ hg₂) :
    vcomp X (vcomp ψ ψ' hgl hgr) hL₁ hR₁ = vcomp (vcomp φ φ' hfl hfr) Z hL₂ hR₂ := by
  let X' : (⟨a₁, b₁, m₁⟩ : LooseArrow D) ⟶ ⟨c₁, d₁, n₁⟩ := ⟨u₁, v₁, X⟩
  let Y' : (⟨a₂, b₂, m₂⟩ : LooseArrow D) ⟶ ⟨c₂, d₂, n₂⟩ := ⟨u₂, v₂, Y⟩
  let Z' : (⟨a₃, b₃, m₃⟩ : LooseArrow D) ⟶ ⟨c₃, d₃, n₃⟩ := ⟨u₃, v₃, Z⟩
  let φ₁ : (⟨a₁, b₁, m₁⟩ : LooseArrow D) ⟶ ⟨a₂, b₂, m₂⟩ := ⟨f₁, f₂, φ⟩
  let φ₂ : (⟨a₂, b₂, m₂⟩ : LooseArrow D) ⟶ ⟨a₃, b₃, m₃⟩ := ⟨f₁', f₂', φ'⟩
  let ψ₁ : (⟨c₁, d₁, n₁⟩ : LooseArrow D) ⟶ ⟨c₂, d₂, n₂⟩ := ⟨g₁, g₂, ψ⟩
  let ψ₂ : (⟨c₂, d₂, n₂⟩ : LooseArrow D) ⟶ ⟨c₃, d₃, n₃⟩ := ⟨g₁', g₂', ψ'⟩
  have sq₁ : CommSq X' φ₁ ψ₁ Y' :=
    ⟨((LooseArrow.mk_comp_mk_eq_mk_iff hu₁ hv₁).2 h₁).trans
      ((LooseArrow.mk_comp_mk_eq_mk_iff hf₁ hg₁).2 rfl).symm⟩
  have sq₂ : CommSq Y' φ₂ ψ₂ Z' :=
    ⟨((LooseArrow.mk_comp_mk_eq_mk_iff hu₂ hv₂).2 h₂).trans
      ((LooseArrow.mk_comp_mk_eq_mk_iff hf₂ hg₂).2 rfl).symm⟩
  have hcomp := (sq₁.vert_comp sq₂).w
  have hψ : ψ₁ ≫ ψ₂ = ⟨g₁₂, g₂₂, vcomp ψ ψ' hgl hgr⟩ :=
    (LooseArrow.mk_comp_mk_eq_mk_iff hgl hgr).2 rfl
  have hφ : φ₁ ≫ φ₂ = ⟨f₁₂, f₂₂, vcomp φ φ' hfl hfr⟩ :=
    (LooseArrow.mk_comp_mk_eq_mk_iff hfl hfr).2 rfl
  rw [hψ, hφ] at hcomp
  exact (LooseArrow.mk_comp_mk_eq_mk_iff hL₁ hR₁).1
    (hcomp.trans ((LooseArrow.mk_comp_mk_eq_mk_iff hL₂ hR₂).2 rfl))

end Iso

/-! ### Composable pairs, triples, loose composition, and coherence natural isomorphisms -/

namespace LooseArrow

section Composable

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A composable pair of loose arrows from `left` through `mid` to `right`, defined
without equality constraints on endpoints. -/
structure ComposablePair where
  /-- The left object. -/
  left : D
  /-- The middle object. -/
  mid : D
  /-- The right object. -/
  right : D
  /-- The first loose arrow. -/
  fstLoose : Loose left mid
  /-- The second loose arrow. -/
  sndLoose : Loose mid right

variable {D}

/-- A morphism of composable pairs of loose arrows: three tight frames and two matching cells. -/
structure ComposablePair.Hom (X Y : ComposablePair.{u, v, w, x} D) where
  /-- The left tight frame. -/
  left : X.left ⟶ Y.left
  /-- The middle tight frame. -/
  mid : X.mid ⟶ Y.mid
  /-- The right tight frame. -/
  right : X.right ⟶ Y.right
  /-- The cell between the first loose arrows. -/
  fstCell : Cell X.fstLoose Y.fstLoose left mid
  /-- The cell between the second loose arrows. -/
  sndCell : Cell X.sndLoose Y.sndLoose mid right

/-- Morphisms of composable pairs are equal when their tight frames are equal and their cells
are heterogeneously equal. -/
theorem ComposablePair.Hom.ext' {X Y : ComposablePair.{u, v, w, x} D} {φ ψ : ComposablePair.Hom X Y}
    (hl : φ.left = ψ.left) (hm : φ.mid = ψ.mid) (hr : φ.right = ψ.right)
    (hf : HEq φ.fstCell ψ.fstCell) (hs : HEq φ.sndCell ψ.sndCell) : φ = ψ := by
  cases φ; cases ψ; cases hl; cases hm; cases hr; cases hf; cases hs; rfl

/-- Morphisms of composable pairs are equal when their tight frames are equal and their cells
agree after frame transport. -/
@[ext (iff := false)]
theorem ComposablePair.Hom.ext {X Y : ComposablePair.{u, v, w, x} D} {φ ψ : ComposablePair.Hom X Y}
    (hl : φ.left = ψ.left) (hm : φ.mid = ψ.mid) (hr : φ.right = ψ.right)
    (hf : φ.fstCell.cast hl hm = ψ.fstCell) (hs : φ.sndCell.cast hm hr = ψ.sndCell) :
    φ = ψ :=
  ComposablePair.Hom.ext' hl hm hr
    ((Cell.cast_eq_iff_heq φ.fstCell ψ.fstCell hl hm).mp hf)
    ((Cell.cast_eq_iff_heq φ.sndCell ψ.sndCell hm hr).mp hs)

end Composable

section ComposableCategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The category of composable pairs of loose arrows. -/
instance ComposablePair.category : Category.{max v x} (ComposablePair.{u, v, w, x} D) where
  Hom X Y := ComposablePair.Hom X Y
  id X := ⟨𝟙 X.left, 𝟙 X.mid, 𝟙 X.right, cellId X.fstLoose, cellId X.sndLoose⟩
  comp φ ψ := ⟨φ.left ≫ ψ.left, φ.mid ≫ ψ.mid, φ.right ≫ ψ.right,
    vcomp φ.fstCell ψ.fstCell rfl rfl, vcomp φ.sndCell ψ.sndCell rfl rfl⟩
  id_comp φ := ComposablePair.Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.id_vcomp _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.id_vcomp _)
  comp_id φ := ComposablePair.Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.vcomp_id _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.vcomp_id _)
  assoc φ ψ χ := ComposablePair.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (Category.assoc _ _ _)
    (by rw [PseudoDoubleCategory.cast_vcomp]
        exact PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _)
    (by rw [PseudoDoubleCategory.cast_vcomp]
        exact PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _)

/-- Morphisms in `ComposablePair D` are equal when their tight frames are equal and their cells
agree after frame transport. -/
@[ext (iff := false)]
theorem ComposablePair.hom_ext {X Y : ComposablePair.{u, v, w, x} D} {φ ψ : X ⟶ Y}
    (hl : φ.left = ψ.left) (hm : φ.mid = ψ.mid) (hr : φ.right = ψ.right)
    (hf : φ.fstCell.cast hl hm = ψ.fstCell) (hs : φ.sndCell.cast hm hr = ψ.sndCell) :
    φ = ψ :=
  ComposablePair.Hom.ext hl hm hr hf hs

@[simp]
theorem ComposablePair.id_left (X : ComposablePair.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).left = 𝟙 X.left := (rfl)

@[simp]
theorem ComposablePair.id_mid (X : ComposablePair.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).mid = 𝟙 X.mid := (rfl)

@[simp]
theorem ComposablePair.id_right (X : ComposablePair.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).right = 𝟙 X.right := (rfl)

@[simp]
theorem ComposablePair.id_fstCell (X : ComposablePair.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).fstCell = cellId X.fstLoose := (rfl)

@[simp]
theorem ComposablePair.id_sndCell (X : ComposablePair.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).sndCell = cellId X.sndLoose := (rfl)

@[simp]
theorem ComposablePair.comp_left {X Y Z : ComposablePair.{u, v, w, x} D} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).left = φ.left ≫ ψ.left := (rfl)

@[simp]
theorem ComposablePair.comp_mid {X Y Z : ComposablePair.{u, v, w, x} D} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).mid = φ.mid ≫ ψ.mid := (rfl)

@[simp]
theorem ComposablePair.comp_right {X Y Z : ComposablePair.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).right = φ.right ≫ ψ.right := (rfl)

@[simp]
theorem ComposablePair.comp_fstCell {X Y Z : ComposablePair.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).fstCell = vcomp φ.fstCell ψ.fstCell rfl rfl := (rfl)

@[simp]
theorem ComposablePair.comp_sndCell {X Y Z : ComposablePair.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).sndCell = vcomp φ.sndCell ψ.sndCell rfl rfl := (rfl)

variable (D)

/-- First projection from composable pairs of loose arrows to `LooseArrow D`. -/
@[expose]
def ComposablePair.fst : ComposablePair.{u, v, w, x} D ⥤ LooseArrow.{u, v, w, x} D where
  obj X := ⟨X.left, X.mid, X.fstLoose⟩
  map φ := ⟨φ.left, φ.mid, φ.fstCell⟩

/-- Second projection from composable pairs of loose arrows to `LooseArrow D`. -/
@[expose]
def ComposablePair.snd : ComposablePair.{u, v, w, x} D ⥤ LooseArrow.{u, v, w, x} D where
  obj X := ⟨X.mid, X.right, X.sndLoose⟩
  map φ := ⟨φ.mid, φ.right, φ.sndCell⟩

@[simp]
theorem ComposablePair.fst_obj (X : ComposablePair.{u, v, w, x} D) :
    (ComposablePair.fst D).obj X = ⟨X.left, X.mid, X.fstLoose⟩ := (rfl)

@[simp]
theorem ComposablePair.fst_map {X Y : ComposablePair.{u, v, w, x} D} (φ : X ⟶ Y) :
    (ComposablePair.fst D).map φ = ⟨φ.left, φ.mid, φ.fstCell⟩ := (rfl)

@[simp]
theorem ComposablePair.snd_obj (X : ComposablePair.{u, v, w, x} D) :
    (ComposablePair.snd D).obj X = ⟨X.mid, X.right, X.sndLoose⟩ := (rfl)

@[simp]
theorem ComposablePair.snd_map {X Y : ComposablePair.{u, v, w, x} D} (φ : X ⟶ Y) :
    (ComposablePair.snd D).map φ = ⟨φ.mid, φ.right, φ.sndCell⟩ := (rfl)

theorem ComposablePair.fst_comp_tgt_eq_snd_comp_src :
    ComposablePair.fst.{u, v, w, x} D ⋙ PseudoDoubleCategory.tgt D =
      ComposablePair.snd.{u, v, w, x} D ⋙ PseudoDoubleCategory.src D := rfl

/-- Two morphisms of `LooseArrow.ComposablePair D` over equal objects are heterogeneously equal
when their components are heterogeneously equal. -/
theorem ComposablePair.Hom.hext {X X' Y Y' : ComposablePair.{u, v, w, x} D}
    {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (hX : X = X') (hY : Y = Y')
    (hl : φ.left ≍ ψ.left) (hm : φ.mid ≍ ψ.mid) (hr : φ.right ≍ ψ.right)
    (hf : φ.fstCell ≍ ψ.fstCell) (hs : φ.sndCell ≍ ψ.sndCell) :
    φ ≍ ψ := by
  cases hX; cases hY
  exact heq_of_eq (ComposablePair.Hom.ext'
    (eq_of_heq hl) (eq_of_heq hm) (eq_of_heq hr) hf hs)

end ComposableCategory

section Triple

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A composable triple of loose arrows across `obj₀`, `obj₁`, `obj₂`, and `obj₃`. -/
structure ComposableTriple where
  /-- The zeroth object. -/
  obj₀ : D
  /-- The first object. -/
  obj₁ : D
  /-- The second object. -/
  obj₂ : D
  /-- The third object. -/
  obj₃ : D
  /-- The first loose arrow. -/
  fstLoose : Loose obj₀ obj₁
  /-- The second loose arrow. -/
  sndLoose : Loose obj₁ obj₂
  /-- The third loose arrow. -/
  thdLoose : Loose obj₂ obj₃

variable {D}

/-- A morphism of composable triples of loose arrows. -/
structure ComposableTriple.Hom (X Y : ComposableTriple.{u, v, w, x} D) where
  /-- The zeroth tight frame. -/
  f₀ : X.obj₀ ⟶ Y.obj₀
  /-- The first tight frame. -/
  f₁ : X.obj₁ ⟶ Y.obj₁
  /-- The second tight frame. -/
  f₂ : X.obj₂ ⟶ Y.obj₂
  /-- The third tight frame. -/
  f₃ : X.obj₃ ⟶ Y.obj₃
  /-- The cell between the first loose arrows. -/
  fstCell : Cell X.fstLoose Y.fstLoose f₀ f₁
  /-- The cell between the second loose arrows. -/
  sndCell : Cell X.sndLoose Y.sndLoose f₁ f₂
  /-- The cell between the third loose arrows. -/
  thdCell : Cell X.thdLoose Y.thdLoose f₂ f₃

/-- Morphisms of composable triples are equal when their tight frames are equal and their cells
are heterogeneously equal. -/
theorem ComposableTriple.Hom.ext' {X Y : ComposableTriple.{u, v, w, x} D}
    {φ ψ : ComposableTriple.Hom X Y} (h₀ : φ.f₀ = ψ.f₀) (h₁ : φ.f₁ = ψ.f₁)
    (h₂ : φ.f₂ = ψ.f₂) (h₃ : φ.f₃ = ψ.f₃) (hf : HEq φ.fstCell ψ.fstCell)
    (hs : HEq φ.sndCell ψ.sndCell) (ht : HEq φ.thdCell ψ.thdCell) : φ = ψ := by
  cases φ; cases ψ; cases h₀; cases h₁; cases h₂; cases h₃
  cases hf; cases hs; cases ht; rfl

/-- Morphisms of composable triples are equal when their tight frames are equal and their cells
agree after frame transport. -/
@[ext (iff := false)]
theorem ComposableTriple.Hom.ext {X Y : ComposableTriple.{u, v, w, x} D}
    {φ ψ : ComposableTriple.Hom X Y} (h₀ : φ.f₀ = ψ.f₀) (h₁ : φ.f₁ = ψ.f₁)
    (h₂ : φ.f₂ = ψ.f₂) (h₃ : φ.f₃ = ψ.f₃) (hf : φ.fstCell.cast h₀ h₁ = ψ.fstCell)
    (hs : φ.sndCell.cast h₁ h₂ = ψ.sndCell) (ht : φ.thdCell.cast h₂ h₃ = ψ.thdCell) : φ = ψ :=
  ComposableTriple.Hom.ext' h₀ h₁ h₂ h₃
    ((Cell.cast_eq_iff_heq φ.fstCell ψ.fstCell h₀ h₁).mp hf)
    ((Cell.cast_eq_iff_heq φ.sndCell ψ.sndCell h₁ h₂).mp hs)
    ((Cell.cast_eq_iff_heq φ.thdCell ψ.thdCell h₂ h₃).mp ht)

end Triple

section TripleCategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The category of composable triples of loose arrows. -/
instance ComposableTriple.category : Category.{max v x} (ComposableTriple.{u, v, w, x} D) where
  Hom X Y := ComposableTriple.Hom X Y
  id X := ⟨𝟙 X.obj₀, 𝟙 X.obj₁, 𝟙 X.obj₂, 𝟙 X.obj₃,
    cellId X.fstLoose, cellId X.sndLoose, cellId X.thdLoose⟩
  comp φ ψ := ⟨φ.f₀ ≫ ψ.f₀, φ.f₁ ≫ ψ.f₁, φ.f₂ ≫ ψ.f₂, φ.f₃ ≫ ψ.f₃,
    vcomp φ.fstCell ψ.fstCell rfl rfl, vcomp φ.sndCell ψ.sndCell rfl rfl,
    vcomp φ.thdCell ψ.thdCell rfl rfl⟩
  id_comp φ := ComposableTriple.Hom.ext (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (Category.id_comp _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.id_vcomp _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.id_vcomp _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.id_vcomp _)
  comp_id φ := ComposableTriple.Hom.ext (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.vcomp_id _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.vcomp_id _)
    (by rw [PseudoDoubleCategory.cast_vcomp]; exact PseudoDoubleCategory.vcomp_id _)
  assoc φ ψ χ := ComposableTriple.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (Category.assoc _ _ _) (Category.assoc _ _ _)
    (by rw [PseudoDoubleCategory.cast_vcomp]
        exact PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _)
    (by rw [PseudoDoubleCategory.cast_vcomp]
        exact PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _)
    (by rw [PseudoDoubleCategory.cast_vcomp]
        exact PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _)

/-- Morphisms in `ComposableTriple D` are equal when their tight frames are equal and their cells
agree after frame transport. -/
@[ext (iff := false)]
theorem ComposableTriple.hom_ext {X Y : ComposableTriple.{u, v, w, x} D}
    {φ ψ : X ⟶ Y} (h₀ : φ.f₀ = ψ.f₀) (h₁ : φ.f₁ = ψ.f₁)
    (h₂ : φ.f₂ = ψ.f₂) (h₃ : φ.f₃ = ψ.f₃) (hf : φ.fstCell.cast h₀ h₁ = ψ.fstCell)
    (hs : φ.sndCell.cast h₁ h₂ = ψ.sndCell) (ht : φ.thdCell.cast h₂ h₃ = ψ.thdCell) : φ = ψ :=
  ComposableTriple.Hom.ext h₀ h₁ h₂ h₃ hf hs ht

@[simp]
theorem ComposableTriple.id_f₀ (X : ComposableTriple.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).f₀ = 𝟙 X.obj₀ := (rfl)

@[simp]
theorem ComposableTriple.id_f₁ (X : ComposableTriple.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).f₁ = 𝟙 X.obj₁ := (rfl)

@[simp]
theorem ComposableTriple.id_f₂ (X : ComposableTriple.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).f₂ = 𝟙 X.obj₂ := (rfl)

@[simp]
theorem ComposableTriple.id_f₃ (X : ComposableTriple.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).f₃ = 𝟙 X.obj₃ := (rfl)

@[simp]
theorem ComposableTriple.id_fstCell (X : ComposableTriple.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).fstCell = cellId X.fstLoose := (rfl)

@[simp]
theorem ComposableTriple.id_sndCell (X : ComposableTriple.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).sndCell = cellId X.sndLoose := (rfl)

@[simp]
theorem ComposableTriple.id_thdCell (X : ComposableTriple.{u, v, w, x} D) :
    (𝟙 X : X ⟶ X).thdCell = cellId X.thdLoose := (rfl)

@[simp]
theorem ComposableTriple.comp_f₀ {X Y Z : ComposableTriple.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).f₀ = φ.f₀ ≫ ψ.f₀ := (rfl)

@[simp]
theorem ComposableTriple.comp_f₁ {X Y Z : ComposableTriple.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).f₁ = φ.f₁ ≫ ψ.f₁ := (rfl)

@[simp]
theorem ComposableTriple.comp_f₂ {X Y Z : ComposableTriple.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).f₂ = φ.f₂ ≫ ψ.f₂ := (rfl)

@[simp]
theorem ComposableTriple.comp_f₃ {X Y Z : ComposableTriple.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).f₃ = φ.f₃ ≫ ψ.f₃ := (rfl)

@[simp]
theorem ComposableTriple.comp_fstCell {X Y Z : ComposableTriple.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).fstCell = vcomp φ.fstCell ψ.fstCell rfl rfl := (rfl)

@[simp]
theorem ComposableTriple.comp_sndCell {X Y Z : ComposableTriple.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).sndCell = vcomp φ.sndCell ψ.sndCell rfl rfl := (rfl)

@[simp]
theorem ComposableTriple.comp_thdCell {X Y Z : ComposableTriple.{u, v, w, x} D} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : (φ ≫ ψ).thdCell = vcomp φ.thdCell ψ.thdCell rfl rfl := (rfl)

end TripleCategory

end LooseArrow

namespace PseudoDoubleCategory

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The loose composition functor `ComposablePair D ⥤ LooseArrow D`. -/
@[expose]
def hcompFunctor : LooseArrow.ComposablePair.{u, v, w, x} D ⥤ LooseArrow.{u, v, w, x} D where
  obj X := ⟨X.left, X.right, X.fstLoose ⊙ X.sndLoose⟩
  map φ := ⟨φ.left, φ.right, hcomp φ.fstCell φ.sndCell⟩
  map_id X := LooseArrow.Hom.ext rfl rfl (by simp)
  map_comp φ ψ := LooseArrow.Hom.ext rfl rfl (by simp)

@[simp]
theorem hcompFunctor_obj (X : LooseArrow.ComposablePair.{u, v, w, x} D) :
    (hcompFunctor D).obj X = ⟨X.left, X.right, X.fstLoose ⊙ X.sndLoose⟩ := (rfl)

@[simp]
theorem hcompFunctor_map {X Y : LooseArrow.ComposablePair.{u, v, w, x} D} (φ : X ⟶ Y) :
    (hcompFunctor D).map φ = ⟨φ.left, φ.right, hcomp φ.fstCell φ.sndCell⟩ := (rfl)

theorem hcompFunctor_comp_src :
    hcompFunctor.{u, v, w, x} D ⋙ src.{u, v, w, x} D =
      LooseArrow.ComposablePair.fst D ⋙ src.{u, v, w, x} D := rfl

theorem hcompFunctor_comp_tgt :
    hcompFunctor.{u, v, w, x} D ⋙ tgt.{u, v, w, x} D =
      LooseArrow.ComposablePair.snd D ⋙ tgt.{u, v, w, x} D := rfl

/-- The functor embedding `m : Loose a b` into the composable pair `(U_a, m)`. -/
@[expose]
def leftUnitorPair : LooseArrow.{u, v, w, x} D ⥤ LooseArrow.ComposablePair.{u, v, w, x} D where
  obj X := ⟨X.src, X.src, X.tgt, looseId X.src, X.loose⟩
  map φ := ⟨φ.left, φ.left, φ.right, unitCell φ.left, φ.cell⟩
  map_id X := LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl
    (by dsimp only [CategoryStruct.id, CategoryStruct.comp]; simp)
    (by dsimp only [CategoryStruct.id, CategoryStruct.comp]; simp)
  map_comp φ ψ := LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl
    (by dsimp only [CategoryStruct.id, CategoryStruct.comp]; simp)
    (by dsimp only [CategoryStruct.id, CategoryStruct.comp]; simp)

/-- The functor embedding `m : Loose a b` into the composable pair `(m, U_b)`. -/
@[expose]
def rightUnitorPair : LooseArrow.{u, v, w, x} D ⥤ LooseArrow.ComposablePair.{u, v, w, x} D where
  obj X := ⟨X.src, X.tgt, X.tgt, X.loose, looseId X.tgt⟩
  map φ := ⟨φ.left, φ.right, φ.right, φ.cell, unitCell φ.right⟩
  map_id X := LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl
    (by dsimp only [CategoryStruct.id, CategoryStruct.comp]; simp)
    (by dsimp only [CategoryStruct.id, CategoryStruct.comp]; simp)
  map_comp φ ψ := LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl
    (by dsimp only [CategoryStruct.id, CategoryStruct.comp]; simp)
    (by dsimp only [CategoryStruct.id, CategoryStruct.comp]; simp)

/-- The functor associating a composable triple `(m, n, p)` to `(m ⊙ n, p)`. -/
@[expose]
def pairLeft :
    LooseArrow.ComposableTriple.{u, v, w, x} D ⥤ LooseArrow.ComposablePair.{u, v, w, x} D where
  obj X := ⟨X.obj₀, X.obj₂, X.obj₃, X.fstLoose ⊙ X.sndLoose, X.thdLoose⟩
  map φ := ⟨φ.f₀, φ.f₂, φ.f₃, hcomp φ.fstCell φ.sndCell, φ.thdCell⟩
  map_id X := LooseArrow.ComposablePair.Hom.ext rfl rfl rfl
    (by simp [LooseArrow.ComposableTriple.id_fstCell, LooseArrow.ComposableTriple.id_sndCell])
    (by simp [LooseArrow.ComposableTriple.id_thdCell])
  map_comp φ ψ := LooseArrow.ComposablePair.Hom.ext rfl rfl rfl
    (by simp [LooseArrow.ComposableTriple.comp_fstCell, LooseArrow.ComposableTriple.comp_sndCell])
    (by simp [LooseArrow.ComposableTriple.comp_thdCell])

/-- The functor associating a composable triple `(m, n, p)` to `(m, n ⊙ p)`. -/
@[expose]
def pairRight :
    LooseArrow.ComposableTriple.{u, v, w, x} D ⥤ LooseArrow.ComposablePair.{u, v, w, x} D where
  obj X := ⟨X.obj₀, X.obj₁, X.obj₃, X.fstLoose, X.sndLoose ⊙ X.thdLoose⟩
  map φ := ⟨φ.f₀, φ.f₁, φ.f₃, φ.fstCell, hcomp φ.sndCell φ.thdCell⟩
  map_id X := LooseArrow.ComposablePair.Hom.ext rfl rfl rfl
    (by simp [LooseArrow.ComposableTriple.id_fstCell])
    (by simp [LooseArrow.ComposableTriple.id_sndCell, LooseArrow.ComposableTriple.id_thdCell])
  map_comp φ ψ := LooseArrow.ComposablePair.Hom.ext rfl rfl rfl
    (by simp [LooseArrow.ComposableTriple.comp_fstCell])
    (by simp [LooseArrow.ComposableTriple.comp_sndCell, LooseArrow.ComposableTriple.comp_thdCell])

@[simp]
theorem leftUnitorPair_obj (X : LooseArrow.{u, v, w, x} D) :
    (leftUnitorPair D).obj X = ⟨X.src, X.src, X.tgt, looseId X.src, X.loose⟩ := (rfl)

@[simp]
theorem leftUnitorPair_map {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) :
    (leftUnitorPair D).map φ = ⟨φ.left, φ.left, φ.right, unitCell φ.left, φ.cell⟩ := (rfl)

@[simp]
theorem rightUnitorPair_obj (X : LooseArrow.{u, v, w, x} D) :
    (rightUnitorPair D).obj X = ⟨X.src, X.tgt, X.tgt, X.loose, looseId X.tgt⟩ := (rfl)

@[simp]
theorem rightUnitorPair_map {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) :
    (rightUnitorPair D).map φ = ⟨φ.left, φ.right, φ.right, φ.cell, unitCell φ.right⟩ := (rfl)

@[simp]
theorem pairLeft_obj (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (pairLeft D).obj X = ⟨X.obj₀, X.obj₂, X.obj₃, X.fstLoose ⊙ X.sndLoose, X.thdLoose⟩ := (rfl)

@[simp]
theorem pairLeft_map {X Y : LooseArrow.ComposableTriple.{u, v, w, x} D} (φ : X ⟶ Y) :
    (pairLeft D).map φ = ⟨φ.f₀, φ.f₂, φ.f₃, hcomp φ.fstCell φ.sndCell, φ.thdCell⟩ := (rfl)

@[simp]
theorem pairRight_obj (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (pairRight D).obj X = ⟨X.obj₀, X.obj₁, X.obj₃, X.fstLoose, X.sndLoose ⊙ X.thdLoose⟩ := (rfl)

@[simp]
theorem pairRight_map {X Y : LooseArrow.ComposableTriple.{u, v, w, x} D} (φ : X ⟶ Y) :
    (pairRight D).map φ = ⟨φ.f₀, φ.f₁, φ.f₃, φ.fstCell, hcomp φ.sndCell φ.thdCell⟩ := (rfl)

/-- The left unitor as a natural isomorphism of functors into `LooseArrow D`. -/
def leftUnitorNatIso : leftUnitorPair.{u, v, w, x} D ⋙ hcompFunctor D ≅ 𝟭 (LooseArrow D) :=
  NatIso.ofComponents (fun X => (leftUnitorIso X.loose).toLooseArrowIso)
    (fun φ => by
      refine LooseArrow.Hom.ext'
        ((Category.comp_id φ.left).trans (Category.id_comp φ.left).symm)
        ((Category.comp_id φ.right).trans (Category.id_comp φ.right).symm) ?_
      exact vcomp_naturality_heq _ _ _ _ (by
        dsimp only [CellIso.toLooseArrowIso]
        rw [leftUnitorIso_hom, leftUnitorIso_hom]
        exact leftUnitor_naturality φ.cell))

/-- The right unitor as a natural isomorphism of functors into `LooseArrow D`. -/
def rightUnitorNatIso : rightUnitorPair.{u, v, w, x} D ⋙ hcompFunctor D ≅ 𝟭 (LooseArrow D) :=
  NatIso.ofComponents (fun X => (rightUnitorIso X.loose).toLooseArrowIso)
    (fun φ => by
      refine LooseArrow.Hom.ext'
        ((Category.comp_id φ.left).trans (Category.id_comp φ.left).symm)
        ((Category.comp_id φ.right).trans (Category.id_comp φ.right).symm) ?_
      exact vcomp_naturality_heq _ _ _ _ (by
        dsimp only [CellIso.toLooseArrowIso]
        rw [rightUnitorIso_hom, rightUnitorIso_hom]
        exact rightUnitor_naturality φ.cell))

/-- The associator as a natural isomorphism of functors into `LooseArrow D`. -/
def associatorNatIso :
    pairLeft.{u, v, w, x} D ⋙ hcompFunctor D ≅ pairRight.{u, v, w, x} D ⋙ hcompFunctor D :=
  NatIso.ofComponents
    (fun X => (associatorIso X.fstLoose X.sndLoose X.thdLoose).toLooseArrowIso)
    (fun φ => by
      refine LooseArrow.Hom.ext'
        ((Category.comp_id φ.f₀).trans (Category.id_comp φ.f₀).symm)
        ((Category.comp_id φ.f₃).trans (Category.id_comp φ.f₃).symm) ?_
      exact vcomp_naturality_heq _ _ _ _ (by
        dsimp only [CellIso.toLooseArrowIso]
        rw [associatorIso_hom, associatorIso_hom]
        exact associator_naturality φ.fstCell φ.sndCell φ.thdCell))

@[simp]
theorem leftUnitorNatIso_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (leftUnitorNatIso D).hom.app X = ⟨𝟙 X.src, 𝟙 X.tgt, leftUnitor X.loose⟩ := by
  dsimp only [leftUnitorNatIso, NatIso.ofComponents]
  rw [CellIso.toLooseArrowIso_hom, leftUnitorIso_hom]; rfl

@[simp]
theorem leftUnitorNatIso_inv_app (X : LooseArrow.{u, v, w, x} D) :
    (leftUnitorNatIso D).inv.app X = ⟨𝟙 X.src, 𝟙 X.tgt, leftUnitorInv X.loose⟩ := by
  dsimp only [leftUnitorNatIso, NatIso.ofComponents]
  rw [CellIso.toLooseArrowIso_inv, leftUnitorIso_inv]; rfl

@[simp]
theorem rightUnitorNatIso_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (rightUnitorNatIso D).hom.app X = ⟨𝟙 X.src, 𝟙 X.tgt, rightUnitor X.loose⟩ := by
  dsimp only [rightUnitorNatIso, NatIso.ofComponents]
  rw [CellIso.toLooseArrowIso_hom, rightUnitorIso_hom]; rfl

@[simp]
theorem rightUnitorNatIso_inv_app (X : LooseArrow.{u, v, w, x} D) :
    (rightUnitorNatIso D).inv.app X = ⟨𝟙 X.src, 𝟙 X.tgt, rightUnitorInv X.loose⟩ := by
  dsimp only [rightUnitorNatIso, NatIso.ofComponents]
  rw [CellIso.toLooseArrowIso_inv, rightUnitorIso_inv]; rfl

@[simp]
theorem associatorNatIso_hom_app (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (associatorNatIso D).hom.app X =
      ⟨𝟙 X.obj₀, 𝟙 X.obj₃, associator X.fstLoose X.sndLoose X.thdLoose⟩ := by
  dsimp only [associatorNatIso, NatIso.ofComponents]
  rw [CellIso.toLooseArrowIso_hom, associatorIso_hom]; rfl

@[simp]
theorem associatorNatIso_inv_app (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (associatorNatIso D).inv.app X =
      ⟨𝟙 X.obj₀, 𝟙 X.obj₃, associatorInv X.fstLoose X.sndLoose X.thdLoose⟩ := by
  dsimp only [associatorNatIso, NatIso.ofComponents]
  rw [CellIso.toLooseArrowIso_inv, associatorIso_inv]; rfl

theorem src_map_leftUnitorNatIso_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (src D).map ((leftUnitorNatIso D).hom.app X) = 𝟙 X.src := (rfl)

theorem tgt_map_leftUnitorNatIso_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (tgt D).map ((leftUnitorNatIso D).hom.app X) = 𝟙 X.tgt := (rfl)

theorem src_map_rightUnitorNatIso_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (src D).map ((rightUnitorNatIso D).hom.app X) = 𝟙 X.src := (rfl)

theorem tgt_map_rightUnitorNatIso_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (tgt D).map ((rightUnitorNatIso D).hom.app X) = 𝟙 X.tgt := (rfl)

theorem src_map_associatorNatIso_hom_app (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (src D).map ((associatorNatIso D).hom.app X) = 𝟙 X.obj₀ := (rfl)

theorem tgt_map_associatorNatIso_hom_app (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (tgt D).map ((associatorNatIso D).hom.app X) = 𝟙 X.obj₃ := (rfl)

theorem src_map_leftUnitorNatIso_inv_app (X : LooseArrow.{u, v, w, x} D) :
    (src D).map ((leftUnitorNatIso D).inv.app X) = 𝟙 X.src := (rfl)

theorem tgt_map_leftUnitorNatIso_inv_app (X : LooseArrow.{u, v, w, x} D) :
    (tgt D).map ((leftUnitorNatIso D).inv.app X) = 𝟙 X.tgt := (rfl)

theorem src_map_rightUnitorNatIso_inv_app (X : LooseArrow.{u, v, w, x} D) :
    (src D).map ((rightUnitorNatIso D).inv.app X) = 𝟙 X.src := (rfl)

theorem tgt_map_rightUnitorNatIso_inv_app (X : LooseArrow.{u, v, w, x} D) :
    (tgt D).map ((rightUnitorNatIso D).inv.app X) = 𝟙 X.tgt := (rfl)

theorem src_map_associatorNatIso_inv_app (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (src D).map ((associatorNatIso D).inv.app X) = 𝟙 X.obj₀ := (rfl)

theorem tgt_map_associatorNatIso_inv_app (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (tgt D).map ((associatorNatIso D).inv.app X) = 𝟙 X.obj₃ := (rfl)

instance isHomLift_src_leftUnitorNatIso_hom (X : LooseArrow.{u, v, w, x} D) :
    (src D).IsHomLift (𝟙 X.src) ((leftUnitorNatIso D).hom.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (src_map_leftUnitorNatIso_hom_app D X)

instance isHomLift_tgt_leftUnitorNatIso_hom (X : LooseArrow.{u, v, w, x} D) :
    (tgt D).IsHomLift (𝟙 X.tgt) ((leftUnitorNatIso D).hom.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (tgt_map_leftUnitorNatIso_hom_app D X)

instance isHomLift_src_rightUnitorNatIso_hom (X : LooseArrow.{u, v, w, x} D) :
    (src D).IsHomLift (𝟙 X.src) ((rightUnitorNatIso D).hom.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (src_map_rightUnitorNatIso_hom_app D X)

instance isHomLift_tgt_rightUnitorNatIso_hom (X : LooseArrow.{u, v, w, x} D) :
    (tgt D).IsHomLift (𝟙 X.tgt) ((rightUnitorNatIso D).hom.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (tgt_map_rightUnitorNatIso_hom_app D X)

instance isHomLift_src_associatorNatIso_hom (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (src D).IsHomLift (𝟙 X.obj₀) ((associatorNatIso D).hom.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (src_map_associatorNatIso_hom_app D X)

instance isHomLift_tgt_associatorNatIso_hom (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (tgt D).IsHomLift (𝟙 X.obj₃) ((associatorNatIso D).hom.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (tgt_map_associatorNatIso_hom_app D X)

instance isHomLift_src_leftUnitorNatIso_inv (X : LooseArrow.{u, v, w, x} D) :
    (src D).IsHomLift (𝟙 X.src) ((leftUnitorNatIso D).inv.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (src_map_leftUnitorNatIso_inv_app D X)

instance isHomLift_tgt_leftUnitorNatIso_inv (X : LooseArrow.{u, v, w, x} D) :
    (tgt D).IsHomLift (𝟙 X.tgt) ((leftUnitorNatIso D).inv.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (tgt_map_leftUnitorNatIso_inv_app D X)

instance isHomLift_src_rightUnitorNatIso_inv (X : LooseArrow.{u, v, w, x} D) :
    (src D).IsHomLift (𝟙 X.src) ((rightUnitorNatIso D).inv.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (src_map_rightUnitorNatIso_inv_app D X)

instance isHomLift_tgt_rightUnitorNatIso_inv (X : LooseArrow.{u, v, w, x} D) :
    (tgt D).IsHomLift (𝟙 X.tgt) ((rightUnitorNatIso D).inv.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (tgt_map_rightUnitorNatIso_inv_app D X)

instance isHomLift_src_associatorNatIso_inv (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (src D).IsHomLift (𝟙 X.obj₀) ((associatorNatIso D).inv.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (src_map_associatorNatIso_inv_app D X)

instance isHomLift_tgt_associatorNatIso_inv (X : LooseArrow.ComposableTriple.{u, v, w, x} D) :
    (tgt D).IsHomLift (𝟙 X.obj₃) ((associatorNatIso D).inv.app X) :=
  Functor.isHomLift_iff_map_eq.mpr (tgt_map_associatorNatIso_inv_app D X)

end PseudoDoubleCategory

/-! ### `IsHomLift` instances and fiber equivalence -/

namespace LooseArrow

section HomLift

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

instance isHomLift_src_mk {X Y : LooseArrow.{u, v, w, x} D} (f : X.src ⟶ Y.src)
    (g : X.tgt ⟶ Y.tgt) (α : Cell X.loose Y.loose f g) :
    (PseudoDoubleCategory.src D).IsHomLift f (⟨f, g, α⟩ : X ⟶ Y) :=
  Functor.IsHomLift.map (p := PseudoDoubleCategory.src D) (⟨f, g, α⟩ : X ⟶ Y)

instance isHomLift_tgt_mk {X Y : LooseArrow.{u, v, w, x} D} (f : X.src ⟶ Y.src)
    (g : X.tgt ⟶ Y.tgt) (α : Cell X.loose Y.loose f g) :
    (PseudoDoubleCategory.tgt D).IsHomLift g (⟨f, g, α⟩ : X ⟶ Y) :=
  Functor.IsHomLift.map (p := PseudoDoubleCategory.tgt D) (⟨f, g, α⟩ : X ⟶ Y)

instance isHomLift_srcTgt_mk {X Y : LooseArrow.{u, v, w, x} D} (f : X.src ⟶ Y.src)
    (g : X.tgt ⟶ Y.tgt) (α : Cell X.loose Y.loose f g) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g)
      (⟨f, g, α⟩ : X ⟶ Y) :=
  Functor.IsHomLift.map (p := PseudoDoubleCategory.srcTgt D) (⟨f, g, α⟩ : X ⟶ Y)

/-- A morphism in `LooseArrow D` lifts `f` along `src D` iff its left tight frame is `f`. -/
theorem isHomLift_src_iff {X Y : LooseArrow.{u, v, w, x} D} (f : X.src ⟶ Y.src) (φ : X ⟶ Y) :
    (PseudoDoubleCategory.src D).IsHomLift f φ ↔ φ.left = f :=
  Functor.isHomLift_iff_map_eq

/-- A morphism in `LooseArrow D` lifts `g` along `tgt D` iff its right tight frame is `g`. -/
theorem isHomLift_tgt_iff {X Y : LooseArrow.{u, v, w, x} D} (g : X.tgt ⟶ Y.tgt) (φ : X ⟶ Y) :
    (PseudoDoubleCategory.tgt D).IsHomLift g φ ↔ φ.right = g :=
  Functor.isHomLift_iff_map_eq

/-- A morphism in `LooseArrow D` lifts `(f, g)` along `srcTgt D` iff its left and right tight
frames are `f` and `g`. -/
theorem isHomLift_srcTgt_iff {X Y : LooseArrow.{u, v, w, x} D} (f : X.src ⟶ Y.src)
    (g : X.tgt ⟶ Y.tgt) (φ : X ⟶ Y) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ ↔
      φ.left = f ∧ φ.right = g :=
  (Functor.isHomLift_iff_map_eq (p := PseudoDoubleCategory.srcTgt D) (a := X) (b := Y)
    (f := CategoryTheory.Prod.mkHom f g)).trans Prod.hom_ext_iff

/-- A morphism in `LooseArrow D` lifts `(f, g)` along `srcTgt D`, for tight arrows `f` and `g`
between objects equal to its endpoints, iff its left and right tight frames are heterogeneously
equal to `f` and `g`. -/
theorem isHomLift_srcTgt_iff_heq {X Y : LooseArrow.{u, v, w, x} D} {a b c d : D} (f : a ⟶ c)
    (g : b ⟶ d) (φ : X ⟶ Y) (ha : X.src = a) (hb : X.tgt = b) (hc : Y.src = c)
    (hd : Y.tgt = d) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ ↔
      φ.left ≍ f ∧ φ.right ≍ g := by
  subst ha hb hc hd
  rw [isHomLift_srcTgt_iff, heq_iff_eq, heq_iff_eq]

/-- Extract the underlying cell with target frames `(f, g)` from a morphism in `LooseArrow D`
lifting `(f, g)` along `srcTgt D`. -/
def cellOfIsHomLift {X Y : LooseArrow.{u, v, w, x} D} {f : X.src ⟶ Y.src} {g : X.tgt ⟶ Y.tgt}
    (φ : X ⟶ Y) [h : (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ] :
    Cell X.loose Y.loose f g :=
  have hfg := (isHomLift_srcTgt_iff f g φ).mp h
  φ.cell.cast hfg.1 hfg.2

@[simp]
theorem cellOfIsHomLift_mk {X Y : LooseArrow.{u, v, w, x} D} (f : X.src ⟶ Y.src)
    (g : X.tgt ⟶ Y.tgt) (α : Cell X.loose Y.loose f g) :
    cellOfIsHomLift (⟨f, g, α⟩ : X ⟶ Y) = α := by
  simp [cellOfIsHomLift]

/-- Morphisms in `LooseArrow D` lifting `(f, g)` along `srcTgt D` are in bijection with cells
having frames `(f, g)`. -/
def homLiftEquivCell {X Y : LooseArrow.{u, v, w, x} D} (f : X.src ⟶ Y.src) (g : X.tgt ⟶ Y.tgt) :
    { φ : X ⟶ Y // (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ } ≃
      Cell X.loose Y.loose f g where
  toFun φ := @cellOfIsHomLift D _ _ X Y f g φ.val φ.property
  invFun α := ⟨⟨f, g, α⟩, inferInstance⟩
  left_inv φ := Subtype.ext <| by
    have hfg := (isHomLift_srcTgt_iff f g φ.val).mp φ.property
    exact Hom.ext hfg.1.symm hfg.2.symm (by simp [cellOfIsHomLift])
  right_inv α := by simp

@[simp]
theorem homLiftEquivCell_apply {X Y : LooseArrow.{u, v, w, x} D} {f : X.src ⟶ Y.src}
    {g : X.tgt ⟶ Y.tgt}
    (φ : { φ : X ⟶ Y //
      (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ }) :
    homLiftEquivCell f g φ = @cellOfIsHomLift D _ _ X Y f g φ.val φ.property := (rfl)

@[simp]
theorem homLiftEquivCell_symm_apply {X Y : LooseArrow.{u, v, w, x} D} (f : X.src ⟶ Y.src)
    (g : X.tgt ⟶ Y.tgt) (α : Cell X.loose Y.loose f g) :
    (homLiftEquivCell f g).symm α = ⟨⟨f, g, α⟩, inferInstance⟩ := (rfl)

end HomLift

section Fiber

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem fiber_ind {a b : D}
    {motive : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b) → Prop}
    (mk : ∀ m : Loose a b, motive ⟨⟨a, b, m⟩, rfl⟩)
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b)) :
    motive X := by
  rcases X with ⟨⟨sx, tx, mx⟩, hx⟩
  obtain ⟨hsx, htx⟩ := Prod.mk.inj hx
  dsimp at hsx htx
  subst sx tx
  exact mk mx

/-- The inclusion of loose arrows with fixed endpoints into the category of all loose arrows. -/
@[expose]
def looseHomInclusion (a b : D) : LooseHom a b ⥤ LooseArrow.{u, v, w, x} D where
  obj m := ⟨a, b, m⟩
  map α := ⟨𝟙 a, 𝟙 b, α⟩
  map_id m := Hom.ext rfl rfl <| by
    rw [Cell.cast_rfl]
    exact LooseHom.id_def m
  map_comp α β := Hom.ext' (Category.id_comp _).symm (Category.id_comp _).symm <| by
    rw [LooseHom.comp_def]
    exact PseudoDoubleCategory.vcomp_heq_vcomp α β
      (Category.id_comp _) (Category.id_comp _) rfl rfl

@[simp]
theorem looseHomInclusion_obj {a b : D} (m : LooseHom a b) :
    (looseHomInclusion a b).obj m = ⟨a, b, m⟩ := (rfl)

@[simp]
theorem looseHomInclusion_map {a b : D} {m n : LooseHom a b} (α : m ⟶ n) :
    (looseHomInclusion a b).map α = ⟨𝟙 a, 𝟙 b, α⟩ := (rfl)

/-- The canonical functor from `LooseHom a b` to the fiber of `srcTgt D` over `(a, b)`. -/
@[expose]
def looseHomToFiber (a b : D) :
    LooseHom a b ⥤ Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b) :=
  Functor.Fiber.inducedFunctor (F := looseHomInclusion a b) rfl

/-- A morphism in the fiber between loose arrows with fixed endpoints has identity frames. -/
theorem fiber_hom_left_right {a b : D} {m n : LooseHom a b}
    (φ : (looseHomToFiber a b).obj m ⟶ (looseHomToFiber a b).obj n) :
    φ.val.left = 𝟙 a ∧ φ.val.right = 𝟙 b :=
  (isHomLift_srcTgt_iff (𝟙 a) (𝟙 b) φ.val).mp (CategoryTheory.prod_id a b ▸ φ.property)

/-- A morphism in a fiber has identity frames up to transport of its endpoints. -/
theorem fiber_hom_frames {a b : D}
    {X Y : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b)} (φ : X ⟶ Y) :
    φ.val.left ≍ 𝟙 a ∧ φ.val.right ≍ 𝟙 b := by
  induction X using fiber_ind with | mk mx =>
  induction Y using fiber_ind with | mk my =>
  have h := fiber_hom_left_right φ
  exact ⟨heq_of_eq h.1, heq_of_eq h.2⟩

/-- The canonical functor from the fiber of `srcTgt D` over `(a, b)` to `LooseHom a b`. -/
def fiberToLooseHom (a b : D) :
    Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b) ⥤ LooseHom a b where
  obj X := X.val.loose.cast (congrArg Prod.fst X.property) (congrArg Prod.snd X.property)
  map {X Y} φ := φ.val.cell.castEndpoints
    (congrArg Prod.fst X.property) (congrArg Prod.snd X.property)
    (congrArg Prod.fst Y.property) (congrArg Prod.snd Y.property)
    (fiber_hom_frames φ).1 (fiber_hom_frames φ).2
  map_id X := by
    induction X using fiber_ind with | mk mx =>
    apply eq_of_heq
    refine (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans ?_
    rw [LooseHom.id_def, Loose.cast_rfl]
    rfl
  map_comp {X Y Z} φ ψ := by
    induction X using fiber_ind with | mk mx =>
    induction Y using fiber_ind with | mk my =>
    induction Z using fiber_ind with | mk mz =>
    have hφ' := fiber_hom_left_right φ
    have hψ' := fiber_hom_left_right ψ
    rcases φ with ⟨⟨φl, φr, φc⟩, hφ⟩
    rcases ψ with ⟨⟨ψl, ψr, ψc⟩, hψ⟩
    obtain ⟨rfl, rfl⟩ := hφ'
    obtain ⟨rfl, rfl⟩ := hψ'
    apply eq_of_heq
    refine (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans ?_
    dsimp only [CategoryStruct.comp]
    simp only [Cell.castEndpoints_rfl]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp φc ψc rfl rfl
      (Category.id_comp _) (Category.id_comp _)).trans
      (heq_of_eq (Globular.comp_def φc ψc).symm)

@[simp]
theorem looseHomToFiber_obj {a b : D} (m : LooseHom a b) :
    (looseHomToFiber a b).obj m = ⟨⟨a, b, m⟩, rfl⟩ := (rfl)

@[simp]
theorem looseHomToFiber_map {a b : D} {m n : LooseHom a b} (α : m ⟶ n) :
    (looseHomToFiber a b).map α = ⟨⟨𝟙 a, 𝟙 b, α⟩,
      Functor.isHomLift_iff_map_eq.mpr (CategoryTheory.prod_id a b).symm⟩ := (rfl)

@[simp]
theorem fiberToLooseHom_obj {a b : D}
    (X : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b)) :
    (fiberToLooseHom a b).obj X =
      X.val.loose.cast (congrArg Prod.fst X.property) (congrArg Prod.snd X.property) := (rfl)

@[simp]
theorem fiberToLooseHom_obj_mk {a b : D} (m : LooseHom a b) :
    (fiberToLooseHom a b).obj ⟨⟨a, b, m⟩, rfl⟩ = m :=
  (fiberToLooseHom_obj _).trans (Loose.cast_rfl _)

/-- The inverse fiber functor preserves the underlying cell up to endpoint transport. -/
theorem fiberToLooseHom_map_heq {a b : D}
    {X Y : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b)} (φ : X ⟶ Y) :
    (fiberToLooseHom a b).map φ ≍ φ.val.cell :=
  Cell.castEndpoints_heq _ _ _ _ _ _ _

/-- The inverse fiber functor transports the endpoints of the underlying cell. -/
@[simp]
theorem fiberToLooseHom_map {a b : D}
    {X Y : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b)} (φ : X ⟶ Y) :
    (fiberToLooseHom a b).map φ =
      eqToHom (fiberToLooseHom_obj X) ≫
        φ.val.cell.castEndpoints
          (congrArg Prod.fst X.property) (congrArg Prod.snd X.property)
          (congrArg Prod.fst Y.property) (congrArg Prod.snd Y.property)
          (fiber_hom_frames φ).1 (fiber_hom_frames φ).2 ≫
        eqToHom (fiberToLooseHom_obj Y).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr
    ((fiberToLooseHom_map_heq φ).trans (Cell.castEndpoints_heq _ _ _ _ _ _ _).symm)

/-- `looseHomToFiber a b` followed by `fiberToLooseHom a b` is strictly the identity functor on
`LooseHom a b`. -/
theorem looseHomToFiber_comp_fiberToLooseHom (a b : D) :
    looseHomToFiber.{u, v, w, x} a b ⋙ fiberToLooseHom.{u, v, w, x} a b = 𝟭 (LooseHom a b) :=
  Functor.hext (fun m => fiberToLooseHom_obj_mk m) fun _ _ α =>
    (fiberToLooseHom_map_heq ((looseHomToFiber a b).map α)).trans (by rfl)

/-- Morphisms in a fiber of `srcTgt` are heterogeneously equal when their objects, tight frames,
and underlying cells agree. -/
theorem fiber_hom_hext {a b : D}
    {X Y X' Y' : Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b)}
    {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (hX : X = X') (hY : Y = Y')
    (hl : φ.val.left ≍ ψ.val.left) (hr : φ.val.right ≍ ψ.val.right)
    (hc : φ.val.cell ≍ ψ.val.cell) : φ ≍ ψ := by
  subst hX hY
  exact heq_of_eq (Subtype.ext (Hom.ext' (eq_of_heq hl) (eq_of_heq hr) hc))

/-- `fiberToLooseHom a b` followed by `looseHomToFiber a b` is strictly the identity functor on
`Functor.Fiber (srcTgt D) (a, b)`. -/
theorem fiberToLooseHom_comp_looseHomToFiber (a b : D) :
    fiberToLooseHom.{u, v, w, x} a b ⋙ looseHomToFiber.{u, v, w, x} a b =
      𝟭 (Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b)) := by
  refine Functor.hext (fun X => ?_) (fun X Y φ => ?_)
  · apply Subtype.ext
    exact ext (congrArg Prod.fst X.property).symm (congrArg Prod.snd X.property).symm
      ((Loose.cast_eq_iff_heq _ _ _ _).mpr (Loose.cast_heq _ _ _))
  · induction X using fiber_ind with | mk mx =>
    induction Y using fiber_ind with | mk my =>
    have hfg := fiber_hom_frames φ
    -- Canonical fiber objects have reflexive endpoint transport.
    exact fiber_hom_hext
      (Subtype.ext (ext' rfl rfl (by rfl)))
      (Subtype.ext (ext' rfl rfl (by rfl)))
      hfg.1.symm hfg.2.symm (fiberToLooseHom_map_heq φ)

/-- The fiber of `srcTgt D` over `(a, b)` is equivalent to `LooseHom a b`. -/
def fiberEquivLooseHom (a b : D) :
    Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b) ≌ LooseHom a b :=
  CategoryTheory.Equivalence.mk (fiberToLooseHom a b) (looseHomToFiber a b)
    (eqToIso (fiberToLooseHom_comp_looseHomToFiber a b).symm)
    (eqToIso (looseHomToFiber_comp_fiberToLooseHom a b))

@[simp]
theorem fiberEquivLooseHom_functor (a b : D) :
    (fiberEquivLooseHom a b).functor = fiberToLooseHom a b := (rfl)

@[simp]
theorem fiberEquivLooseHom_inverse (a b : D) :
    (fiberEquivLooseHom a b).inverse = looseHomToFiber a b := (rfl)

/-- `fiberToLooseHom a b` is an equivalence of categories. -/
instance isEquivalence_fiberToLooseHom (a b : D) :
    (fiberToLooseHom.{u, v, w, x} a b).IsEquivalence :=
  inferInstanceAs (fiberEquivLooseHom a b).functor.IsEquivalence

/-- `looseHomToFiber a b` is an equivalence of categories. -/
instance isEquivalence_looseHomToFiber (a b : D) :
    (looseHomToFiber.{u, v, w, x} a b).IsEquivalence :=
  inferInstanceAs (fiberEquivLooseHom a b).inverse.IsEquivalence

end Fiber



end LooseArrow

end TauCeti
