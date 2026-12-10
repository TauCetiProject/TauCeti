/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.Prelax

/-!
# Prelax double functors

A prelax double functor `F : PrelaxDoubleFunctor D E` between pseudo double categories consists
of a functor on the underlying tight categories together with maps on loose arrows and cells
preserving tight identities and tight composition of cells.

## Main declarations

* `TauCeti.PrelaxDoubleFunctor`: tight-functorial maps of pseudo double categories, with induced
  functors on loose-arrow categories (`mapLooseArrow`) and globular hom-categories
  (`mapHomFunctor`), preservation of invertible cells (`mapCellIso`, `mapGlobularIso`,
  `isIsoCell_mapCell`), and the induced prelax functor
  `toPrelaxFunctor : PrelaxFunctor (LooseBicat D) (LooseBicat E)`.
* `TauCeti.PrelaxDoubleFunctor.id` and `TauCeti.PrelaxDoubleFunctor.comp`: identity and
  composition of prelax double functors with associativity and unitality.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 6.1.
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §§1, 7.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃ u₄ v₄ w₄ x₄

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct Bicategory

/-- A prelax double functor between pseudo double categories: a functor on tight categories
together with maps on loose arrows and cells preserving tight identities and tight composition
of cells. -/
structure PrelaxDoubleFunctor
    (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    extends Functor D E where
  /-- Action on loose arrows. -/
  mapLoose : ∀ {a b : D}, Loose a b → Loose (obj a) (obj b)
  /-- Action on cells, over the tight functor. -/
  mapCell : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d},
    Cell m n f g → Cell (mapLoose m) (mapLoose n) (map f) (map g)
  /-- Preservation of tight identity cells. -/
  mapCell_id : ∀ {a b : D} (m : Loose a b),
    mapCell (cellId m) = (cellId (mapLoose m)).cast (map_id a).symm (map_id b).symm
  /-- Preservation of tight composition of cells. -/
  mapCell_vcomp : ∀ {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g')
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g''),
    mapCell (vcomp α β hf hg) =
      vcomp (mapCell α) (mapCell β) (by rw [← map_comp, hf]) (by rw [← map_comp, hg])

namespace PrelaxDoubleFunctor

attribute [simp] mapCell_id mapCell_vcomp

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- Two prelax double functors are equal when their tight functors agree and their actions on
loose arrows and cells are heterogeneously equal. -/
theorem hext {F G : PrelaxDoubleFunctor D E} (hF : F.toFunctor = G.toFunctor)
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (F.mapLoose m) (G.mapLoose m))
    (hcell : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
      (α : Cell m n f g), HEq (F.mapCell α) (G.mapCell α)) : F = G := by
  cases F with | mk F₀ Floose Fcell Hid Hvcomp =>
  cases G with | mk G₀ Gloose Gcell Gid Gvcomp =>
  dsimp only at hF
  subst hF
  have hl : @Floose = @Gloose := by funext a b m; exact eq_of_heq (hloose m)
  subst hl
  have hc : @Fcell = @Gcell := by
    funext a b c d m n f g α; exact eq_of_heq (hcell α)
  subst hc
  rfl

variable (F : PrelaxDoubleFunctor D E)

@[simp]
theorem mapCell_cast {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d} (α : Cell m n f g) (hf : f = f') (hg : g = g') :
    F.mapCell (α.cast hf hg) = (F.mapCell α).cast (congrArg F.map hf) (congrArg F.map hg) := by
  subst hf hg
  simp

theorem cast_mapCell_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    {f₀ : F.obj a ⟶ F.obj e} {g₀ : F.obj b ⟶ F.obj e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'')
    (hf₀ : F.map f'' = f₀) (hg₀ : F.map g'' = g₀) :
    (F.mapCell (vcomp α β hf hg)).cast hf₀ hg₀ =
      vcomp (F.mapCell α) (F.mapCell β)
        (by rw [← F.map_comp, hf, hf₀]) (by rw [← F.map_comp, hg, hg₀]) := by
  simp

/-- Action of a prelax double functor on globular cells, transporting frames along `map_id`. -/
def mapGlobular {a b : D} {m n : Loose a b} (α : Globular m n) :
    Globular (F.mapLoose m) (F.mapLoose n) :=
  (F.mapCell α).cast (F.map_id a) (F.map_id b)

theorem mapGlobular_def {a b : D} {m n : Loose a b} (α : Globular m n) :
    F.mapGlobular α = (F.mapCell α).cast (F.map_id a) (F.map_id b) := (rfl)

theorem mapCell_globular {a b : D} {m n : Loose a b} (α : Globular m n) :
    F.mapCell α = (F.mapGlobular α).cast (F.map_id a).symm (F.map_id b).symm := by
  simp [mapGlobular_def]

@[simp]
theorem mapGlobular_cellId {a b : D} (m : Loose a b) :
    F.mapGlobular (cellId m) = cellId (F.mapLoose m) := by
  simp [mapGlobular_def]

@[simp]
theorem mapGlobular_id {a b : D} (m : Loose a b) :
    F.mapGlobular (Globular.id m) = Globular.id (F.mapLoose m) := by
  simp [Globular.id_def]

@[simp]
theorem mapGlobular_comp {a b : D} {m n p : Loose a b} (α : Globular m n) (β : Globular n p) :
    F.mapGlobular (Globular.comp α β) = Globular.comp (F.mapGlobular α) (F.mapGlobular β) := by
  simp [mapGlobular_def, Globular.comp_def]

/-- Mapping vertical composition with a globular cell transports only the identity frames. -/
@[simp]
theorem mapGlobular_vcomp {a b c d : D} {m n : Loose a b} {p : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Globular m n) (β : Cell n p f g) :
    vcomp (F.mapGlobular α) (F.mapCell β) (Category.id_comp _) (Category.id_comp _) =
      F.mapCell (vcomp α β (Category.id_comp _) (Category.id_comp _)) := by
  simp [mapGlobular_def]

/-- Mapping vertical composition on the right with a globular cell transports only the identity
frames. -/
@[simp]
theorem vcomp_mapGlobular {a b c d : D} {m : Loose a b} {n p : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) (β : Globular n p) :
    vcomp (F.mapCell α) (F.mapGlobular β) (Category.comp_id _) (Category.comp_id _) =
      F.mapCell (vcomp α β (Category.comp_id _) (Category.comp_id _)) := by
  simp [mapGlobular_def]

/-- The induced functor on the categories of loose arrows `LooseArrow D ⥤ LooseArrow E`. -/
-- Exposed so `obj` reduces in `mapLooseArrow_comp_src`, `mapLooseArrow_comp_tgt`, and the
-- component types of `PrelaxTightTrans.toLooseArrowNatTrans`.
@[expose] def mapLooseArrow :
    LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E where
  obj X := ⟨F.obj X.src, F.obj X.tgt, F.mapLoose X.loose⟩
  map φ := ⟨F.map φ.left, F.map φ.right, F.mapCell φ.cell⟩
  map_id X := LooseArrow.Hom.ext (F.map_id X.src) (F.map_id X.tgt) (by simp)
  map_comp φ ψ := LooseArrow.Hom.ext (F.map_comp φ.left ψ.left) (F.map_comp φ.right ψ.right)
    (by simp)

@[simp]
theorem mapLooseArrow_obj (X : LooseArrow.{u₁, v₁, w₁, x₁} D) :
    F.mapLooseArrow.obj X = ⟨F.obj X.src, F.obj X.tgt, F.mapLoose X.loose⟩ := (rfl)

@[simp]
theorem mapLooseArrow_map {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    F.mapLooseArrow.map φ = ⟨F.map φ.left, F.map φ.right, F.mapCell φ.cell⟩ := (rfl)

/-- The loose-arrow functor `F.mapLooseArrow` forms a strict commuting square with the source
projections `PseudoDoubleCategory.src` and the underlying tight functor `F.toFunctor`. -/
theorem mapLooseArrow_comp_src :
    F.mapLooseArrow ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F.toFunctor :=
  rfl

/-- The loose-arrow functor `F.mapLooseArrow` forms a strict commuting square with the target
projections `PseudoDoubleCategory.tgt` and the underlying tight functor `F.toFunctor`. -/
theorem mapLooseArrow_comp_tgt :
    F.mapLooseArrow ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F.toFunctor :=
  rfl

/-- The loose-arrow functor `F.mapLooseArrow` commutes strictly with the paired source–target
projections `PseudoDoubleCategory.srcTgt` and the product tight functor
`F.toFunctor.prod F.toFunctor`. -/
theorem mapLooseArrow_comp_srcTgt :
    F.mapLooseArrow ⋙ PseudoDoubleCategory.srcTgt E =
      PseudoDoubleCategory.srcTgt D ⋙ F.toFunctor.prod F.toFunctor :=
  rfl

/-- The functor on globular hom-categories `LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)`
induced by a prelax double functor. -/
-- The body is exposed so `(F.mapHomFunctor a b).obj m` reduces to `F.mapLoose m` in types.
@[expose] def mapHomFunctor (a b : D) : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b) where
  obj := F.mapLoose
  map := F.mapGlobular
  map_id := F.mapGlobular_id
  map_comp := F.mapGlobular_comp

@[simp]
theorem mapHomFunctor_obj (a b : D) (m : LooseHom a b) :
    (F.mapHomFunctor a b).obj m = F.mapLoose m := (rfl)

@[simp]
theorem mapHomFunctor_map {a b : D} {m n : LooseHom a b} (α : m ⟶ n) :
    (F.mapHomFunctor a b).map α = F.mapGlobular α := (rfl)

/-- A prelax double functor preserves invertible cells. -/
def mapCellIso {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) :
    CellIso (F.mapLoose m) (F.mapLoose n) (F.toFunctor.mapIso e₁) (F.toFunctor.mapIso e₂) where
  hom := F.mapCell α.hom
  inv := F.mapCell α.inv
  hom_inv_id := by
    have h := F.cast_mapCell_vcomp α.hom α.inv e₁.hom_inv_id e₂.hom_inv_id
      (F.map_id a) (F.map_id b)
    rw [α.hom_inv_id, F.mapCell_id] at h
    simpa using h.symm
  inv_hom_id := by
    have h := F.cast_mapCell_vcomp α.inv α.hom e₁.inv_hom_id e₂.inv_hom_id
      (F.map_id c) (F.map_id d)
    rw [α.inv_hom_id, F.mapCell_id] at h
    simpa using h.symm

@[simp]
theorem mapCellIso_hom {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : (F.mapCellIso α).hom = F.mapCell α.hom := (rfl)

@[simp]
theorem mapCellIso_inv {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : (F.mapCellIso α).inv = F.mapCell α.inv := (rfl)

/-- A prelax double functor preserves globular isomorphisms. -/
def mapGlobularIso {a b : D} {m n : Loose a b} (α : GlobularIso m n) :
    GlobularIso (F.mapLoose m) (F.mapLoose n) where
  hom := F.mapGlobular α.hom
  inv := F.mapGlobular α.inv
  hom_inv_id := by
    rw [← Globular.comp_def, ← F.mapGlobular_comp, Globular.comp_def, α.hom_inv_id,
      F.mapGlobular_cellId]
  inv_hom_id := by
    rw [← Globular.comp_def, ← F.mapGlobular_comp, Globular.comp_def, α.inv_hom_id,
      F.mapGlobular_cellId]

@[simp]
theorem mapGlobularIso_hom {a b : D} {m n : Loose a b} (α : GlobularIso m n) :
    (F.mapGlobularIso α).hom = F.mapGlobular α.hom := (rfl)

@[simp]
theorem mapGlobularIso_inv {a b : D} {m n : Loose a b} (α : GlobularIso m n) :
    (F.mapGlobularIso α).inv = F.mapGlobular α.inv := (rfl)

@[simp]
theorem mapGlobularIso_toIso {a b : D} {m n : Loose a b} (α : GlobularIso m n) :
    (F.mapGlobularIso α).toIso = (F.mapHomFunctor a b).mapIso α.toIso := by
  ext
  simp

@[simp]
theorem mapGlobularIso_eqToIso {a b : D} {m n : Loose a b} (h : m = n) :
    F.mapGlobularIso (GlobularIso.eqToIso h) = GlobularIso.eqToIso (congrArg F.mapLoose h) := by
  subst h
  refine CellIso.ext_hom (by simp)

instance isIsoCell_mapCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] :
    IsIsoCell (F.mapCell α) := by
  simpa using (F.mapCellIso (IsIsoCell.toCellIso α)).isIsoCell

instance isIsoCell_mapGlobular {a b : D} {m n : Loose a b} (α : Globular m n) [IsIsoCell α] :
    IsIsoCell (F.mapGlobular α) := by
  simpa using (F.mapGlobularIso (IsIsoCell.toGlobularIso α)).isIsoCell

/-- The prelax functor between loose bicategories induced by a prelax double functor. -/
-- The body is exposed so that `obj` and `map` compute definitionally in `toLaxFunctor` and
-- `toOplaxFunctor`.
@[expose] def toPrelaxFunctor : PrelaxFunctor (LooseBicat D) (LooseBicat E) where
  obj a := ⟨F.obj a.obj⟩
  map m := F.mapLoose m
  map₂ α := F.mapGlobular α
  map₂_id m := by simp only [LooseBicat.id₂_def, mapGlobular_id]
  map₂_comp α β := by simp only [LooseBicat.comp₂_def, mapGlobular_comp]

@[simp]
theorem toPrelaxFunctor_obj (a : LooseBicat D) : F.toPrelaxFunctor.obj a = ⟨F.obj a.obj⟩ := (rfl)

@[simp]
theorem toPrelaxFunctor_map {a b : LooseBicat D} (m : a ⟶ b) :
    F.toPrelaxFunctor.map m = F.mapLoose m := (rfl)

@[simp]
theorem toPrelaxFunctor_map₂ {a b : LooseBicat D} {m n : a ⟶ b} (α : m ⟶ n) :
    F.toPrelaxFunctor.map₂ α = F.mapGlobular α := (rfl)

variable (D) in
/-- The identity prelax double functor. -/
-- The body is exposed so `id_comp`, `comp_id`, and `id_toPrelaxFunctor` hold cleanly.
@[expose] def id : PrelaxDoubleFunctor D D where
  __ := Functor.id D
  mapLoose m := m
  mapCell α := α
  mapCell_id _ := by simp
  mapCell_vcomp _ _ _ _ := rfl

@[simp]
theorem id_toFunctor : (id D).toFunctor = Functor.id D := (rfl)

theorem id_obj (a : D) : (id D).obj a = a := (rfl)

@[simp]
theorem id_map {a b : D} (f : a ⟶ b) : (id D).map f = f := (rfl)

@[simp]
theorem id_mapLoose {a b : D} (m : Loose a b) : (id D).mapLoose m = m := (rfl)

@[simp]
theorem id_mapCell {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) : (id D).mapCell α = α := (rfl)

@[simp]
theorem id_mapGlobular {a b : D} {m n : Loose a b} (α : Globular m n) :
    (id D).mapGlobular α = α := by
  simp only [mapGlobular_def, id_mapCell]
  exact Cell.cast_rfl α

@[simp]
theorem id_toPrelaxFunctor : (id D).toPrelaxFunctor = PrelaxFunctor.id (LooseBicat D) := by
  dsimp only [toPrelaxFunctor, PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, id]
  congr 1
  congr 1
  funext a b m n α
  exact id_mapGlobular α

/-- Passage to loose-arrow functors preserves the identity double functor strictly by equality,
not merely up to natural isomorphism. -/
@[simp]
theorem id_mapLooseArrow : (id D).mapLooseArrow = 𝟭 (LooseArrow.{u₁, v₁, w₁, x₁} D) :=
  rfl

/-- Composition of prelax double functors. -/
-- The body is exposed so `comp_assoc`, `id_comp`, and `comp_id` hold cleanly.
@[expose] def comp (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    PrelaxDoubleFunctor D K where
  __ := F.toFunctor ⋙ G.toFunctor
  mapLoose m := G.mapLoose (F.mapLoose m)
  mapCell α := G.mapCell (F.mapCell α)
  mapCell_id m := by simp
  mapCell_vcomp α β hf hg := by simp

@[simp]
theorem comp_toFunctor (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := (rfl)

theorem comp_obj (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) (a : D) :
    (F.comp G).obj a = G.obj (F.obj a) := (rfl)

@[simp]
theorem comp_map (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) {a b : D} (f : a ⟶ b) :
    (F.comp G).map f = G.map (F.map f) := (rfl)

@[simp]
theorem comp_mapLoose (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K)
    {a b : D} (m : Loose a b) : (F.comp G).mapLoose m = G.mapLoose (F.mapLoose m) := (rfl)

@[simp]
theorem comp_mapCell (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (F.comp G).mapCell α = G.mapCell (F.mapCell α) := (rfl)

@[simp]
theorem comp_mapGlobular (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K)
    {a b : D} {m n : Loose a b} (α : Globular m n) :
    (F.comp G).mapGlobular α = G.mapGlobular (F.mapGlobular α) := by
  simp only [mapGlobular_def, comp_mapCell, mapCell_cast, Cell.cast_cast]
  exact (Cell.cast_inj _ _).2 rfl

@[simp]
theorem comp_toPrelaxFunctor (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    (F.comp G).toPrelaxFunctor = F.toPrelaxFunctor.comp G.toPrelaxFunctor := by
  dsimp only [toPrelaxFunctor, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, comp]
  congr 1
  congr 1
  funext a b m n α
  exact comp_mapGlobular F G α

/-- Passage to loose-arrow functors preserves composition of prelax double functors strictly by
equality, not merely up to natural isomorphism. -/
@[simp]
theorem comp_mapLooseArrow (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    (F.comp G).mapLooseArrow = F.mapLooseArrow ⋙ G.mapLooseArrow :=
  rfl

/-- The induced functor on composable pairs of loose arrows
`LooseArrow.ComposablePair D ⥤ LooseArrow.ComposablePair E`. -/
@[expose] def mapComposablePair (F : PrelaxDoubleFunctor D E) :
    LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D ⥤
      LooseArrow.ComposablePair.{u₂, v₂, w₂, x₂} E where
  obj X := ⟨F.obj X.left, F.obj X.mid, F.obj X.right,
    F.mapLoose X.fstLoose, F.mapLoose X.sndLoose⟩
  map φ := ⟨F.map φ.left, F.map φ.mid, F.map φ.right,
    F.mapCell φ.fstCell, F.mapCell φ.sndCell⟩
  map_id X := LooseArrow.ComposablePair.Hom.ext (F.map_id X.left) (F.map_id X.mid)
    (F.map_id X.right) (by simp) (by simp)
  map_comp φ ψ := LooseArrow.ComposablePair.Hom.ext (F.map_comp φ.left ψ.left)
    (F.map_comp φ.mid ψ.mid) (F.map_comp φ.right ψ.right) (by simp) (by simp)

@[simp]
theorem mapComposablePair_obj (F : PrelaxDoubleFunctor D E)
    (X : LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D) :
    F.mapComposablePair.obj X =
      ⟨F.obj X.left, F.obj X.mid, F.obj X.right, F.mapLoose X.fstLoose, F.mapLoose X.sndLoose⟩ :=
  (rfl)

@[simp]
theorem mapComposablePair_map (F : PrelaxDoubleFunctor D E)
    {X Y : LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    F.mapComposablePair.map φ =
      ⟨F.map φ.left, F.map φ.mid, F.map φ.right, F.mapCell φ.fstCell, F.mapCell φ.sndCell⟩ :=
  (rfl)

@[simp]
theorem id_mapComposablePair :
    (id D).mapComposablePair = 𝟭 (LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D) :=
  rfl

@[simp]
theorem comp_mapComposablePair (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    (F.comp G).mapComposablePair = F.mapComposablePair ⋙ G.mapComposablePair :=
  rfl

theorem mapComposablePair_comp_fst (F : PrelaxDoubleFunctor D E) :
    F.mapComposablePair ⋙ LooseArrow.ComposablePair.fst E =
      LooseArrow.ComposablePair.fst D ⋙ F.mapLooseArrow :=
  rfl

theorem mapComposablePair_comp_snd (F : PrelaxDoubleFunctor D E) :
    F.mapComposablePair ⋙ LooseArrow.ComposablePair.snd E =
      LooseArrow.ComposablePair.snd D ⋙ F.mapLooseArrow :=
  rfl

/-- The induced functor on composable triples of loose arrows
`LooseArrow.ComposableTriple D ⥤ LooseArrow.ComposableTriple E`. -/
@[expose] def mapComposableTriple (F : PrelaxDoubleFunctor D E) :
    LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D ⥤
      LooseArrow.ComposableTriple.{u₂, v₂, w₂, x₂} E where
  obj X := ⟨F.obj X.obj₀, F.obj X.obj₁, F.obj X.obj₂, F.obj X.obj₃,
    F.mapLoose X.fstLoose, F.mapLoose X.sndLoose, F.mapLoose X.thdLoose⟩
  map φ := ⟨F.map φ.f₀, F.map φ.f₁, F.map φ.f₂, F.map φ.f₃,
    F.mapCell φ.fstCell, F.mapCell φ.sndCell, F.mapCell φ.thdCell⟩
  map_id X := LooseArrow.ComposableTriple.Hom.ext (F.map_id X.obj₀) (F.map_id X.obj₁)
    (F.map_id X.obj₂) (F.map_id X.obj₃) (by simp) (by simp) (by simp)
  map_comp φ ψ := LooseArrow.ComposableTriple.Hom.ext (F.map_comp φ.f₀ ψ.f₀)
    (F.map_comp φ.f₁ ψ.f₁) (F.map_comp φ.f₂ ψ.f₂) (F.map_comp φ.f₃ ψ.f₃)
    (by simp) (by simp) (by simp)

@[simp]
theorem mapComposableTriple_obj (F : PrelaxDoubleFunctor D E)
    (X : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    F.mapComposableTriple.obj X =
      ⟨F.obj X.obj₀, F.obj X.obj₁, F.obj X.obj₂, F.obj X.obj₃,
        F.mapLoose X.fstLoose, F.mapLoose X.sndLoose, F.mapLoose X.thdLoose⟩ :=
  (rfl)

@[simp]
theorem mapComposableTriple_map (F : PrelaxDoubleFunctor D E)
    {X Y : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    F.mapComposableTriple.map φ =
      ⟨F.map φ.f₀, F.map φ.f₁, F.map φ.f₂, F.map φ.f₃,
        F.mapCell φ.fstCell, F.mapCell φ.sndCell, F.mapCell φ.thdCell⟩ :=
  (rfl)

@[simp]
theorem id_mapComposableTriple :
    (id D).mapComposableTriple = 𝟭 (LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D) :=
  rfl

@[simp]
theorem comp_mapComposableTriple (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    (F.comp G).mapComposableTriple = F.mapComposableTriple ⋙ G.mapComposableTriple :=
  rfl

private theorem hom_cell_heq_of_eq {X Y : LooseArrow D} {φ ψ : X ⟶ Y} (h : φ = ψ) :
    φ.cell ≍ ψ.cell := by
  cases h; rfl

private theorem looseArrow_hom_heq {X X' Y Y' : LooseArrow D} (hX : X = X') (hY : Y = Y')
    {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (hl : φ.left ≍ ψ.left) (hr : φ.right ≍ ψ.right)
    (hc : φ.cell ≍ ψ.cell) : φ ≍ ψ := by
  subst hX hY
  exact heq_of_eq (LooseArrow.Hom.ext' (eq_of_heq hl) (eq_of_heq hr) hc)

private theorem ofLooseArrow_mapCell_left (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    let e₁ : F₁.obj ⟨a, b, m⟩ = ⟨F₀.obj a, F₀.obj b, (F₁.obj ⟨a, b, m⟩).loose.cast
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)⟩ :=
      LooseArrow.ext' (Y := ⟨F₀.obj a, F₀.obj b, (F₁.obj ⟨a, b, m⟩).loose.cast
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)⟩)
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)
        (Loose.cast_heq _ _ _).symm
    let e₂ : F₁.obj ⟨c, d, n⟩ = ⟨F₀.obj c, F₀.obj d, (F₁.obj ⟨c, d, n⟩).loose.cast
        (Functor.congr_obj hsrc ⟨c, d, n⟩) (Functor.congr_obj htgt ⟨c, d, n⟩)⟩ :=
      LooseArrow.ext' (Y := ⟨F₀.obj c, F₀.obj d, (F₁.obj ⟨c, d, n⟩).loose.cast
        (Functor.congr_obj hsrc ⟨c, d, n⟩) (Functor.congr_obj htgt ⟨c, d, n⟩)⟩)
        (Functor.congr_obj hsrc ⟨c, d, n⟩) (Functor.congr_obj htgt ⟨c, d, n⟩)
        (Loose.cast_heq _ _ _).symm
    (eqToHom e₁.symm ≫ F₁.map (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
      eqToHom e₂).left = F₀.map f := by
  intro e₁ e₂
  have h : (F₁.map (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩)).left =
      eqToHom (Functor.congr_obj hsrc ⟨a, b, m⟩) ≫ F₀.map f ≫
        eqToHom (Functor.congr_obj hsrc ⟨c, d, n⟩).symm :=
    Functor.congr_hom hsrc (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩)
  rw [LooseArrow.comp_left, LooseArrow.comp_left, LooseArrow.eqToHom_left,
    LooseArrow.eqToHom_left]
  dsimp only [PseudoDoubleCategory.src_obj, Functor.comp_obj] at h ⊢
  rw [h]
  exact eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))

private theorem ofLooseArrow_mapCell_right (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    let e₁ : F₁.obj ⟨a, b, m⟩ = ⟨F₀.obj a, F₀.obj b, (F₁.obj ⟨a, b, m⟩).loose.cast
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)⟩ :=
      LooseArrow.ext' (Y := ⟨F₀.obj a, F₀.obj b, (F₁.obj ⟨a, b, m⟩).loose.cast
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)⟩)
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)
        (Loose.cast_heq _ _ _).symm
    let e₂ : F₁.obj ⟨c, d, n⟩ = ⟨F₀.obj c, F₀.obj d, (F₁.obj ⟨c, d, n⟩).loose.cast
        (Functor.congr_obj hsrc ⟨c, d, n⟩) (Functor.congr_obj htgt ⟨c, d, n⟩)⟩ :=
      LooseArrow.ext' (Y := ⟨F₀.obj c, F₀.obj d, (F₁.obj ⟨c, d, n⟩).loose.cast
        (Functor.congr_obj hsrc ⟨c, d, n⟩) (Functor.congr_obj htgt ⟨c, d, n⟩)⟩)
        (Functor.congr_obj hsrc ⟨c, d, n⟩) (Functor.congr_obj htgt ⟨c, d, n⟩)
        (Loose.cast_heq _ _ _).symm
    (eqToHom e₁.symm ≫ F₁.map (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
      eqToHom e₂).right = F₀.map g := by
  intro e₁ e₂
  have h : (F₁.map (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩)).right =
      eqToHom (Functor.congr_obj htgt ⟨a, b, m⟩) ≫ F₀.map g ≫
        eqToHom (Functor.congr_obj htgt ⟨c, d, n⟩).symm :=
    Functor.congr_hom htgt (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩)
  rw [LooseArrow.comp_right, LooseArrow.comp_right, LooseArrow.eqToHom_right,
    LooseArrow.eqToHom_right]
  dsimp only [PseudoDoubleCategory.tgt_obj, Functor.comp_obj] at h ⊢
  rw [h]
  exact eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))

private theorem ofLooseArrow_mapCell_id (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {a b : D} (m : Loose a b) :
    let e : F₁.obj ⟨a, b, m⟩ = ⟨F₀.obj a, F₀.obj b, (F₁.obj ⟨a, b, m⟩).loose.cast
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)⟩ :=
      LooseArrow.ext' (Y := ⟨F₀.obj a, F₀.obj b, (F₁.obj ⟨a, b, m⟩).loose.cast
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)⟩)
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)
        (Loose.cast_heq _ _ _).symm
    ∀ (hl : (eqToHom e.symm ≫
        F₁.map (⟨𝟙 a, 𝟙 b, cellId m⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a, b, m⟩) ≫
        eqToHom e).left = F₀.map (𝟙 a))
      (hr : (eqToHom e.symm ≫
        F₁.map (⟨𝟙 a, 𝟙 b, cellId m⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a, b, m⟩) ≫
        eqToHom e).right = F₀.map (𝟙 b)),
      ((eqToHom e.symm ≫ F₁.map (⟨𝟙 a, 𝟙 b, cellId m⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a, b, m⟩) ≫
        eqToHom e).cell).cast hl hr =
        (cellId ((F₁.obj ⟨a, b, m⟩).loose.cast (Functor.congr_obj hsrc ⟨a, b, m⟩)
          (Functor.congr_obj htgt ⟨a, b, m⟩))).cast (F₀.map_id a).symm (F₀.map_id b).symm := by
  intro e hl hr
  have hm : (⟨𝟙 a, 𝟙 b, cellId m⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a, b, m⟩) =
      𝟙 (⟨a, b, m⟩ : LooseArrow D) := rfl
  have hid : eqToHom e.symm ≫ F₁.map (⟨𝟙 a, 𝟙 b, cellId m⟩ :
      (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a, b, m⟩) ≫ eqToHom e = 𝟙 _ := by
    rw [hm, F₁.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  exact (Cell.cast_eq_iff_heq _ _ _ _).mpr
    ((hom_cell_heq_of_eq hid).trans (Cell.cast_heq _ _ _).symm)

private theorem ofLooseArrowObjEq (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {x y : D} (k : Loose x y) :
    F₁.obj ⟨x, y, k⟩ = ⟨F₀.obj x, F₀.obj y, (F₁.obj ⟨x, y, k⟩).loose.cast
      (Functor.congr_obj hsrc ⟨x, y, k⟩) (Functor.congr_obj htgt ⟨x, y, k⟩)⟩ :=
  LooseArrow.ext' (Y := ⟨F₀.obj x, F₀.obj y, (F₁.obj ⟨x, y, k⟩).loose.cast
    (Functor.congr_obj hsrc ⟨x, y, k⟩) (Functor.congr_obj htgt ⟨x, y, k⟩)⟩)
    (Functor.congr_obj hsrc ⟨x, y, k⟩) (Functor.congr_obj htgt ⟨x, y, k⟩)
    (Loose.cast_heq _ _ _).symm

private theorem ofLooseArrow_mapCell_vcomp_hom_eq (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} (α : Cell m n f g) (β : Cell n p f' g') :
    let em := ofLooseArrowObjEq F₀ F₁ hsrc htgt m
    let en := ofLooseArrowObjEq F₀ F₁ hsrc htgt n
    let ep := ofLooseArrowObjEq F₀ F₁ hsrc htgt p
    eqToHom em.symm ≫ F₁.map (⟨f ≫ f', g ≫ g', vcomp α β rfl rfl⟩ :
        (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩) ≫ eqToHom ep =
      (eqToHom em.symm ≫ F₁.map (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
        eqToHom en) ≫
      (eqToHom en.symm ≫ F₁.map (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩) ≫
        eqToHom ep) := by
  have h : ((⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
        (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩)) =
      (⟨f ≫ f', g ≫ g', vcomp α β rfl rfl⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩) :=
    LooseArrow.hom_ext rfl rfl (by simp)
  rw [← h, F₁.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem ofLooseArrow_mapCell_vcomp (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} (α : Cell m n f g) (β : Cell n p f' g')
    (hl₁ : (eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt m).symm ≫
        F₁.map (⟨f ≫ f', g ≫ g', vcomp α β rfl rfl⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩) ≫
        eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt p)).left = F₀.map (f ≫ f'))
    (hr₁ : (eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt m).symm ≫
        F₁.map (⟨f ≫ f', g ≫ g', vcomp α β rfl rfl⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩) ≫
        eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt p)).right = F₀.map (g ≫ g'))
    (hl₂ : (eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt m).symm ≫
        F₁.map (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
        eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt n)).left = F₀.map f)
    (hr₂ : (eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt m).symm ≫
        F₁.map (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
        eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt n)).right = F₀.map g)
    (hl₃ : (eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt n).symm ≫
        F₁.map (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩) ≫
        eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt p)).left = F₀.map f')
    (hr₃ : (eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt n).symm ≫
        F₁.map (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩) ≫
        eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt p)).right = F₀.map g') :
    ((eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt m).symm ≫
        F₁.map (⟨f ≫ f', g ≫ g', vcomp α β rfl rfl⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩) ≫
        eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt p)).cell).cast hl₁ hr₁ =
      vcomp
        (((eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt m).symm ≫
          F₁.map (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
          eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt n)).cell).cast hl₂ hr₂)
        (((eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt n).symm ≫
          F₁.map (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩) ≫
          eqToHom (ofLooseArrowObjEq F₀ F₁ hsrc htgt p)).cell).cast hl₃ hr₃)
        (F₀.map_comp f f').symm (F₀.map_comp g g').symm := by
  refine (Cell.cast_eq_iff_heq _ _ _ _).mpr ((hom_cell_heq_of_eq
    (ofLooseArrow_mapCell_vcomp_hom_eq F₀ F₁ hsrc htgt α β)).trans ?_)
  rw [LooseArrow.comp_cell, PseudoDoubleCategory.vcomp_cast]
  exact PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _

/-- Reconstruct a prelax double functor from a tight functor `F₀` and a loose-arrow functor `F₁`
commuting strictly with `src` and `tgt`. -/
-- Exposed so `toFunctor`, `obj`, `map`, and `mapLoose` reduce definitionally in downstream types.
@[expose] def ofLooseArrow (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀) :
    PrelaxDoubleFunctor D E where
  toFunctor := F₀
  mapLoose {a b} m := (F₁.obj ⟨a, b, m⟩).loose.cast
    (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)
  mapCell {a b c d m n f g} α :=
    ((eqToHom (LooseArrow.ext' (Y := ⟨F₀.obj a, F₀.obj b, (F₁.obj ⟨a, b, m⟩).loose.cast
          (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)⟩)
          (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩)
          (Loose.cast_heq _ _ _).symm).symm ≫
        F₁.map (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
        eqToHom (LooseArrow.ext' (Y := ⟨F₀.obj c, F₀.obj d, (F₁.obj ⟨c, d, n⟩).loose.cast
          (Functor.congr_obj hsrc ⟨c, d, n⟩) (Functor.congr_obj htgt ⟨c, d, n⟩)⟩)
          (Functor.congr_obj hsrc ⟨c, d, n⟩) (Functor.congr_obj htgt ⟨c, d, n⟩)
          (Loose.cast_heq _ _ _).symm)).cell).cast
      (by exact ofLooseArrow_mapCell_left F₀ F₁ hsrc htgt α)
      (by exact ofLooseArrow_mapCell_right F₀ F₁ hsrc htgt α)
  mapCell_id {a b} m := by exact ofLooseArrow_mapCell_id F₀ F₁ hsrc htgt m _ _
  mapCell_vcomp {a b c d e e' m n p f g f' g' f'' g''} α β hf hg := by
    subst hf hg
    exact ofLooseArrow_mapCell_vcomp F₀ F₁ hsrc htgt α β _ _ _ _ _ _

@[simp]
theorem ofLooseArrow_toFunctor (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀) :
    (ofLooseArrow F₀ F₁ hsrc htgt).toFunctor = F₀ :=
  (rfl)

@[simp]
theorem ofLooseArrow_mapLoose (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {a b : D} (m : Loose a b) :
    (ofLooseArrow F₀ F₁ hsrc htgt).mapLoose m =
      (F₁.obj ⟨a, b, m⟩).loose.cast
        (Functor.congr_obj hsrc ⟨a, b, m⟩) (Functor.congr_obj htgt ⟨a, b, m⟩) :=
  (rfl)

private theorem hom_cell_heq_of_heq {X X' Y Y' : LooseArrow D} (hX : X = X') (hY : Y = Y')
    {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (h : φ ≍ ψ) :
    φ.cell ≍ ψ.cell := by
  subst hX hY
  cases eq_of_heq h
  rfl

@[simp]
theorem ofLooseArrow_mapLooseArrow (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀) :
    (ofLooseArrow F₀ F₁ hsrc htgt).mapLooseArrow = F₁ := by
  let hobj (Z : LooseArrow D) :
      (ofLooseArrow F₀ F₁ hsrc htgt).mapLooseArrow.obj Z = F₁.obj Z :=
    (LooseArrow.ext' (Y := ⟨F₀.obj Z.src, F₀.obj Z.tgt,
        (ofLooseArrow F₀ F₁ hsrc htgt).mapLoose Z.loose⟩)
      (Functor.congr_obj hsrc Z) (Functor.congr_obj htgt Z)
      (Loose.cast_heq _ _ _).symm).symm
  refine Functor.hext hobj (fun X Y φ => ?_)
  refine looseArrow_hom_heq (hobj X) (hobj Y) ?_ ?_ ?_
  · have h := Functor.congr_hom hsrc φ
    simp only [Functor.comp_map, PseudoDoubleCategory.src_map] at h
    dsimp only [mapLooseArrow_map, ofLooseArrow]
    rw [h]
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  · have h := Functor.congr_hom htgt φ
    simp only [Functor.comp_map, PseudoDoubleCategory.tgt_map] at h
    dsimp only [mapLooseArrow_map, ofLooseArrow]
    rw [h]
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  · dsimp only [mapLooseArrow_map, ofLooseArrow]
    refine (Cell.cast_heq _ _ _).trans ?_
    exact hom_cell_heq_of_heq (hobj X) (hobj Y)
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

@[simp]
theorem ofLooseArrow_self (F : PrelaxDoubleFunctor D E) :
    ofLooseArrow F.toFunctor F.mapLooseArrow F.mapLooseArrow_comp_src F.mapLooseArrow_comp_tgt =
      F := by
  refine hext rfl (fun {a b} m => ?_) (fun {a b c d m n f g} α => ?_)
  · rw [ofLooseArrow_mapLoose]
    exact Loose.cast_heq _ _ _
  · dsimp only [ofLooseArrow]
    refine (Cell.cast_heq _ _ _).trans ?_
    exact hom_cell_heq_of_heq
      (LooseArrow.ext' (X := ⟨F.obj a, F.obj b, (ofLooseArrow F.toFunctor F.mapLooseArrow
          F.mapLooseArrow_comp_src F.mapLooseArrow_comp_tgt).mapLoose m⟩)
        (Y := F.mapLooseArrow.obj ⟨a, b, m⟩) rfl rfl (by
          dsimp only [ofLooseArrow]
          exact Loose.cast_heq _ _ _))
      (LooseArrow.ext' (X := ⟨F.obj c, F.obj d, (ofLooseArrow F.toFunctor F.mapLooseArrow
          F.mapLooseArrow_comp_src F.mapLooseArrow_comp_tgt).mapLoose n⟩)
        (Y := F.mapLooseArrow.obj ⟨c, d, n⟩) rfl rfl (by
          dsimp only [ofLooseArrow]
          exact Loose.cast_heq _ _ _))
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

@[simp]
theorem id_comp (F : PrelaxDoubleFunctor D E) : (id D).comp F = F :=
  hext (Functor.id_comp _) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp]
theorem comp_id (F : PrelaxDoubleFunctor D E) : F.comp (id E) = F :=
  hext (Functor.comp_id _) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem comp_assoc (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K)
    (H : PrelaxDoubleFunctor K L) : (F.comp G).comp H = F.comp (G.comp H) :=
  hext (Functor.assoc _ _ _) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

end

end PrelaxDoubleFunctor

end TauCeti
