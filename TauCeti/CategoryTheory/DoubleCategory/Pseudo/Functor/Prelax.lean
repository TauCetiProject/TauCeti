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

@[simp]
theorem id_comp (F : PrelaxDoubleFunctor D E) : (id D).comp F = F :=
  hext (Functor.id_comp _) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp]
theorem comp_id (F : PrelaxDoubleFunctor D E) : F.comp (id E) = F :=
  hext (Functor.comp_id _) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem comp_assoc (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K)
    (H : PrelaxDoubleFunctor K L) : (F.comp G).comp H = F.comp (G.comp H) :=
  hext (Functor.assoc _ _ _) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- Mapping a unit-pasting equation commutes with a natural family of unit comparisons.
The supplied frame equalities allow either boundary to be an identity. -/
theorem mapCell_unit_pasting (F : PrelaxDoubleFunctor D E)
    (η : ∀ a, Globular (looseId (F.obj a)) (F.mapLoose (looseId a)))
    (hη : ∀ {a a'} (t : a ⟶ a'),
      vcomp (unitCell (F.map t)) (η a') (Category.comp_id _) (Category.comp_id _) =
        vcomp (η a) (F.mapCell (unitCell t)) (Category.id_comp _) (Category.id_comp _))
    {a a' b c b' c' : D} {m : Loose b c} {n : Loose b' c'}
    {f : a ⟶ b} {g : a ⟶ c} {f' : a' ⟶ b'} {g' : a' ⟶ c'}
    {h : b ⟶ b'} {k : c ⟶ c'} {t : a ⟶ a'}
    (u : Cell (looseId a) m f g) (u' : Cell (looseId a') n f' g') (α : Cell m n h k)
    {l : a ⟶ b'} {j : a ⟶ c'}
    (hf : f ≫ h = l) (hg : g ≫ k = j) (hf' : t ≫ f' = l) (hg' : t ≫ g' = j)
    (hu : vcomp u α hf hg = vcomp (unitCell t) u' hf' hg')
    {fF : F.obj a ⟶ F.obj b} {gF : F.obj a ⟶ F.obj c}
    {fF' : F.obj a' ⟶ F.obj b'} {gF' : F.obj a' ⟶ F.obj c'}
    {r : F.obj a ⟶ F.obj b'} {s : F.obj a ⟶ F.obj c'}
    (hfu : 𝟙 (F.obj a) ≫ F.map f = fF) (hgu : 𝟙 (F.obj a) ≫ F.map g = gF)
    (hfu' : 𝟙 (F.obj a') ≫ F.map f' = fF') (hgu' : 𝟙 (F.obj a') ≫ F.map g' = gF')
    (hL : fF ≫ F.map h = r) (hR : gF ≫ F.map k = s)
    (hL' : F.map t ≫ fF' = r) (hR' : F.map t ≫ gF' = s) :
    vcomp (vcomp (η a) (F.mapCell u) hfu hgu) (F.mapCell α) hL hR =
      vcomp (unitCell (F.map t)) (vcomp (η a') (F.mapCell u') hfu' hgu') hL' hR' := by
  have hfF : F.map f = fF := by simpa only [Category.id_comp] using hfu
  have hgF : F.map g = gF := by simpa only [Category.id_comp] using hgu
  have hfF' : F.map f' = fF' := by simpa only [Category.id_comp] using hfu'
  have hgF' : F.map g' = gF' := by simpa only [Category.id_comp] using hgu'
  subst hfF hgF hfF' hgF'
  rw [PseudoDoubleCategory.vcomp_assoc (η a) (F.mapCell u) (F.mapCell α)
      (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map hf))
      (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map hg))
      (hf' := (Category.id_comp _).trans
        (((congrArg F.map hf').symm.trans (F.map_comp _ _)).trans hL'))
      (hg' := (Category.id_comp _).trans
        (((congrArg F.map hg').symm.trans (F.map_comp _ _)).trans hR')),
    ← F.mapCell_vcomp u α hf hg, hu, F.mapCell_vcomp (unitCell t) u' hf' hg',
    ← PseudoDoubleCategory.vcomp_assoc (η a) (F.mapCell (unitCell t)) (F.mapCell u')
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map hf'))
      (hg₂₃ := (F.map_comp _ _).symm.trans (congrArg F.map hg'))
      (hf := hL') (hg := hR'),
    ← hη t,
    PseudoDoubleCategory.vcomp_assoc (unitCell (F.map t)) (η a') (F.mapCell u')
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)]

/-- Vertically composing mapped cells that factor `unitCell f`, sandwiched with natural cancelling
unit comparisons, yields `unitCell (F.map f)`. -/
theorem mapCell_vcomp_eq_unitCell (F : PrelaxDoubleFunctor D E)
    {a b x y : D} {m : Loose x y} {f : a ⟶ b}
    {f₁ : a ⟶ x} {g₁ : a ⟶ y} {f₂ : x ⟶ b} {g₂ : y ⟶ b}
    {ηa : Globular (looseId (F.obj a)) (F.mapLoose (looseId a))}
    {ηb : Globular (looseId (F.obj b)) (F.mapLoose (looseId b))}
    {εb : Globular (F.mapLoose (looseId b)) (looseId (F.obj b))}
    (hη : vcomp (unitCell (F.map f)) ηb (Category.comp_id _) (Category.comp_id _) =
      vcomp ηa (F.mapCell (unitCell f)) (Category.id_comp _) (Category.id_comp _))
    (hε : Globular.comp ηb εb = Globular.id _)
    (u : Cell (looseId a) m f₁ g₁) (c : Cell m (looseId b) f₂ g₂)
    {hf : f₁ ≫ f₂ = f} {hg : g₁ ≫ g₂ = f} (huc : vcomp u c hf hg = unitCell f)
    {f₁' : F.obj a ⟶ F.obj x} {g₁' : F.obj a ⟶ F.obj y}
    {f₂' : F.obj x ⟶ F.obj b} {g₂' : F.obj y ⟶ F.obj b}
    (hf₁ : 𝟙 (F.obj a) ≫ F.map f₁ = f₁') (hg₁ : 𝟙 (F.obj a) ≫ F.map g₁ = g₁')
    (hf₂ : F.map f₂ ≫ 𝟙 (F.obj b) = f₂') (hg₂ : F.map g₂ ≫ 𝟙 (F.obj b) = g₂')
    (hf' : f₁' ≫ f₂' = F.map f) (hg' : g₁' ≫ g₂' = F.map f) :
    vcomp (vcomp ηa (F.mapCell u) hf₁ hg₁) (vcomp (F.mapCell c) εb hf₂ hg₂) hf' hg' =
      unitCell (F.map f) := by
  have hf₁' : F.map f₁ = f₁' := by simpa only [Category.id_comp] using hf₁
  have hg₁' : F.map g₁ = g₁' := by simpa only [Category.id_comp] using hg₁
  have hf₂' : F.map f₂ = f₂' := by simpa only [Category.comp_id] using hf₂
  have hg₂' : F.map g₂ = g₂' := by simpa only [Category.comp_id] using hg₂
  subst hf₁' hg₁' hf₂' hg₂'
  -- Reassociate, collapse `u ≫ c`, slide `η` via `hη`, and cancel `ηb ≫ εb`.
  rw [globular_vcomp_vcomp ηa (F.mapCell u) _
      (by rw [← F.map_comp, hf]) (by rw [← F.map_comp, hg]),
    ← vcomp_vcomp_globular (F.mapCell u) (F.mapCell c) εb
      (by rw [← F.map_comp, hf]) (by rw [← F.map_comp, hg]),
    ← F.mapCell_vcomp u c hf hg, huc,
    ← vcomp_vcomp_globular ηa (F.mapCell (unitCell f)) εb
      (Category.id_comp _) (Category.id_comp _),
    ← hη, vcomp_globular_vcomp (unitCell (F.map f)) ηb εb,
    ← Globular.comp_def, hε, Globular.id_def, PseudoDoubleCategory.vcomp_id]

end

end PrelaxDoubleFunctor

end TauCeti
