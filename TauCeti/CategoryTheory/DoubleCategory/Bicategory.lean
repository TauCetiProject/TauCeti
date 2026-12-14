/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.CatEnriched
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Pasting

/-!
# The globular strict bicategories of a double category

The horizontal edges and horizontal globular cells of a strict double category form a strict
bicategory. Its whiskering operations are horizontal pastings with identity cells; its
associators and unitors are induced by the equalities in the horizontal edge category.
Interchange supplies the exchange law. Applying the construction to the transpose gives the
vertical strict bicategory, with globular cells read from left to right.

Mathlib's `CatEnriched` construction supplies the `Bicategory` and `Bicategory.Strict`
instances from the globular hom-categories and horizontal pasting. Object wrappers keep the
two directions separate from the explicitly supplied edge category structures.
`StrictDoubleFunctor.mapHorizontalBicategory` sends a strict double functor to a strict
pseudofunctor, including its action on globular cells and coherence maps.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; arXiv:2506.23651, Definitions 3.1–3.3.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

/-- The objects of the horizontal globular bicategory of `D`. Its 1-cells are horizontal
edges and its 2-cells are horizontal globular cells. -/
@[ext]
structure HorizontalBicategory (D : StrictDoubleCategory.{s} O H V) where
  /-- The underlying object of the double category. -/
  obj : O

namespace HorizontalBicategory

open HorizontalGlobular

/-- Horizontal globular hom-categories, enriched over categories by horizontal pasting. -/
instance : EnrichedCategory Cat.{s, h} D.HorizontalBicategory where
  Hom a b := Cat.of (D.HorizontalGlobular a.obj b.obj)
  id a := (Cat.fromChosenTerminalEquiv.symm
    (⟨edgeId H a.obj⟩ : D.HorizontalGlobular a.obj a.obj)).toCatHom
  comp _ _ _ := D.hCompFunctor.toCatHom
  id_comp a b := by
    apply Cat.Hom.ext
    -- Compute the terminal-category insertion before dependent functor extensionality.
    change D.hWhiskerLeft (edgeId H a.obj) = 𝟭 (D.HorizontalGlobular a.obj b.obj)
    refine CategoryTheory.Functor.ext
      (fun f ↦ HorizontalGlobular.ext (Category.id_comp (self := H) f.edge)) ?_
    intro f g α
    apply HorizontalGlobular.hom_ext
    rw [eqToHom_comp_eqToHom_cell]
    simp
  comp_id a b := by
    apply Cat.Hom.ext
    -- Compute the terminal-category insertion before dependent functor extensionality.
    change D.hWhiskerRight (edgeId H b.obj) = 𝟭 (D.HorizontalGlobular a.obj b.obj)
    refine CategoryTheory.Functor.ext
      (fun f ↦ HorizontalGlobular.ext (Category.comp_id (self := H) f.edge)) ?_
    intro f g α
    apply HorizontalGlobular.hom_ext
    rw [eqToHom_comp_eqToHom_cell]
    simp
  assoc a b c d := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun f ↦ HorizontalGlobular.ext
      (Category.assoc (self := H) f.1.edge f.2.1.edge f.2.2.edge)) ?_
    intro f g α
    apply HorizontalGlobular.hom_ext
    rw [eqToHom_comp_eqToHom_cell]
    -- Compute Cat's product associator and composition bifunctors at the cell level.
    change D.hComp (D.hComp α.1.cell α.2.1.cell) α.2.2.cell =
      (D.hComp α.1.cell (D.hComp α.2.1.cell α.2.2.cell)).cast _ _ rfl rfl
    exact D.hComp_assoc _ _ _

instance : CategoryStruct D.HorizontalBicategory where
  Hom a b := D.HorizontalGlobular a.obj b.obj
  id a := ⟨edgeId H a.obj⟩
  comp f g := ⟨edgeComp H f.edge g.edge⟩

instance homCategory (a b : D.HorizontalBicategory) : Category.{s} (a ⟶ b) :=
  D.instCategoryHorizontalGlobular a.obj b.obj

/-- Horizontal globular cells form the strict bicategory of the Cat-enriched structure. -/
instance : Bicategory.{s, h} D.HorizontalBicategory :=
  -- Keep edge and hom-category projections computable in boundary-indexed cell formulas.
  { (inferInstanceAs (Bicategory (CatEnriched D.HorizontalBicategory)) :
      Bicategory D.HorizontalBicategory) with
    toCategoryStruct := inferInstance
    homCategory := homCategory D }

/-- The coherence maps are induced by the strict edge-category laws. -/
instance : Bicategory.Strict D.HorizontalBicategory :=
  inferInstanceAs (Bicategory.Strict (CatEnriched D.HorizontalBicategory))

variable {D} {a b c d : D.HorizontalBicategory}

@[simp]
theorem id_edge (a : D.HorizontalBicategory) : (𝟙 a : a ⟶ a).edge = edgeId H a.obj :=
  rfl

@[simp]
theorem comp_edge (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).edge = edgeComp H f.edge g.edge :=
  rfl

open scoped Bicategory

/-- Left whiskering is horizontal pasting with a vertical identity cell. -/
@[simp]
theorem whiskerLeft_cell (f : a ⟶ b) {g h : b ⟶ c} (α : g ⟶ h) :
    (f ◁ α).cell = D.hComp (D.vId f.edge) α.cell :=
  (rfl)

/-- Right whiskering is horizontal pasting with a vertical identity cell. -/
@[simp]
theorem whiskerRight_cell {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    (α ▷ h).cell = D.hComp α.cell (D.vId h.edge) :=
  (rfl)

/-- Horizontal pasting of globular cells is horizontal composition in the associated
bicategory. -/
@[simp]
theorem hComp_cell {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    (α ▷ g ≫ f' ◁ β).cell = D.hComp α.cell β.cell := by
  erw [HorizontalGlobular.comp_cell]
  simp only [whiskerRight_cell, whiskerLeft_cell,
    D.interchange, D.vComp_vId, D.vId_vComp, hComp_cast_cast, Cell.cast_cast]
  rfl

end HorizontalBicategory

open scoped Bicategory in
/-- Pasting invertible globular cells is right whiskering followed by left whiskering
in the horizontal bicategory. -/
theorem hCompIso_hom_eq_whisker {a b c : D.HorizontalBicategory}
    {p p' : a ⟶ b} {q q' : b ⟶ c} (e : p ≅ p') (e' : q ≅ q') :
    (D.hCompIso e e').hom = e.hom ▷ q ≫ p' ◁ e'.hom := by
  apply HorizontalGlobular.hom_ext
  exact (D.hCompIso_hom_cell e e').trans
    (HorizontalBicategory.hComp_cell e.hom e'.hom).symm

/-- The vertical globular bicategory, obtained by applying the horizontal construction to the
transpose. Its 2-cells are read from left to right and composed by horizontal pasting in `D`. -/
abbrev VerticalBicategory := D.transpose.HorizontalBicategory

namespace VerticalBicategory

open scoped Bicategory

variable {D} {a b c : D.VerticalBicategory}

/-- Left whiskering of vertical globular cells pastes a horizontal identity cell above them. -/
@[simp high]
theorem whiskerLeft_cell (f : a ⟶ b) {g h : b ⟶ c} (α : g ⟶ h) :
    (f ◁ α).cell = D.vComp (D.hId f.edge) α.cell :=
  (HorizontalBicategory.whiskerLeft_cell f α).trans
    (DoubleCategoryStruct.transpose_hComp D.toDoubleCategoryStruct _ _)

/-- Right whiskering of vertical globular cells pastes a horizontal identity cell below them. -/
@[simp high]
theorem whiskerRight_cell {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    (α ▷ h).cell = D.vComp α.cell (D.hId h.edge) :=
  (HorizontalBicategory.whiskerRight_cell α h).trans
    (DoubleCategoryStruct.transpose_hComp D.toDoubleCategoryStruct _ _)

end VerticalBicategory

end TauCeti.StrictDoubleCategory

namespace TauCeti.StrictDoubleFunctor

open CategoryTheory TauCeti.StrictDoubleCategory TauCeti.DoubleCategoryStruct
open scoped Bicategory

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁} {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

/-- A strict double functor induces a strict pseudofunctor of horizontal globular bicategories.
It acts on objects, horizontal edges and globular cells by their double-functor maps. -/
-- Exposure lets the object and edge maps compute in mapped-cell types.
@[expose]
def mapHorizontalBicategory (F : StrictDoubleFunctor D₁ D₂) :
    StrictPseudofunctor D₁.HorizontalBicategory D₂.HorizontalBicategory :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨F.obj a.obj⟩
    map f := ⟨F.hMap f.edge⟩
    map₂ {a b} {_ _} α := (F.horizontalGlobularFunctor a.obj b.obj).map α
    map₂_id f := (F.horizontalGlobularFunctor _ _).map_id f
    map₂_comp α β := (F.horizontalGlobularFunctor _ _).map_comp α β
    map_id a := HorizontalGlobular.ext (F.hMap_id a.obj)
    map_comp f g := HorizontalGlobular.ext (F.hMap_comp f.edge g.edge)
    map₂_whisker_left f _ _ α := by
      dsimp only [horizontalGlobularFunctor]
      apply HorizontalGlobular.hom_ext
      rw [HorizontalGlobular.eqToHom_comp_eqToHom_cell,
        HorizontalBicategory.whiskerLeft_cell, HorizontalBicategory.whiskerLeft_cell]
      have hid := congrArg HorizontalGlobular.Hom.cell
        ((F.horizontalGlobularFunctor _ _).map_id f)
      dsimp only [horizontalGlobularFunctor, HorizontalGlobular.id_cell] at hid
      rw [← hid]
      simp only [map_hComp, hComp_cast_cast, Cell.cast_cast]
    map₂_whisker_right α g := by
      dsimp only [horizontalGlobularFunctor]
      apply HorizontalGlobular.hom_ext
      rw [HorizontalGlobular.eqToHom_comp_eqToHom_cell,
        HorizontalBicategory.whiskerRight_cell, HorizontalBicategory.whiskerRight_cell]
      have hid := congrArg HorizontalGlobular.Hom.cell
        ((F.horizontalGlobularFunctor _ _).map_id g)
      dsimp only [horizontalGlobularFunctor, HorizontalGlobular.id_cell] at hid
      rw [← hid]
      simp only [map_hComp, hComp_cast_cast, Cell.cast_cast] }

@[simp]
theorem mapHorizontalBicategory_obj_obj (F : StrictDoubleFunctor D₁ D₂)
    (a : D₁.HorizontalBicategory) :
    (F.mapHorizontalBicategory.obj a).obj = F.obj a.obj :=
  (rfl)

@[simp]
theorem mapHorizontalBicategory_map_edge (F : StrictDoubleFunctor D₁ D₂)
    {a b : D₁.HorizontalBicategory} (f : a ⟶ b) :
    (F.mapHorizontalBicategory.map f).edge = F.hMap f.edge :=
  (rfl)

/-- The induced 2-cell map is the existing functor on horizontal globular hom-categories. -/
theorem mapHorizontalBicategory_map₂ (F : StrictDoubleFunctor D₁ D₂)
    {a b : D₁.HorizontalBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    F.mapHorizontalBicategory.map₂ α = (F.horizontalGlobularFunctor a.obj b.obj).map α :=
  (rfl)

@[simp]
theorem mapHorizontalBicategory_map₂_cell (F : StrictDoubleFunctor D₁ D₂)
    {a b : D₁.HorizontalBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (F.mapHorizontalBicategory.map₂ α).cell =
      (F.map α.cell).cast rfl rfl (F.vMap_id a.obj) (F.vMap_id b.obj) :=
  (horizontalGlobularFunctor_map_cell F α)

/-- A 2-cell mapped by `F.mapHorizontalBicategory` agrees heterogeneously with a target
2-cell between equal 1-cells if and only if their underlying double-category cells agree
heterogeneously. -/
theorem mapHorizontalBicategory_map₂_heq_iff (F : StrictDoubleFunctor D₁ D₂)
    {a b : D₁.HorizontalBicategory} {f g : a ⟶ b} {α : f ⟶ g}
    {f' g' : F.mapHorizontalBicategory.obj a ⟶ F.mapHorizontalBicategory.obj b} {β : f' ⟶ g'}
    (hf : F.mapHorizontalBicategory.map f = f') (hg : F.mapHorizontalBicategory.map g = g') :
    F.mapHorizontalBicategory.map₂ α ≍ β ↔ F.map α.cell ≍ β.cell := by
  subst hf hg
  simp only [heq_eq_eq]
  constructor
  · rintro rfl
    rw [mapHorizontalBicategory_map₂_cell]
    exact (Cell.cast_heq ..).symm
  · intro h
    apply HorizontalGlobular.hom_ext
    rw [mapHorizontalBicategory_map₂_cell]
    exact eq_of_heq ((Cell.cast_heq ..).trans h)

/-- If a strict double functor sends the forward cell of a horizontal globular isomorphism to
that of another with matching horizontal boundaries, then it sends the inverse cell to the
other's inverse cell. -/
theorem map_horizontalIso_inv_heq (F : StrictDoubleFunctor D₁ D₂) {a b : O₁}
    {p₁ q₁ : Edge H₁ a b} {p₂ q₂ : Edge H₂ (F.obj a) (F.obj b)}
    (e₁ : D₁.HorizontalIso p₁ q₁) (e₂ : D₂.HorizontalIso p₂ q₂)
    (hp : F.hMap p₁ = p₂) (hq : F.hMap q₁ = q₂)
    (hhom : F.map e₁.hom.cell ≍ e₂.hom.cell) :
    F.map e₁.inv.cell ≍ e₂.inv.cell := by
  subst hp hq
  have hhom' : ((F.horizontalGlobularFunctor a b).mapIso e₁).hom = e₂.hom :=
    eq_of_heq ((F.mapHorizontalBicategory_map₂_heq_iff (a := ⟨a⟩) (b := ⟨b⟩) rfl rfl).2 hhom)
  exact (F.mapHorizontalBicategory_map₂_heq_iff (a := ⟨a⟩) (b := ⟨b⟩) rfl rfl).1
    (heq_of_eq ((Iso.inv_eq_inv ((F.horizontalGlobularFunctor a b).mapIso e₁) e₂).2 hhom'))

/-- The identity double functor induces the identity strict pseudofunctor. -/
@[simp]
theorem id_mapHorizontalBicategory :
    (StrictDoubleFunctor.id D₁).mapHorizontalBicategory =
      StrictPseudofunctor.id D₁.HorizontalBicategory := by
  rfl

/-- The induced strict pseudofunctor preserves composition of double functors. -/
@[simp]
theorem comp_mapHorizontalBicategory {O₃ : Type u₃} {H₃ : Category.{h₃} O₃}
    {V₃ : Category.{v₃} O₃} {D₃ : StrictDoubleCategory.{s₃} O₃ H₃ V₃}
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₃) :
    (F.comp G).mapHorizontalBicategory =
      F.mapHorizontalBicategory.comp G.mapHorizontalBicategory := by
  -- Compute the object and edge maps before comparing the dependent bundled data.
  dsimp only [mapHorizontalBicategory, StrictDoubleFunctor.comp,
    StrictPseudofunctor.mk'', StrictPseudofunctor.comp,
    StrictlyUnitaryPseudofunctor.comp, Pseudofunctor.comp, PrelaxFunctor.comp,
    PrelaxFunctorStruct.comp, horizontalGlobularFunctor]
  congr 3 <;> try exact proof_irrel_heq _ _
  · dsimp only [Prefunctor.comp]
    congr 2
    funext a b f g α
    apply HorizontalGlobular.hom_ext
    simp
  · funext a
    rw [PrelaxFunctor.map₂Iso_eqToIso]
    exact (eqToIso_trans _ _).symm
  · funext a b c f g
    rw [PrelaxFunctor.map₂Iso_eqToIso]
    exact (eqToIso_trans _ _).symm

end TauCeti.StrictDoubleFunctor

namespace CategoryTheory.StrictPseudofunctor

open TauCeti TauCeti.StrictDoubleCategory TauCeti.DoubleCategoryStruct
open scoped Bicategory

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁} {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

/-- A strict 2-functor on horizontal globular bicategories preserves horizontal pasting,
with the boundary transport supplied by its strict composition law. -/
@[simp]
theorem map_hComp_cell (F : StrictPseudofunctor D₁.HorizontalBicategory D₂.HorizontalBicategory)
    {a b c : D₁.HorizontalBicategory} {p r : a ⟶ b} {q t : b ⟶ c}
    (α : p ⟶ r) (β : q ⟶ t) :
    (F.map₂ (⟨D₁.hComp α.cell β.cell⟩ : p ≫ q ⟶ r ≫ t)).cell =
      (D₂.hComp (F.map₂ α).cell (F.map₂ β).cell).cast
        (congrArg (HorizontalGlobular.edge (D := D₂)) (F.map_comp p q)).symm
        (congrArg (HorizontalGlobular.edge (D := D₂)) (F.map_comp r t)).symm rfl rfl := by
  have h := F.map₂_comp (α ▷ q) (r ◁ β)
  rw [F.map₂_whisker_right, F.map₂_whisker_left] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
  rw [← Category.assoc (F.map₂ α ▷ _) (_ ◁ F.map₂ β)] at h
  have hc := congrArg HorizontalGlobular.Hom.cell h
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell, HorizontalBicategory.hComp_cell] at hc
  rw [HorizontalGlobular.hom_ext (HorizontalBicategory.hComp_cell α β)] at hc
  exact hc

end CategoryTheory.StrictPseudofunctor
