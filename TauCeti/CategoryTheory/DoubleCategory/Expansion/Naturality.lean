/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.RepresentedFunctor
public import TauCeti.CategoryTheory.DoubleCategory.Extraction.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Extraction
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Functor

/-!
# Naturality of the expansion and extraction comparisons

The comparison from extraction of an expanded strict double category to the original
double category commutes with every strict double functor. Both the comparison and its
inverse give commuting squares as equalities of full double functors. In particular,
expanding and extracting a double isomorphism recovers it after conjugation by the
comparison isomorphisms.

The reverse comparison, from a strict represented implicit double category to its
expansion after extraction, is natural in represented strict functors as well. When an
object- and edge-fixing strict double isomorphism identifies the extracted double category with
another strict double category `E`, `ImplicitDoubleCategory.Representation.expandIso` packages
the direct identity-boundary comparison with the expansion of `E`.

The cell formulas retain arbitrary boundaries and allow independent object, edge and
cell universes for the source and target double categories.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Corollary 3.14.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

namespace StrictDoubleFunctor

/-- Evaluating singleton boundaries commutes with the expanded square map. -/
@[simp]
theorem expandSquareEquiv_mapSquare (F : StrictDoubleFunctor D₁ D₂)
    {a b c d : O₁} {p : Edge H₁ a b} {q : Edge H₁ c d}
    {l : Edge V₁ a c} {r : Edge V₁ b d} (α : D₁.expand.Square p q l r) :
    D₂.expandSquareEquiv (F.hMap p) (F.hMap q) (F.vMap l) (F.vMap r)
        (F.expand.mapSquare α) = F.map (D₁.expandSquareEquiv p q l r α) := by
  -- Expanded generator maps reduce to the original edge maps under semireducible rewriting.
  erw [D₂.expandSquareEquiv_apply, ImplicitDoubleFunctor.mapSquare_def]
  erw [D₂.expand_cast, F.expand_map, Cell.cast_cast, Cell.cast_cast]
  erw [D₁.expandSquareEquiv_apply, F.map_cast]

/-- Restoring singleton boundaries commutes with the original cell map. -/
@[simp]
theorem expand_mapSquare_expandSquareEquiv_symm (F : StrictDoubleFunctor D₁ D₂)
    {a b c d : O₁} {p : Edge H₁ a b} {q : Edge H₁ c d}
    {l : Edge V₁ a c} {r : Edge V₁ b d} (α : D₁.Cell p q l r) :
    F.expand.mapSquare ((D₁.expandSquareEquiv p q l r).symm α) =
      (D₂.expandSquareEquiv (F.hMap p) (F.hMap q) (F.vMap l) (F.vMap r)).symm
        (F.map α) := by
  apply (D₂.expandSquareEquiv (F.hMap p) (F.hMap q) (F.vMap l) (F.vMap r)).injective
  simp only [expandSquareEquiv_mapSquare, Equiv.apply_symm_apply]

/-- The comparison from extraction after expansion is natural in strict double functors.
This is equality of double functors, including both boundary maps and the cell map. -/
theorem extractExpandIso_hom_naturality (F : StrictDoubleFunctor D₁ D₂) :
    F.expandRepresented.extract.comp D₂.extractExpandIso.hom =
      D₁.extractExpandIso.hom.comp F := by
  refine hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) ?_
  intro a b c d p q l r α
  apply heq_of_eq
  -- Extracted cells are singleton squares; semireducible rewriting identifies the two APIs.
  erw [comp_map, comp_map, extractExpandIso_hom_map, extractExpandIso_hom_map,
    RepresentedImplicitDoubleFunctor.extract_map]
  dsimp only [expandRepresented]
  exact F.expandSquareEquiv_mapSquare α

/-- The inverse comparison is natural as an equality of strict double functors. -/
theorem extractExpandIso_inv_naturality (F : StrictDoubleFunctor D₁ D₂) :
    D₁.extractExpandIso.inv.comp F.expandRepresented.extract =
      F.comp D₂.extractExpandIso.inv := by
  have h := congrArg (fun G ↦ (D₁.extractExpandIso.inv.comp G).comp D₂.extractExpandIso.inv)
    F.extractExpandIso_hom_naturality
  simp only [← comp_assoc] at h
  rw [D₁.extractExpandIso.inv_hom_id, id_comp] at h
  rwa [comp_assoc, D₂.extractExpandIso.hom_inv_id, comp_id] at h

end StrictDoubleFunctor

namespace StrictDoubleIso

/-- Expansion followed by extraction commutes with the comparison double isomorphisms. -/
theorem extractExpandIso_naturality (e : StrictDoubleIso D₁ D₂) :
    e.expandRepresented.extract.trans D₂.extractExpandIso = D₁.extractExpandIso.trans e := by
  apply ext
  simpa only [trans_hom, RepresentedImplicitDoubleIso.extract_hom, expandRepresented_hom]
    using e.hom.extractExpandIso_hom_naturality

/-- Conjugating the expanded and extracted isomorphism by the comparisons recovers
the original double isomorphism, including its inverse functor. -/
@[simp]
theorem extractExpandIso_symm_trans_expandRepresented_extract_trans
    (e : StrictDoubleIso D₁ D₂) :
    D₁.extractExpandIso.symm.trans (e.expandRepresented.extract.trans D₂.extractExpandIso) = e := by
  rw [extractExpandIso_naturality, ← trans_assoc, symm_trans_self, refl_trans]

end StrictDoubleIso

section Implicit

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}
  [Bicategory.Strict R₁.horizontal.GeneratorBicategory]
  [Bicategory.Strict R₁.vertical.GeneratorBicategory]
  [Bicategory.Strict R₂.horizontal.GeneratorBicategory]
  [Bicategory.Strict R₂.vertical.GeneratorBicategory]

namespace RepresentedImplicitDoubleFunctor

/-- Reducing a mapped path cell agrees with the expanded extracted map, after
identifying the mapped paths with the extensions of the generator maps. -/
theorem expandExtractCellEquiv_map (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b c d : O₁} {p : @Quiver.Path O₁ H₁ a b} {q : @Quiver.Path O₁ H₁ c d}
    {l : @Quiver.Path O₁ V₁ a c} {r : @Quiver.Path O₁ V₁ b d} (α : D₁.Cell p q l r) :
    R₂.expandExtractCellEquiv (F.hMap p) (F.hMap q) (F.vMap l) (F.vMap r) (F.map α) =
      (F.extract.expand.map (R₁.expandExtractCellEquiv p q l r α)).cast
        (F.hMap_eq_mapPath p).symm (F.hMap_eq_mapPath q).symm
        (F.vMap_eq_mapPath l).symm (F.vMap_eq_mapPath r).symm := by
  rw [StrictDoubleFunctor.expand_map, R₂.expandExtractCellEquiv_apply]
  -- Expanded cells are extracted squares, so their transports compute as singleton transports.
  erw [R₁.expandExtractCellEquiv_apply,
    ← R₁.extract_cast (R₁.horizontal.rep_eq_composePath p) (R₁.horizontal.rep_eq_composePath q)
      (R₁.vertical.rep_eq_composePath l) (R₁.vertical.rep_eq_composePath r),
    F.extract.map_cast, F.extract_map, F.mapSquare_reduceCellEquiv]
  apply eq_of_heq
  exact (Cell.cast_heq _ _ _ _ _).trans
    ((Cell.cast_heq (D := R₂.extract.expand.toDoubleCategoryStruct) _ _ _ _ _).trans
      ((Cell.cast_heq (D := R₂.extract.toDoubleCategoryStruct) _ _ _ _ _).trans
        ((Cell.cast_heq (D := R₂.extract.toDoubleCategoryStruct) _ _ _ _ _).trans
          (Cell.cast_heq (D := D₂.toDoubleCategoryStruct) _ _ _ _ _)))).symm

/-- The comparison to expansion after extraction is natural as an equality of full
represented implicit double functors, including the cell map on arbitrary boundaries. -/
theorem expandExtractIso_hom_naturality (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    F.comp R₂.expandExtractIso.hom = R₁.expandExtractIso.hom.comp F.extract.expandRepresented := by
  apply ext
  apply ImplicitDoubleFunctor.ext
  refine StrictDoubleFunctor.hext (fun _ ↦ rfl) ?_ ?_ ?_
  · intro a b p
    exact heq_of_eq (F.hMap_eq_mapPath p)
  · intro a b l
    exact heq_of_eq (F.vMap_eq_mapPath l)
  · intro a b c d p q l r α
    have h := F.expandExtractCellEquiv_map α
    -- The comparison fixes paths and its map is the named boundary-reduction equivalence.
    erw [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.comp_map]
    exact (heq_of_eq h).trans (Cell.cast_heq _ _ _ _ _)

/-- The inverse comparison from expansion after extraction is natural too. -/
theorem expandExtractIso_inv_naturality (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    R₁.expandExtractIso.inv.comp F = F.extract.expandRepresented.comp R₂.expandExtractIso.inv := by
  have h := congrArg
    (fun G ↦ (R₁.expandExtractIso.inv.comp G).comp R₂.expandExtractIso.inv)
    F.expandExtractIso_hom_naturality
  simp only [← comp_assoc] at h
  rw [R₁.expandExtractIso.inv_hom_id, id_comp] at h
  rwa [comp_assoc, R₂.expandExtractIso.hom_inv_id, comp_id] at h

end RepresentedImplicitDoubleFunctor

namespace RepresentedImplicitDoubleIso

/-- Expansion after extraction commutes with represented double isomorphisms. -/
theorem expandExtractIso_naturality (e : RepresentedImplicitDoubleIso R₁ R₂) :
    e.trans R₂.expandExtractIso = R₁.expandExtractIso.trans e.extract.expandRepresented := by
  apply ext
  simpa only [trans_hom, StrictDoubleIso.expandRepresented_hom, extract_hom]
    using e.hom.expandExtractIso_hom_naturality

/-- Conjugating the expanded extracted isomorphism by the comparisons recovers the
original represented double isomorphism, with its representations and inverse intact. -/
@[simp]
theorem expandExtractIso_trans_extract_expandRepresented_trans_symm
    (e : RepresentedImplicitDoubleIso R₁ R₂) :
    R₁.expandExtractIso.trans (e.extract.expandRepresented.trans R₂.expandExtractIso.symm) = e := by
  rw [← trans_assoc, ← expandExtractIso_naturality, trans_assoc,
    self_trans_symm, trans_refl]

end RepresentedImplicitDoubleIso

end Implicit

namespace ImplicitDoubleCategory.Representation

section

variable {O : Type u₁} {H : Quiver.{h₁} O} {V : Quiver.{v₁} O}
  {D : ImplicitDoubleCategory.{s₁} O H V} (R : D.Representation)
  [Bicategory.Strict R.horizontal.GeneratorBicategory]
  [Bicategory.Strict R.vertical.GeneratorBicategory]

/-- Extracting the expansion-after-extraction comparison and composing with extraction
after expansion recovers the identity double isomorphism on extracted squares. -/
@[simp]
theorem expandExtractIso_extract_trans_extractExpandIso :
    R.expandExtractIso.extract.trans R.extract.extractExpandIso =
      StrictDoubleIso.refl R.extract := by
  apply StrictDoubleIso.ext
  refine StrictDoubleFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) ?_
  intro a b c d p q l r α
  -- Peel off the outer `extractExpandIso` cast before unfolding `expandExtractIso`.
  erw [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map, expandSquareEquiv_apply]
  refine (Cell.cast_heq (D := R.extract.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  -- Extraction and expanded singleton cells use definitionally equal boundary wrappers.
  erw [RepresentedImplicitDoubleIso.extract_hom, RepresentedImplicitDoubleFunctor.extract_map,
    ImplicitDoubleFunctor.mapSquare_def]
  exact R.expandExtractIso_hom_map_toPath_heq α

section Comparison

variable {E : StrictDoubleCategory.{s₂} O₂ H₂ V₂} (e : StrictDoubleIso R.extract E)

/-- The composite comparison has the object map of the strict isomorphism. -/
-- Use explicitly: the projection simp lemmas already simplify this composite.
theorem expandExtractIso_trans_hom_obj (a : O) :
    (R.expandExtractIso.trans e.expandRepresented).hom.obj a = e.hom.obj a := by
  simp only [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_obj,
    StrictDoubleIso.expandRepresented_hom, StrictDoubleFunctor.expandRepresented_obj]

/-- Extracting the composite comparison recovers the given strict isomorphism after
composing with the extraction-after-expansion comparison. -/
-- Use explicitly: simp normalizes extraction of composites and right-associates trans.
theorem expandExtractIso_trans_extract_trans_extractExpandIso :
    (R.expandExtractIso.trans e.expandRepresented).extract.trans E.extractExpandIso = e := by
  rw [RepresentedImplicitDoubleIso.extract_trans, StrictDoubleIso.trans_assoc,
    StrictDoubleIso.extractExpandIso_naturality, ← StrictDoubleIso.trans_assoc,
    expandExtractIso_extract_trans_extractExpandIso, StrictDoubleIso.refl_trans]

/-- The composite comparison acts on horizontal paths by the expanded strict isomorphism. -/
theorem expandExtractIso_trans_hom_hMap_heq {a b : O} (p : @Quiver.Path O H a b) :
    (R.expandExtractIso.trans e.expandRepresented).hom.hMap p ≍ e.hom.expand.hMap p := by
  rw [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor]
  -- Composition of implicit functors computes on the underlying strict path functors.
  change e.hom.expand.hMap (R.expandExtractIso.hom.hMap p) ≍ _
  rw [R.expandExtractIso_hom_hMap]

/-- The composite comparison acts on vertical paths by the expanded strict isomorphism. -/
theorem expandExtractIso_trans_hom_vMap_heq {a b : O} (l : @Quiver.Path O V a b) :
    (R.expandExtractIso.trans e.expandRepresented).hom.vMap l ≍ e.hom.expand.vMap l := by
  rw [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor]
  -- Composition of implicit functors computes on the underlying strict path functors.
  change e.hom.expand.vMap (R.expandExtractIso.hom.vMap l) ≍ _
  rw [R.expandExtractIso_hom_vMap]

/-- The composite comparison first reduces a path cell and then applies the strict
isomorphism; the expanded map only adds equality transports on evaluated boundaries. -/
theorem expandExtractIso_trans_hom_map_heq {a b c d : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r) :
    (R.expandExtractIso.trans e.expandRepresented).hom.map α ≍
      e.hom.map (R.expandExtractCellEquiv p q l r α) := by
  rw [RepresentedImplicitDoubleIso.trans_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor]
  -- Expose the underlying cell map to apply the expansion formula.
  change e.hom.expand.map (R.expandExtractIso.hom.map α) ≍ _
  rw [StrictDoubleFunctor.expand_map, R.expandExtractIso_hom_map]
  exact Cell.cast_heq (D := E.toDoubleCategoryStruct) _ _ _ _ _

end Comparison

section ExpandIso

variable {E : StrictDoubleCategory.{s₂} O R.horizontal.edgeCategory R.vertical.edgeCategory}
  (e : StrictDoubleIso R.extract E)
private theorem expandExtractIso_trans_hom_hMap_heq_self
    (hobj : ∀ a, e.hom.obj a = a)
    (hhMap : ∀ {a b : O} (f : @Quiver.Hom O H a b), e.hom.hMap f ≍ f)
    {a b : O} (p : @Quiver.Path O H a b) :
    (R.expandExtractIso.trans e.expandRepresented).hom.hMap p ≍ p :=
  (R.expandExtractIso_trans_hom_hMap_heq e p).trans
    (@Prefunctor.mapPath_heq_self O H
      (@Prefunctor.mk O H O H e.hom.obj (fun {_ _} f ↦ e.hom.hMap f))
      hobj hhMap _ _ p)

private theorem expandExtractIso_trans_hom_vMap_heq_self
    (hobj : ∀ a, e.hom.obj a = a)
    (hvMap : ∀ {a b : O} (f : @Quiver.Hom O V a b), e.hom.vMap f ≍ f)
    {a b : O} (l : @Quiver.Path O V a b) :
    (R.expandExtractIso.trans e.expandRepresented).hom.vMap l ≍ l :=
  (R.expandExtractIso_trans_hom_vMap_heq e l).trans
    (@Prefunctor.mapPath_heq_self O V
      (@Prefunctor.mk O V O V e.hom.obj (fun {_ _} f ↦ e.hom.vMap f))
      hobj hvMap _ _ l)

private theorem expandIso_left_inv
    (hobj : ∀ a, e.hom.obj a = a)
    (hhMap : ∀ {a b : O} (f : @Quiver.Hom O H a b), e.hom.hMap f ≍ f)
    (hvMap : ∀ {a b : O} (f : @Quiver.Hom O V a b), e.hom.vMap f ≍ f)
    {a b c d : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (h1 : E.Cell (e.hom.hMap (@composePath O R.horizontal.edgeCategory _ _ p))
      (e.hom.hMap (@composePath O R.horizontal.edgeCategory _ _ q))
      (e.hom.vMap (@composePath O R.vertical.edgeCategory _ _ l))
      (e.hom.vMap (@composePath O R.vertical.edgeCategory _ _ r)) = E.expand.Cell p q l r)
    (h2 : R.extract.Cell (e.inv.hMap (@composePath O R.horizontal.edgeCategory _ _ p))
      (e.inv.hMap (@composePath O R.horizontal.edgeCategory _ _ q))
      (e.inv.vMap (@composePath O R.vertical.edgeCategory _ _ l))
      (e.inv.vMap (@composePath O R.vertical.edgeCategory _ _ r)) = R.extract.expand.Cell p q l r)
    (γ : R.extract.expand.Cell p q l r) :
    cast h2 (e.inv.map (cast h1 (e.hom.map γ))) = γ := by
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  refine (StrictDoubleFunctor.map_congr_heq e.inv
    (hobj a).symm (hobj b).symm (hobj c).symm (hobj d).symm
    (hhMap _).symm (hhMap _).symm (hvMap _).symm (hvMap _).symm
    (cast_heq _ (e.hom.map γ))).trans ?_
  exact e.inv_map_hom_map_heq γ

private theorem expandIso_right_inv
    (hobj : ∀ a, e.hom.obj a = a)
    (hhMap : ∀ {a b : O} (f : @Quiver.Hom O H a b), e.hom.hMap f ≍ f)
    (hvMap : ∀ {a b : O} (f : @Quiver.Hom O V a b), e.hom.vMap f ≍ f)
    {a b c d : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (h2 : R.extract.Cell (e.inv.hMap (@composePath O R.horizontal.edgeCategory _ _ p))
      (e.inv.hMap (@composePath O R.horizontal.edgeCategory _ _ q))
      (e.inv.vMap (@composePath O R.vertical.edgeCategory _ _ l))
      (e.inv.vMap (@composePath O R.vertical.edgeCategory _ _ r)) = R.extract.expand.Cell p q l r)
    (h1 : E.Cell (e.hom.hMap (@composePath O R.horizontal.edgeCategory _ _ p))
      (e.hom.hMap (@composePath O R.horizontal.edgeCategory _ _ q))
      (e.hom.vMap (@composePath O R.vertical.edgeCategory _ _ l))
      (e.hom.vMap (@composePath O R.vertical.edgeCategory _ _ r)) = E.expand.Cell p q l r)
    (β : E.expand.Cell p q l r) :
    cast h1 (e.hom.map (cast h2 (e.inv.map β))) = β := by
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  refine (StrictDoubleFunctor.map_congr_heq e.hom
    (e.inv_obj_eq hobj a).symm (e.inv_obj_eq hobj b).symm
    (e.inv_obj_eq hobj c).symm (e.inv_obj_eq hobj d).symm
    (e.inv_hMap_heq hobj hhMap _).symm (e.inv_hMap_heq hobj hhMap _).symm
    (e.inv_vMap_heq hobj hvMap _).symm (e.inv_vMap_heq hobj hvMap _).symm
    (cast_heq _ (e.inv.map β))).trans ?_
  exact e.hom_map_inv_map_heq β

variable (hobj : ∀ a, e.hom.obj a = a)
  (hhMap : ∀ {a b : O} (f : @Quiver.Hom O H a b), e.hom.hMap f ≍ f)
  (hvMap : ∀ {a b : O} (f : @Quiver.Hom O V a b), e.hom.vMap f ≍ f)

/-- Direct identity-boundary comparison from a represented implicit double category to the
expansion of a strict double category `E` identified with `R.extract` by an object- and
edge-fixing strict double isomorphism `e`. -/
@[expose, simps! -isSimp hom_obj hom_hMap hom_vMap hom_hGenerator hom_vGenerator
  inv_obj inv_hMap inv_vMap inv_hGenerator inv_vGenerator]
def expandIso : RepresentedImplicitDoubleIso R E.expandRepresentation :=
  RepresentedImplicitDoubleIso.ofCellEquivOfHeq
    (fun {a b c d p q l r} ↦
      (R.expandExtractCellEquiv p q l r).trans
        { toFun := fun γ ↦ cast
            (by
              exact E.toDoubleCategoryStruct.cell_eq_of_heq (hobj a) (hobj b) (hobj c) (hobj d)
                (hhMap _) (hhMap _) (hvMap _) (hvMap _))
            (e.hom.map γ)
          invFun := fun β ↦ cast
            (by
              exact R.extract.toDoubleCategoryStruct.cell_eq_of_heq
                (e.inv_obj_eq hobj a) (e.inv_obj_eq hobj b)
                (e.inv_obj_eq hobj c) (e.inv_obj_eq hobj d)
                (e.inv_hMap_heq hobj hhMap _) (e.inv_hMap_heq hobj hhMap _)
                (e.inv_vMap_heq hobj hvMap _) (e.inv_vMap_heq hobj hvMap _))
            (e.inv.map β)
          left_inv := fun γ ↦ by exact expandIso_left_inv R e hobj hhMap hvMap _ _ γ
          right_inv := fun β ↦ by exact expandIso_right_inv R e hobj hhMap hvMap _ _ β })
    (R.expandExtractIso.trans e.expandRepresented).hom
    (fun a ↦ by simpa only [expandExtractIso_trans_hom_obj] using hobj a)
    (fun {a b} p ↦ by exact expandExtractIso_trans_hom_hMap_heq_self R e hobj hhMap p)
    (fun {a b} l ↦ by exact expandExtractIso_trans_hom_vMap_heq_self R e hobj hvMap l)
    (fun {a b c d p q l r} α ↦ by
      dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
      exact (cast_heq _ _).trans (R.expandExtractIso_trans_hom_map_heq e α).symm)

-- Keep `hMap`/`vMap` projection lemmas non-simp: `ImplicitDoubleFunctor.{h,v}Map_eq_mapPath`
-- is the simp normal form for path maps of non-reducible implicit double functors.
attribute [simp] expandIso_hom_obj expandIso_hom_hGenerator
  expandIso_hom_vGenerator expandIso_inv_obj
  expandIso_inv_hGenerator expandIso_inv_vGenerator

/-- The direct expansion comparison equals the composite of expansion-after-extraction and
the expanded strict isomorphism as full represented double isomorphisms. -/
theorem expandIso_eq_trans :
    R.expandIso e hobj hhMap hvMap = R.expandExtractIso.trans e.expandRepresented :=
  RepresentedImplicitDoubleIso.ofCellEquivOfHeq_eq _ _
    (fun a ↦ by simpa only [expandExtractIso_trans_hom_obj] using hobj a)
    (fun {a b} p ↦ expandExtractIso_trans_hom_hMap_heq_self R e hobj hhMap p)
    (fun {a b} l ↦ expandExtractIso_trans_hom_vMap_heq_self R e hobj hvMap l)
    (fun {a b c d p q l r} α ↦
      (cast_heq _ _).trans (R.expandExtractIso_trans_hom_map_heq e α).symm)

/-- Inverse after forward comparison fixes every path cell. -/
@[simp]
theorem expandIso_inv_map_hom_map {a b c d : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r) :
    (R.expandIso e hobj hhMap hvMap).inv.map
        ((R.expandIso e hobj hhMap hvMap).hom.map α) = α :=
  eq_of_heq ((R.expandIso e hobj hhMap hvMap).toStrictDoubleIso.inv_map_hom_map_heq α)

/-- Forward after inverse comparison fixes every expanded cell. -/
@[simp]
theorem expandIso_hom_map_inv_map {a b c d : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : E.expand.Cell p q l r) :
    (R.expandIso e hobj hhMap hvMap).hom.map
        ((R.expandIso e hobj hhMap hvMap).inv.map α) = α :=
  eq_of_heq ((R.expandIso e hobj hhMap hvMap).toStrictDoubleIso.hom_map_inv_map_heq α)

/-- Mapping a path cell across `expandIso` agrees heterogeneously with reducing the
boundaries via `expandExtractCellEquiv` and applying `e.hom.map`. -/
theorem expandIso_hom_map_heq {a b c d : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r) :
    (R.expandIso e hobj hhMap hvMap).hom.map α ≍
      e.hom.map (R.expandExtractCellEquiv p q l r α) :=
  cast_heq _ _

/-- Extracting `expandIso` and composing with `extractExpandIso` recovers `e` as an
equality of full strict double isomorphisms. -/
@[simp]
theorem extract_expandIso_trans_extractExpandIso :
    (R.expandIso e hobj hhMap hvMap).extract.trans E.extractExpandIso = e := by
  simpa only [expandIso_eq_trans] using
    R.expandExtractIso_trans_extract_trans_extractExpandIso e

end ExpandIso

end

end ImplicitDoubleCategory.Representation

end TauCeti
