/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Reduction
public import TauCeti.CategoryTheory.DoubleCategory.Extraction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.CellEquiv

/-!
# Expansion after extraction

For a represented implicit double category with strict generator bicategories,
expansion after extraction has the same paths as the original structure.
Its cells are squares on the evaluated path boundaries. The comparison reduces
all four original boundaries through the chosen globular isomorphisms.
It preserves identities and both pastings, with inverse given by the inverse
boundary changes. Both directions preserve the chosen representations as well
as their recursively derived path comparisons.

On empty boundaries the cell formulas use the chosen nullary comparisons. On any boundary
ending in two generators they factor through the whiskered prefix comparison followed by
the outer binary comparison, in both directions and for each of the four sides.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Proposition 3.13.
-/

public section

universe s u h v

namespace TauCeti.ImplicitDoubleCategory.Representation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  {D : ImplicitDoubleCategory.{s} O H V} (R : D.Representation)
  [Bicategory.Strict R.horizontal.GeneratorBicategory]
  [Bicategory.Strict R.vertical.GeneratorBicategory]

-- Instance search does not unfold the twice-transposed double category in the vertical part.
local instance : Bicategory.Strict R.transpose.vertical.GeneratorBicategory :=
  inferInstanceAs (Bicategory.Strict R.horizontal.GeneratorBicategory)

/-- Compare path cells with cells in the expansion of the extracted double
category, using recursive boundary reduction and evaluation in the edge categories. -/
def expandExtractCellEquiv {a b c d : O} (p : @Quiver.Path O H a b)
    (q : @Quiver.Path O H c d) (l : @Quiver.Path O V a c) (r : @Quiver.Path O V b d) :
    D.Cell p q l r ≃ R.extract.expand.Cell p q l r :=
  (R.reduceCellEquiv p q l r).trans (Equiv.cast (by
    rw [R.extract.expand_Cell]
    simp only [extract, Square, R.horizontal.rep_eq_composePath, R.vertical.rep_eq_composePath]))

/-- The expansion-after-extraction comparison is reduction followed by transport
along the equality between representatives and evaluated paths. -/
theorem expandExtractCellEquiv_apply {a b c d : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (α : D.Cell p q l r) :
    R.expandExtractCellEquiv p q l r α = Cell.cast (D := D.toDoubleCategoryStruct)
      (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath p))
      (congrArg (@Quiver.Hom.toPath O H c d) (R.horizontal.rep_eq_composePath q))
      (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath l))
      (congrArg (@Quiver.Hom.toPath O V b d) (R.vertical.rep_eq_composePath r))
      (R.reduceCellEquiv p q l r α) := by
  apply (Equiv.cast_eq_iff_heq _).2
  exact (Cell.cast_heq _ _ _ _ _).symm

/-- The inverse comparison restores the original paths after identifying evaluated
boundaries with their representatives. -/
theorem expandExtractCellEquiv_symm_apply {a b c d : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (α : R.extract.expand.Cell p q l r) :
    (R.expandExtractCellEquiv p q l r).symm α = (R.reduceCellEquiv p q l r).symm
      (Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath p).symm)
        (congrArg (@Quiver.Hom.toPath O H c d) (R.horizontal.rep_eq_composePath q).symm)
        (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath l).symm)
        (congrArg (@Quiver.Hom.toPath O V b d) (R.vertical.rep_eq_composePath r).symm) α) := by
  apply (R.expandExtractCellEquiv p q l r).injective
  rw [Equiv.apply_symm_apply, expandExtractCellEquiv_apply, Equiv.apply_symm_apply]
  -- Unfold `expand_Cell` to match the original path-cell family in the cast laws;
  -- proof irrelevance identifies the composite congrArg proofs with reflexivity.
  erw [Cell.cast_cast, Cell.cast_rfl]

private theorem expandExtractCellEquiv_heq {a b c d : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (α : D.Cell p q l r) :
    R.expandExtractCellEquiv p q l r α ≍ R.reduceCellEquiv p q l r α := by
  rw [expandExtractCellEquiv_apply]
  exact Cell.cast_heq _ _ _ _ _

/-- The comparison commutes with exchanging horizontal and vertical boundaries. -/
theorem expandExtractCellEquiv_transpose {a b c d : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (α : D.Cell p q l r) :
    R.transpose.expandExtractCellEquiv l r p q α = R.expandExtractCellEquiv p q l r α := by
  apply eq_of_heq
  exact (R.transpose.expandExtractCellEquiv_heq α).trans
    ((heq_of_eq (R.reduceCellEquiv_transpose α)).trans (R.expandExtractCellEquiv_heq α).symm)

/-- The comparison preserves horizontal identities on arbitrary vertical paths,
including the empty path. -/
@[simp]
theorem expandExtractCellEquiv_hId {a b : O} (l : @Quiver.Path O V a b) :
    R.expandExtractCellEquiv (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H b) l l
      (D.hId l) = R.extract.expand.hId l := by
  apply eq_of_heq
  rw [R.extract.expand_hId, extract_hId]
  exact (R.expandExtractCellEquiv_heq (D.hId l)).trans
    ((heq_of_eq (R.reduceCellEquiv_hId l)).trans
      (congr_arg_heq (fun x ↦ R.hId x) (R.vertical.rep_eq_composePath l)))

/-- The comparison preserves vertical identities on arbitrary horizontal paths. -/
@[simp]
theorem expandExtractCellEquiv_vId {a b : O} (p : @Quiver.Path O H a b) :
    R.expandExtractCellEquiv p p (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V b)
      (D.vId p) = R.extract.expand.vId p := by
  apply eq_of_heq
  rw [R.extract.expand_vId, extract_vId]
  exact (R.expandExtractCellEquiv_heq (D.vId p)).trans
    ((heq_of_eq (R.reduceCellEquiv_vId p)).trans
      (congr_arg_heq (fun x ↦ R.vId x) (R.horizontal.rep_eq_composePath p)))

/-- The cell comparison preserves horizontal pasting with arbitrary path boundaries. -/
@[simp]
theorem expandExtractCellEquiv_hComp {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e} {n : @Quiver.Path O V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    R.expandExtractCellEquiv (@Quiver.Path.comp O H a b c p q)
      (@Quiver.Path.comp O H d e f r t) l n (D.hComp α β) =
      R.extract.expand.hComp (R.expandExtractCellEquiv p r l m α)
        (R.expandExtractCellEquiv q t m n β) := by
  have h := R.reduceCellEquiv_hComp α β
  have hα := R.expandExtractCellEquiv_heq α
  have hβ := R.expandExtractCellEquiv_heq β
  have hcomp := R.expandExtractCellEquiv_heq (D.hComp α β)
  -- Expanded cells compute as squares on evaluated boundaries; `erw` unfolds that indexing.
  erw [R.extract.expand_hComp, extract_hComp]
  simp only [Quiver.pathCategory_comp] at hcomp
  apply eq_of_heq
  refine hcomp.trans ((heq_of_eq h).trans ((Cell.cast_heq _ _ _ _ _).trans ?_))
  refine HEq.trans ?_ (Cell.cast_heq _ _ _ _ _).symm
  exact R.extract.hComp_heq rfl rfl rfl rfl rfl rfl
    (heq_of_eq (R.horizontal.rep_eq_composePath p))
    (heq_of_eq (R.horizontal.rep_eq_composePath q))
    (heq_of_eq (R.horizontal.rep_eq_composePath r))
    (heq_of_eq (R.horizontal.rep_eq_composePath t))
    (heq_of_eq (R.vertical.rep_eq_composePath l))
    (heq_of_eq (R.vertical.rep_eq_composePath m))
    (heq_of_eq (R.vertical.rep_eq_composePath n)) hα.symm hβ.symm

/-- The cell comparison preserves vertical pasting with arbitrary path boundaries. -/
@[simp]
theorem expandExtractCellEquiv_vComp {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d} {r : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
    {n : @Quiver.Path O V c e} {t : @Quiver.Path O V d f}
    (α : D.Cell p q l m) (β : D.Cell q r n t) :
    R.expandExtractCellEquiv p r (@Quiver.Path.comp O V a c e l n)
      (@Quiver.Path.comp O V b d f m t) (D.vComp α β) =
      R.extract.expand.vComp (R.expandExtractCellEquiv p q l m α)
        (R.expandExtractCellEquiv q r n t β) := by
  have h := R.transpose.expandExtractCellEquiv_hComp α β
  -- Transposed extraction has the same evaluated cell family, with the two pastings swapped.
  erw [R.expandExtractCellEquiv_transpose, R.expandExtractCellEquiv_transpose,
    R.expandExtractCellEquiv_transpose] at h
  erw [R.transpose.extract.expand_hComp, extract_hComp, R.transpose_hComp,
    DoubleCategoryStruct.transpose_hComp] at h
  erw [R.extract.expand_vComp, extract_vComp]
  exact h

private theorem expandExtractCellEquiv_repIso_hom_heq {a b : O} (p : @Quiver.Path O H a b) :
    R.expandExtractCellEquiv p (@Quiver.Hom.toPath O H a b (R.horizontal.rep p))
      (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V b) (R.horizontal.repIso p).hom.cell ≍
      R.vId (@composePath O R.horizontal.edgeCategory a b p) := by
  exact (R.expandExtractCellEquiv_heq (R.horizontal.repIso p).hom.cell).trans
    ((heq_of_eq (R.reduceCellEquiv_repIso_hom p)).trans
      (congr_arg_heq (fun x ↦ R.vId x) (R.horizontal.rep_eq_composePath p)))

private theorem expandExtractCellEquiv_vertical_repIso_hom_heq {a b : O}
    (l : @Quiver.Path O V a b) :
    R.expandExtractCellEquiv (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H b)
      l (@Quiver.Hom.toPath O V a b (R.vertical.rep l)) (R.vertical.repIso l).hom.cell ≍
      R.hId (@composePath O R.vertical.edgeCategory a b l) := by
  have h := R.transpose.expandExtractCellEquiv_repIso_hom_heq l
  -- The transposed representation projects to R.vertical; its cells retain the same values.
  erw [R.expandExtractCellEquiv_transpose] at h
  have ht := R.transpose.transpose_hId (@composePath O R.vertical.edgeCategory a b l)
  simp only [StrictDoubleCategory.transpose_transpose] at ht
  exact h.trans (heq_of_eq ht.symm)

private abbrev comparisonFunctor : ImplicitDoubleFunctor D R.extract.expand :=
  ImplicitDoubleFunctor.ofCellEquiv (fun {_ _ _ _ p q l r} ↦ R.expandExtractCellEquiv p q l r)
    R.expandExtractCellEquiv_hId R.expandExtractCellEquiv_vId
    R.expandExtractCellEquiv_hComp R.expandExtractCellEquiv_vComp

private theorem comparisonFunctor_preservesHorizontal :
    (comparisonFunctor R).PreservesHorizontalRepresentation R.horizontal
      R.extract.expandRepresentation.horizontal where
  map_unit _ := rfl
  map_mul _ _ := rfl
  map_unitIso_hom a := by
    rw [Cell.eq_cast_iff_heq]
    have h := R.expandExtractCellEquiv_repIso_hom_heq (@Quiver.Path.nil O H a)
    simp only [HorizontalRepresentation.repIso_nil, HorizontalRepresentation.rep_nil] at h
    -- Unfold the horizontal representation projection and expanded cell indexing.
    erw [expandRepresentation_horizontal, expandHorizontalRepresentation_unitIso,
      expandHorizontalIso_hom_cell, extract_vId]
    exact h.trans
      (Cell.cast_heq (D := R.extract.toDoubleCategoryStruct) _ _ _ _ _).symm
  map_mulIso_hom f g := by
    rw [Cell.eq_cast_iff_heq]
    let p := @Quiver.Path.cons O H _ _ _
      (@Quiver.Path.cons O H _ _ _ (@Quiver.Path.nil O H _) f) g
    have h := R.expandExtractCellEquiv_repIso_hom_heq p
    dsimp only [p] at h
    rw [HorizontalRepresentation.repIso_cons_cons_nil] at h
    -- Unfold the horizontal representation projection and expanded cell indexing.
    erw [expandRepresentation_horizontal, expandHorizontalRepresentation_mulIso,
      expandHorizontalIso_hom_cell, extract_vId]
    exact h.trans
      (Cell.cast_heq (D := R.extract.toDoubleCategoryStruct) _ _ _ _ _).symm

private theorem comparisonFunctor_preservesVertical :
    (comparisonFunctor R).transpose.PreservesHorizontalRepresentation R.vertical
      R.extract.expandRepresentation.vertical where
  map_unit _ := rfl
  map_mul _ _ := rfl
  map_unitIso_hom a := by
    rw [Cell.eq_cast_iff_heq]
    have h := R.expandExtractCellEquiv_vertical_repIso_hom_heq (@Quiver.Path.nil O V a)
    simp only [HorizontalRepresentation.repIso_nil, HorizontalRepresentation.rep_nil] at h
    dsimp only [expandRepresentation, expand_transpose]
    -- Unfold expanded cells of the transposed extraction to match the comparison formula.
    erw [expandHorizontalRepresentation_unitIso, expandHorizontalIso_hom_cell,
      DoubleCategoryStruct.transpose_vId, extract_hId]
    exact h.trans
      (Cell.cast_heq (D := R.extract.transpose.toDoubleCategoryStruct) _ _ _ _ _).symm
  map_mulIso_hom f g := by
    rw [Cell.eq_cast_iff_heq]
    let p := @Quiver.Path.cons O V _ _ _
      (@Quiver.Path.cons O V _ _ _ (@Quiver.Path.nil O V _) f) g
    have h := R.expandExtractCellEquiv_vertical_repIso_hom_heq p
    dsimp only [p] at h
    rw [HorizontalRepresentation.repIso_cons_cons_nil] at h
    dsimp only [expandRepresentation, expand_transpose]
    -- Unfold expanded cells of the transposed extraction to match the comparison formula.
    erw [expandHorizontalRepresentation_mulIso, expandHorizontalIso_hom_cell,
      DoubleCategoryStruct.transpose_vId, extract_hId]
    exact h.trans
      (Cell.cast_heq (D := R.extract.transpose.toDoubleCategoryStruct) _ _ _ _ _).symm

/-- Expansion after extraction is represented double isomorphic to the original
implicit double category. The comparison fixes every object and generator and
reduces each of the four path boundaries through its recursive comparison. The
body is reducible so identity boundary maps compute in dependent cell types. -/
@[simps! -isSimp]
abbrev expandExtractIso : RepresentedImplicitDoubleIso R R.extract.expandRepresentation :=
  RepresentedImplicitDoubleIso.ofCellEquiv
    (fun {_ _ _ _ p q l r} ↦ R.expandExtractCellEquiv p q l r)
    R.expandExtractCellEquiv_hId R.expandExtractCellEquiv_vId
    R.expandExtractCellEquiv_hComp R.expandExtractCellEquiv_vComp
    (by exact comparisonFunctor_preservesHorizontal R)
    (by exact comparisonFunctor_preservesVertical R)

attribute [simp] expandExtractIso_hom_obj expandExtractIso_hom_hMap expandExtractIso_hom_vMap
  expandExtractIso_hom_hGenerator expandExtractIso_hom_vGenerator
  expandExtractIso_inv_obj expandExtractIso_inv_hMap expandExtractIso_inv_vMap
  expandExtractIso_inv_hGenerator expandExtractIso_inv_vGenerator

/-- The expansion-after-extraction comparison fixes singleton squares up to the
boundary transports between extracted edges and their singleton paths. -/
theorem expandExtractIso_hom_map_toPath_heq {a b c d : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d} (α : D.Square p q l r) :
    R.expandExtractIso.hom.map α ≍ α := by
  rw [expandExtractIso_hom_map]
  exact (R.expandExtractCellEquiv_heq α).trans (heq_of_eq (R.reduceCellEquiv_toPath α))

-- Keep cell-map projection formulas explicit so forward/inverse composites retain
-- their shape. The generic Equiv cancellation rules simplify both composites.
-- Adding these same rules as simp lemmas fails simpNF: `Equiv.symm_apply_apply` and
-- `Equiv.apply_symm_apply` already prove them.

/-- The inverse comparison recovers every path cell on its original boundaries. -/
theorem expandExtractIso_inv_map_hom_map {a b c d : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r) :
    R.expandExtractIso.inv.map (R.expandExtractIso.hom.map α) = α :=
  (R.expandExtractCellEquiv p q l r).symm_apply_apply α

/-- The forward comparison after its inverse recovers every expanded extracted cell. -/
theorem expandExtractIso_hom_map_inv_map {a b c d : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (α : R.extract.expand.Cell p q l r) :
    R.expandExtractIso.hom.map (R.expandExtractIso.inv.map α) = α :=
  (R.expandExtractCellEquiv p q l r).apply_symm_apply α

/-- On a square whose four boundaries are chosen identity generators, the inverse comparison
restores empty path boundaries via the four inverse nullary comparisons. -/
theorem expandExtractIso_inv_map_nil {a : O}
    (α : R.extract.expand.Cell (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H a)
      (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V a)) :
    R.expandExtractIso.inv.map α =
      D.changeLeft (R.vertical.unitIso a).symm
        (D.changeRight (R.vertical.unitIso a).symm
          (D.changeTop (R.horizontal.unitIso a).symm
            (D.changeBottom (R.horizontal.unitIso a).symm α))) := by
  rw [expandExtractIso_inv_map, expandExtractCellEquiv_symm_apply]
  have hcast : Cell.cast (D := D.toDoubleCategoryStruct)
      (congrArg (@Quiver.Hom.toPath O H a a)
        (R.horizontal.rep_eq_composePath (@Quiver.Path.nil O H a)).symm)
      (congrArg (@Quiver.Hom.toPath O H a a)
        (R.horizontal.rep_eq_composePath (@Quiver.Path.nil O H a)).symm)
      (congrArg (@Quiver.Hom.toPath O V a a)
        (R.vertical.rep_eq_composePath (@Quiver.Path.nil O V a)).symm)
      (congrArg (@Quiver.Hom.toPath O V a a)
        (R.vertical.rep_eq_composePath (@Quiver.Path.nil O V a)).symm)
      α = α :=
    eq_of_heq (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ α)
  -- Unfold `extract.expand.Cell` to match the square type expected by `reduceCellEquiv_symm_nil`.
  erw [hcast, R.reduceCellEquiv_symm_nil]

/-- On a horizontal globular cell, expansion after extraction pastes the two vertical nullary
comparisons on the left and right boundaries, transporting the horizontal representatives. -/
theorem expandExtractIso_hom_map_nil_vertical {a b : O}
    {p q : @Quiver.Path O H a b}
    (α : D.Cell p q (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V b)) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath p))
        (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath q)) rfl rfl
        (D.changeBottom (R.horizontal.repIso q)
          (D.changeTop (R.horizontal.repIso p)
            (D.changeRight (R.vertical.unitIso b)
              (D.changeLeft (R.vertical.unitIso a) α)))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply, R.reduceCellEquiv_nil_vertical]
  exact eq_of_heq (Cell.cast_heq_cast _ _ _ _ _ _ _ _ _)

/-- On a vertical globular cell, expansion after extraction pastes the two horizontal nullary
comparisons on the top and bottom boundaries, transporting the vertical representatives. -/
theorem expandExtractIso_hom_map_nil_horizontal {a c : O}
    {l r : @Quiver.Path O V a c}
    (α : D.Cell (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H c) l r) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct) rfl rfl
        (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath l))
        (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath r))
        (D.changeBottom (R.horizontal.unitIso c)
          (D.changeTop (R.horizontal.unitIso a)
            (D.changeRight (R.vertical.repIso r)
              (D.changeLeft (R.vertical.repIso l) α)))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply, R.reduceCellEquiv_nil_horizontal]
  exact eq_of_heq (Cell.cast_heq_cast _ _ _ _ _ _ _ _ _)

/-- On a cell with four empty path boundaries, expansion after extraction pastes the four
chosen nullary comparisons. -/
theorem expandExtractIso_hom_map_nil {a : O}
    (α : D.Cell (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H a)
      (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V a)) :
    R.expandExtractIso.hom.map α =
      D.changeBottom (R.horizontal.unitIso a)
        (D.changeTop (R.horizontal.unitIso a)
          (D.changeRight (R.vertical.unitIso a)
            (D.changeLeft (R.vertical.unitIso a) α))) := by
  rw [R.expandExtractIso_hom_map_nil_vertical]
  simp only [HorizontalRepresentation.repIso_nil]
  exact eq_of_heq (Cell.cast_heq _ _ _ _ _)

/-- On a cell with a top path ending in two generators, expansion after extraction factors the top
  reduction
into the whiskered prefix comparison followed by the outer binary comparison. -/
theorem expandExtractIso_hom_map_top_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O H a b) (s : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d)
    {q : @Quiver.Path O H e g} {l : @Quiver.Path O V a e} {r : @Quiver.Path O V d g}
    (α : D.Cell (@Quiver.Path.cons O H a c d
      (@Quiver.Path.cons O H a b c t s) h)
      q l r) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath O H a d) (R.horizontal.rep_eq_composePath _))
        (congrArg (@Quiver.Hom.toPath O H e g) (R.horizontal.rep_eq_composePath q))
        (congrArg (@Quiver.Hom.toPath O V a e) (R.vertical.rep_eq_composePath l))
        (congrArg (@Quiver.Hom.toPath O V d g) (R.vertical.rep_eq_composePath r))
        (D.changeBottom (R.horizontal.repIso q)
          (D.changeTop (R.horizontal.mulIso (R.horizontal.rep (@Quiver.Path.cons O H a b c t s)) h)
            (D.changeTop ((D.hWhiskerRight (@Quiver.Hom.toPath O H c d h)).mapIso
                (R.horizontal.repIso (@Quiver.Path.cons O H a b c t s)))
              (D.changeRight (R.vertical.repIso r) (D.changeLeft (R.vertical.repIso l) α))))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply,
    R.reduceCellEquiv_top_cons_cons t s h α]
  exact eq_of_heq (Cell.cast_heq_cast _ _ _ _ _ _ _ _ _)

/-- On an expanded extracted cell with a top boundary ending in two generators, the inverse
  comparison
restores the original path via the inverse outer and whiskered binary comparisons. -/
theorem expandExtractIso_inv_map_top_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O H a b) (s : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d)
    {q : @Quiver.Path O H e g} {l : @Quiver.Path O V a e} {r : @Quiver.Path O V d g}
    (α : R.extract.expand.Cell (@Quiver.Path.cons O H a c d
      (@Quiver.Path.cons O H a b c t s) h)
      q l r) :
    R.expandExtractIso.inv.map α =
      D.changeLeft (R.vertical.repIso l).symm
        (D.changeRight (R.vertical.repIso r).symm
          (D.changeTop ((D.hWhiskerRight (@Quiver.Hom.toPath O H c d h)).mapIso
              (R.horizontal.repIso (@Quiver.Path.cons O H a b c t s))).symm
            (D.changeTop (R.horizontal.mulIso (R.horizontal.rep (@Quiver.Path.cons O H a b c t s))
              h).symm
              (D.changeBottom (R.horizontal.repIso q).symm
                (Cell.cast (D := D.toDoubleCategoryStruct)
                  (congrArg (@Quiver.Hom.toPath O H a d) (R.horizontal.rep_eq_composePath _).symm)
                  (congrArg (@Quiver.Hom.toPath O H e g) (R.horizontal.rep_eq_composePath q).symm)
                  (congrArg (@Quiver.Hom.toPath O V a e) (R.vertical.rep_eq_composePath l).symm)
                  (congrArg (@Quiver.Hom.toPath O V d g) (R.vertical.rep_eq_composePath r).symm)
                  α))))) := by
  rw [expandExtractIso_inv_map, expandExtractCellEquiv_symm_apply]
  -- `extract.expand.Cell` unfolds to the original singleton-boundary cell family;
  -- its boundary transports are therefore the same `Cell.cast` after rewriting.
  erw [R.reduceCellEquiv_symm_top_cons_cons t s h]
  rfl

/-- On a cell with a bottom path ending in two generators, expansion after extraction factors the
  bottom
reduction into the whiskered prefix comparison followed by the outer binary comparison. -/
theorem expandExtractIso_hom_map_bottom_cons_cons {a b c d e g : O}
    {p : @Quiver.Path O H a b}
    (t : @Quiver.Path O H c d) (s : @Quiver.Hom O H d e) (h : @Quiver.Hom O H e g)
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b g}
    (α : D.Cell p (@Quiver.Path.cons O H c e g
      (@Quiver.Path.cons O H c d e t s) h)
      l r) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath p))
        (congrArg (@Quiver.Hom.toPath O H c g) (R.horizontal.rep_eq_composePath _))
        (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath l))
        (congrArg (@Quiver.Hom.toPath O V b g) (R.vertical.rep_eq_composePath r))
        (D.changeBottom (R.horizontal.mulIso (R.horizontal.rep (@Quiver.Path.cons O H c d e t s)) h)
          (D.changeBottom ((D.hWhiskerRight (@Quiver.Hom.toPath O H e g h)).mapIso
              (R.horizontal.repIso (@Quiver.Path.cons O H c d e t s)))
            (D.changeTop (R.horizontal.repIso p)
              (D.changeRight (R.vertical.repIso r) (D.changeLeft (R.vertical.repIso l) α))))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply,
    R.reduceCellEquiv_bottom_cons_cons t s h α]
  exact eq_of_heq (Cell.cast_heq_cast _ _ _ _ _ _ _ _ _)

/-- On an expanded extracted cell with a bottom boundary ending in two generators, the inverse
  comparison
restores the original path via the inverse outer and whiskered binary comparisons. -/
theorem expandExtractIso_inv_map_bottom_cons_cons {a b c d e g : O}
    {p : @Quiver.Path O H a b}
    (t : @Quiver.Path O H c d) (s : @Quiver.Hom O H d e) (h : @Quiver.Hom O H e g)
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b g}
    (α : R.extract.expand.Cell p (@Quiver.Path.cons O H c e g
      (@Quiver.Path.cons O H c d e t s) h)
      l r) :
    R.expandExtractIso.inv.map α =
      D.changeLeft (R.vertical.repIso l).symm
        (D.changeRight (R.vertical.repIso r).symm
          (D.changeTop (R.horizontal.repIso p).symm
            (D.changeBottom ((D.hWhiskerRight (@Quiver.Hom.toPath O H e g h)).mapIso
                (R.horizontal.repIso (@Quiver.Path.cons O H c d e t s))).symm
              (D.changeBottom (R.horizontal.mulIso (R.horizontal.rep (@Quiver.Path.cons O H c d e
                t s)) h).symm
                (Cell.cast (D := D.toDoubleCategoryStruct)
                  (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath p).symm)
                  (congrArg (@Quiver.Hom.toPath O H c g) (R.horizontal.rep_eq_composePath _).symm)
                  (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath l).symm)
                  (congrArg (@Quiver.Hom.toPath O V b g) (R.vertical.rep_eq_composePath r).symm)
                  α))))) := by
  rw [expandExtractIso_inv_map, expandExtractCellEquiv_symm_apply]
  -- `extract.expand.Cell` unfolds to the original singleton-boundary cell family;
  -- its boundary transports are therefore the same `Cell.cast` after rewriting.
  erw [R.reduceCellEquiv_symm_bottom_cons_cons t s h]
  rfl

/-- The comparison reduces a left path ending in two generators
using the whiskered prefix and outer binary comparisons. -/
theorem expandExtractIso_hom_map_left_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O V a b) (s : @Quiver.Hom O V b c) (h : @Quiver.Hom O V c d)
    {p : @Quiver.Path O H a e} {q : @Quiver.Path O H d g}
    {r : @Quiver.Path O V e g}
    (α : D.Cell p q (@Quiver.Path.cons O V a c d (@Quiver.Path.cons O V a b c t s) h) r) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath O H a e) (R.horizontal.rep_eq_composePath p))
        (congrArg (@Quiver.Hom.toPath O H d g) (R.horizontal.rep_eq_composePath q))
        (congrArg (@Quiver.Hom.toPath O V a d) (R.vertical.rep_eq_composePath _))
        (congrArg (@Quiver.Hom.toPath O V e g) (R.vertical.rep_eq_composePath r))
        (D.changeBottom (R.horizontal.repIso q)
          (D.changeTop (R.horizontal.repIso p)
            (D.changeRight (R.vertical.repIso r)
              (D.changeLeft (R.vertical.mulIso (R.vertical.rep (@Quiver.Path.cons O V a b c t s))
                h)
                (D.changeLeft ((D.transpose.hWhiskerRight (@Quiver.Hom.toPath O V c d h)).mapIso
                    (R.vertical.repIso (@Quiver.Path.cons O V a b c t s))) α))))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply]
  -- Expanded extracted cells are the original singleton-boundary cells.
  erw [R.reduceCellEquiv_left_cons_cons t s h]
  exact eq_of_heq (Cell.cast_heq_cast _ _ _ _ _ _ _ _ _)

/-- The inverse comparison restores a left path ending in two generators
using the whiskered prefix and outer binary comparisons. -/
theorem expandExtractIso_inv_map_left_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O V a b) (s : @Quiver.Hom O V b c) (h : @Quiver.Hom O V c d)
    {p : @Quiver.Path O H a e} {q : @Quiver.Path O H d g}
    {r : @Quiver.Path O V e g}
    (α : R.extract.expand.Cell p q (@Quiver.Path.cons O V a c d (@Quiver.Path.cons O V a b c t s)
      h) r) :
    R.expandExtractIso.inv.map α =
      D.changeLeft (((D.transpose.hWhiskerRight (@Quiver.Hom.toPath O V c d h)).mapIso
            (R.vertical.repIso (@Quiver.Path.cons O V a b c t s))).symm)
        (D.changeLeft ((R.vertical.mulIso (R.vertical.rep (@Quiver.Path.cons O V a b c t s))
          h).symm)
          (D.changeRight ((R.vertical.repIso r).symm)
            (D.changeTop ((R.horizontal.repIso p).symm)
              (D.changeBottom ((R.horizontal.repIso q).symm)
                (Cell.cast (D := D.toDoubleCategoryStruct)
                  (congrArg (@Quiver.Hom.toPath O H a e) (R.horizontal.rep_eq_composePath p).symm)
                  (congrArg (@Quiver.Hom.toPath O H d g) (R.horizontal.rep_eq_composePath q).symm)
                  (congrArg (@Quiver.Hom.toPath O V a d) (R.vertical.rep_eq_composePath _).symm)
                  (congrArg (@Quiver.Hom.toPath O V e g) (R.vertical.rep_eq_composePath r).symm)
                α))))) := by
  rw [expandExtractIso_inv_map, expandExtractCellEquiv_symm_apply]
  -- Expanded extracted cells are the original singleton-boundary cells.
  erw [R.reduceCellEquiv_symm_left_cons_cons t s h]
  rfl

/-- The comparison reduces a right path ending in two generators
using the whiskered prefix and outer binary comparisons. -/
theorem expandExtractIso_hom_map_right_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O V c d) (s : @Quiver.Hom O V d e) (h : @Quiver.Hom O V e g)
    {p : @Quiver.Path O H a c} {q : @Quiver.Path O H b g}
    {l : @Quiver.Path O V a b}
    (α : D.Cell p q l (@Quiver.Path.cons O V c e g (@Quiver.Path.cons O V c d e t s) h)) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath O H a c) (R.horizontal.rep_eq_composePath p))
        (congrArg (@Quiver.Hom.toPath O H b g) (R.horizontal.rep_eq_composePath q))
        (congrArg (@Quiver.Hom.toPath O V a b) (R.vertical.rep_eq_composePath l))
        (congrArg (@Quiver.Hom.toPath O V c g) (R.vertical.rep_eq_composePath _))
        (D.changeBottom (R.horizontal.repIso q)
          (D.changeTop (R.horizontal.repIso p)
            (D.changeRight (R.vertical.mulIso (R.vertical.rep (@Quiver.Path.cons O V c d e t s))
              h)
              (D.changeRight ((D.transpose.hWhiskerRight (@Quiver.Hom.toPath O V e g h)).mapIso
                  (R.vertical.repIso (@Quiver.Path.cons O V c d e t s)))
                (D.changeLeft (R.vertical.repIso l) α))))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply]
  -- Expanded extracted cells are the original singleton-boundary cells.
  erw [R.reduceCellEquiv_right_cons_cons t s h]
  exact eq_of_heq (Cell.cast_heq_cast _ _ _ _ _ _ _ _ _)

/-- The inverse comparison restores a right path ending in two generators
using the whiskered prefix and outer binary comparisons. -/
theorem expandExtractIso_inv_map_right_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O V c d) (s : @Quiver.Hom O V d e) (h : @Quiver.Hom O V e g)
    {p : @Quiver.Path O H a c} {q : @Quiver.Path O H b g}
    {l : @Quiver.Path O V a b}
    (α : R.extract.expand.Cell p q l (@Quiver.Path.cons O V c e g (@Quiver.Path.cons O V c d e t
      s) h)) :
    R.expandExtractIso.inv.map α =
      D.changeLeft ((R.vertical.repIso l).symm)
        (D.changeRight (((D.transpose.hWhiskerRight (@Quiver.Hom.toPath O V e g h)).mapIso
              (R.vertical.repIso (@Quiver.Path.cons O V c d e t s))).symm)
          (D.changeRight ((R.vertical.mulIso (R.vertical.rep (@Quiver.Path.cons O V c d e t s))
            h).symm)
            (D.changeTop ((R.horizontal.repIso p).symm)
              (D.changeBottom ((R.horizontal.repIso q).symm)
                (Cell.cast (D := D.toDoubleCategoryStruct)
                  (congrArg (@Quiver.Hom.toPath O H a c) (R.horizontal.rep_eq_composePath p).symm)
                  (congrArg (@Quiver.Hom.toPath O H b g) (R.horizontal.rep_eq_composePath q).symm)
                  (congrArg (@Quiver.Hom.toPath O V a b) (R.vertical.rep_eq_composePath l).symm)
                  (congrArg (@Quiver.Hom.toPath O V c g) (R.vertical.rep_eq_composePath _).symm)
                α))))) := by
  rw [expandExtractIso_inv_map, expandExtractCellEquiv_symm_apply]
  -- Expanded extracted cells are the original singleton-boundary cells.
  erw [R.reduceCellEquiv_symm_right_cons_cons t s h]
  rfl

end TauCeti.ImplicitDoubleCategory.Representation
