/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Evaluation
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strictness of represented generators in an expansion

The generators of an expanded strict double category are its original edges. Their chosen
composition and identity satisfy the original category laws. Evaluation identifies their
derived bicategory coherence with the equality isomorphisms of those laws.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Proposition 3.13.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct
open scoped Bicategory

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

private abbrev generatorEvaluation :
    D.expandHorizontalRepresentation.GeneratorBicategory ⥤ᵖ D.HorizontalBicategory :=
  D.expandHorizontalRepresentation.singletonPseudofunctor.comp
    D.expandEval.mapHorizontalBicategory.toPseudofunctor

private theorem generatorEvaluation_map_id
    (a : D.expandHorizontalRepresentation.GeneratorBicategory) :
    D.generatorEvaluation.map (𝟙 a) = 𝟙 (D.generatorEvaluation.obj a) :=
  HorizontalGlobular.ext (@composePath_toPath O H _ _ (edgeId H a.obj))

private theorem generatorEvaluation_map_comp
    {a b c : D.expandHorizontalRepresentation.GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    D.generatorEvaluation.map (f ≫ g) = D.generatorEvaluation.map f ≫ D.generatorEvaluation.map g :=
  HorizontalGlobular.ext ((@composePath_toPath O H _ _ (edgeComp H f g)).trans
    (congrArg₂ (edgeComp H) (@composePath_toPath O H _ _ f).symm
      (@composePath_toPath O H _ _ g).symm))

private theorem generatorEvaluation_mapId
    (a : D.expandHorizontalRepresentation.GeneratorBicategory) :
    D.generatorEvaluation.mapId a = eqToIso (D.generatorEvaluation_map_id a) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  rw [Pseudofunctor.comp_mapId_hom, HorizontalGlobular.comp_cell,
    StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom, eqToIso.hom,
    HorizontalGlobular.eqToHom_cell, HorizontalGlobular.eqToHom_cell,
    vComp_cast_bottom, D.vComp_vId, StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell,
    D.expandEval_map, BicategoryInductionData.inclusion_mapId,
    HorizontalRepresentation.inductionData_mapUnit, Iso.symm_hom,
    D.expandHorizontalRepresentation_unitIso, D.expandHorizontalIso_inv_cell]
  simp only [Cell.cast_cast]
  have hedge :
      @composePath O H _ _ (@Quiver.Hom.toPath O H.toQuiver a.obj a.obj (edgeId H a.obj)) =
        (D.generatorEvaluation.map (𝟙 a)).edge := by
    rw [Pseudofunctor.comp_map, StrictDoubleFunctor.mapHorizontalBicategory_map_edge,
      D.expandEval_hMap, BicategoryInductionData.inclusion_map]
    exact (@composePath_toPath O H _ _ (edgeId H a.obj)).trans
      (@composePath_toPath O H _ _ (D.expandHorizontalRepresentation.unit a.obj)).symm
  exact eq_of_heq ((Cell.cast_heq ..).trans ((Cell.cast_heq ..).trans ((Cell.cast_heq ..).trans
    ((Cell.cast_heq ..).trans ((congr_arg_heq D.vId hedge).trans (Cell.cast_heq ..).symm)))))

private theorem generatorEvaluation_mapComp
    {a b c : D.expandHorizontalRepresentation.GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    D.generatorEvaluation.mapComp f g = eqToIso (D.generatorEvaluation_map_comp f g) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  rw [Pseudofunctor.comp_mapComp_hom, HorizontalGlobular.comp_cell,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.hom,
    HorizontalGlobular.eqToHom_cell, HorizontalGlobular.eqToHom_cell,
    vComp_cast_bottom, D.vComp_vId, StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell,
    D.expandEval_map, BicategoryInductionData.inclusion_mapComp,
    HorizontalRepresentation.inductionData_mapMul, Iso.symm_hom,
    D.expandHorizontalRepresentation_mulIso, D.expandHorizontalIso_inv_cell]
  simp only [Cell.cast_cast]
  have hedge :
      @composePath O H _ _ (@Quiver.Hom.toPath O H.toQuiver a.obj c.obj (edgeComp H f g)) =
        (D.generatorEvaluation.map (f ≫ g)).edge := by
    rw [Pseudofunctor.comp_map, StrictDoubleFunctor.mapHorizontalBicategory_map_edge,
      D.expandEval_hMap, BicategoryInductionData.inclusion_map]
    exact (@composePath_toPath O H _ _ (edgeComp H f g)).trans
      (@composePath_toPath O H _ _ (D.expandHorizontalRepresentation.mul f g)).symm
  exact eq_of_heq ((Cell.cast_heq ..).trans ((Cell.cast_heq ..).trans ((Cell.cast_heq ..).trans
    ((Cell.cast_heq ..).trans ((congr_arg_heq D.vId hedge).trans (Cell.cast_heq ..).symm)))))

/-- Evaluate represented generators as a strict pseudofunctor to the original globular
bicategory. The derived binary and nullary comparisons evaluate to equality isomorphisms.
The body is exposed so that object and cell maps compute in dependent cell formulas. -/
@[expose]
def expandGeneratorEval : StrictPseudofunctor
    D.expandHorizontalRepresentation.GeneratorBicategory D.HorizontalBicategory where
  __ := D.expandHorizontalRepresentation.singletonPseudofunctor.comp
    D.expandEval.mapHorizontalBicategory.toPseudofunctor
  map_id := by exact generatorEvaluation_map_id D
  mapId_eq_eqToIso := by exact generatorEvaluation_mapId D
  map_comp := by exact generatorEvaluation_map_comp D
  mapComp_eq_eqToIso := by exact generatorEvaluation_mapComp D

@[simp]
theorem expandGeneratorEval_obj_obj (a : D.expandHorizontalRepresentation.GeneratorBicategory) :
    (D.expandGeneratorEval.obj a).obj = a.obj := (rfl)

/-- A generator evaluates to its original edge. -/
@[simp]
theorem expandGeneratorEval_map_edge
    {a b : D.expandHorizontalRepresentation.GeneratorBicategory} (f : a ⟶ b) :
    (D.expandGeneratorEval.map f).edge = f :=
  @composePath_toPath O H _ _ f

@[simp]
theorem expandGeneratorEval_map₂_cell
    {a b : D.expandHorizontalRepresentation.GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (D.expandGeneratorEval.map₂ α).cell = α.hom.cell := (rfl)

/-- Evaluation is fully faithful on the hom-categories of represented generators. -/
def fullyFaithfulExpandGeneratorEval
    (a b : D.expandHorizontalRepresentation.GeneratorBicategory) :
    (D.expandGeneratorEval.mapFunctor a b).FullyFaithful where
  preimage α := InducedCategory.homMk ⟨α.cell⟩

instance (a b : D.expandHorizontalRepresentation.GeneratorBicategory) :
    (D.expandGeneratorEval.mapFunctor a b).Full :=
  (D.fullyFaithfulExpandGeneratorEval a b).full

instance (a b : D.expandHorizontalRepresentation.GeneratorBicategory) :
    (D.expandGeneratorEval.mapFunctor a b).Faithful :=
  (D.fullyFaithfulExpandGeneratorEval a b).faithful

/-- The bicategory induced by the horizontal representation of expansion is strict,
including its derived unitors and associators. -/
instance expandHorizontalRepresentation_strict :
    Bicategory.Strict D.expandHorizontalRepresentation.GeneratorBicategory :=
  D.expandGeneratorEval.strict_of_faithful
    (fun f ↦ Category.id_comp (self := H) f)
    (fun f ↦ Category.comp_id (self := H) f)
    (fun f g h ↦ Category.assoc (self := H) f g h)

/-- The horizontal part of the chosen two-directional representation has a strict
induced bicategory. -/
instance expandRepresentation_horizontal_strict :
    Bicategory.Strict D.expandRepresentation.horizontal.GeneratorBicategory := by
  rw [D.expandRepresentation_horizontal]
  infer_instance

/-- The bicategory induced by the vertical representation of expansion is strict.
It is the horizontal result applied to the transposed original double category. -/
instance expandRepresentation_vertical_strict :
    Bicategory.Strict D.expandRepresentation.vertical.GeneratorBicategory := by
  rw [D.expandRepresentation_vertical]
  have transport {D₁ D₂ : StrictDoubleCategory.{s} O (pathCategory O V.toQuiver)
      (pathCategory O H.toQuiver)} (e : D₁ = D₂) (R : D₁.HorizontalRepresentation)
      (hR : Bicategory.Strict R.GeneratorBicategory) :
      Bicategory.Strict (e ▸ R).GeneratorBicategory := by
    cases e
    exact hR
  exact transport D.expand_transpose _ (expandHorizontalRepresentation_strict D.transpose)

end TauCeti.StrictDoubleCategory
