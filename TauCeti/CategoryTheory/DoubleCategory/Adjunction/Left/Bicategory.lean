/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Evaluation
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The horizontal bicategory of left-adjoint squares

The horizontal generators and globular squares of the left-adjoint double category
recover the original bicategory. Evaluation strictly preserves the chosen generator
identities and composites, and hence their whiskering, associators and unitors. It is
bijective on 2-cells and retains every original arrow, and evaluates the horizontal
concatenation comparisons `repCompIso` to `Quiver.Path.evalComp`. No strictness of the
original bicategory is assumed: only the intervening path bicategory is strict.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* Calle Sönne's strict pseudofunctor constructors in Mathlib.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory StrictDoubleCategory Quiver
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

/-- Evaluate horizontal path squares in the strict path bicategory, before evaluating paths.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def pathEvaluation : StrictPseudofunctor
    (leftAdjointDoubleCategory B).HorizontalBicategory (Paths B) :=
  (leftAdjointDoubleProjection B).mapHorizontalBicategory.comp
    (quintet.horizontalBicategoryEvaluation (Paths B))

@[simp]
theorem pathEvaluation_obj (a : (leftAdjointDoubleCategory B).HorizontalBicategory) :
    (pathEvaluation B).obj a = ⟨a.obj⟩ := (rfl)

@[simp]
theorem pathEvaluation_map {a b : (leftAdjointDoubleCategory B).HorizontalBicategory}
    (p : a ⟶ b) : (pathEvaluation B).map p = p.edge := (rfl)

/-- The path 2-cell is horizontal globular evaluation in the ambient bicategory. -/
@[simp]
theorem pathEvaluation_map₂
    {a b : (leftAdjointDoubleCategory B).HorizontalBicategory} {p q : a ⟶ b} (α : p ⟶ q) :
    (pathEvaluation B).map₂ α =
      (horizontalEvaluation B a.obj b.obj).map α := (rfl)

variable {B} in
/-- Horizontal globular evaluation preserves right whiskering by a path. -/
theorem horizontalEvaluation_hWhiskerRight {a b c : B}
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b} (α : p ⟶ q) (r : Path b c) :
    (horizontalEvaluation B a c).map (((leftAdjointDoubleCategory B).hWhiskerRight r).map α) =
      Path.whiskerRightEval ((horizontalEvaluation B a b).map α) r := by
  rw [horizontalEvaluation_map_eq_horizontalCellEquiv,
    horizontalEvaluation_map_eq_horizontalCellEquiv, hWhiskerRight_map_cell]
  refine (horizontalCellEquiv_hComp α.cell ((leftAdjointDoubleCategory B).vId r)).trans ?_
  rw [horizontalCellEquiv_vId, Bicategory.whiskerLeft_id, Category.id_comp]
  exact (Path.whiskerRightEval_def _ r).symm

variable {B} in
/-- Horizontal globular evaluation preserves left whiskering by a path. -/
theorem horizontalEvaluation_hWhiskerLeft {a b c : B} (p : Path a b)
    {q r : (leftAdjointDoubleCategory B).HorizontalGlobular b c} (α : q ⟶ r) :
    (horizontalEvaluation B a c).map (((leftAdjointDoubleCategory B).hWhiskerLeft p).map α) =
      Path.whiskerLeftEval p ((horizontalEvaluation B b c).map α) := by
  rw [horizontalEvaluation_map_eq_horizontalCellEquiv,
    horizontalEvaluation_map_eq_horizontalCellEquiv, hWhiskerLeft_map_cell]
  refine (horizontalCellEquiv_hComp ((leftAdjointDoubleCategory B).vId p) α.cell).trans ?_
  rw [horizontalCellEquiv_vId, Bicategory.id_whiskerRight, Category.id_comp]
  exact (Path.whiskerLeftEval_def p _).symm

private abbrev generatorEvaluationAux :
    (horizontalRepresentation B).GeneratorBicategory ⥤ᵖ B :=
  ((horizontalRepresentation B).singletonPseudofunctor.comp
    (pathEvaluation B).toPseudofunctor).comp (Paths.evaluation B)

private theorem generatorEvaluationAux_mapId
    (a : (horizontalRepresentation B).GeneratorBicategory) :
    (generatorEvaluationAux B).mapId a = Iso.refl (𝟙 a.obj) := by
  apply Iso.ext
  dsimp only [generatorEvaluationAux]
  rw [Pseudofunctor.comp_mapId_hom, Paths.evaluation_map₂, Paths.evaluation_mapId,
    Iso.refl_hom, Pseudofunctor.comp_mapId_hom,
    Paths.comp₂_def, pathEvaluation_map₂,
    StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom, Paths.eqToHom_def]
  simp only [StrictDoubleCategory.HorizontalRepresentation.singletonPseudofunctor,
    BicategoryInductionData.inclusion_mapId,
    StrictDoubleCategory.HorizontalRepresentation.inductionData_mapUnit, Iso.symm_hom]
  -- `inclusion` and `pathEvaluation` are exposed with identity object maps; evaluate
  -- the nullary comparison and reflexive equality transport directly.
  exact (congrArg₂ (fun σ τ ↦ (σ ≫ τ) ≫ 𝟙 (𝟙 a.obj))
      (horizontalRepresentation_unitIso_inv a.obj) (eqToHom_refl (𝟙 a.obj) rfl)).trans
    ((Category.comp_id _).trans ((Category.comp_id _).trans (Iso.refl_hom _).symm))

private theorem generatorEvaluationAux_mapComp
    {a b c : (horizontalRepresentation B).GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (generatorEvaluationAux B).mapComp f g = Iso.refl (f ≫ g : a.obj ⟶ c.obj) := by
  apply Iso.ext
  dsimp only [generatorEvaluationAux]
  rw [Pseudofunctor.comp_mapComp_hom, Paths.evaluation_map₂, Paths.evaluation_mapComp,
    Pseudofunctor.comp_mapComp_hom, Paths.comp₂_def, pathEvaluation_map₂,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, Paths.eqToHom_def]
  simp only [StrictDoubleCategory.HorizontalRepresentation.singletonPseudofunctor,
    BicategoryInductionData.inclusion_mapComp,
    StrictDoubleCategory.HorizontalRepresentation.inductionData_mapMul, Iso.symm_hom]
  -- `inclusion` and `pathEvaluation` are exposed with identity object and singleton-path
  -- maps; evaluate the binary comparison, reflexive transport, and two-singleton `evalComp`.
  have hmul := horizontalRepresentation_mulIso_inv (B := B)
    (f : a.obj ⟶ b.obj) (g : b.obj ⟶ c.obj)
  have heq := eqToHom_refl (f ≫ g : a.obj ⟶ c.obj) rfl
  have hcomp :
      (Quiver.Path.evalComp
        (((horizontalRepresentation B).inductionData.inclusion.comp
          (pathEvaluation B).toPseudofunctor).map f)
        (((horizontalRepresentation B).inductionData.inclusion.comp
          (pathEvaluation B).toPseudofunctor).map g)).hom =
      𝟙 (f ≫ g : a.obj ⟶ c.obj) :=
    (congrArg Iso.hom (Quiver.Path.evalComp_toPath_toPath
      (B := B) (f : a.obj ⟶ b.obj) (g : b.obj ⟶ c.obj))).trans
      (Iso.refl_hom (f ≫ g : a.obj ⟶ c.obj))
  have hleft := congrArg₂ (fun σ τ ↦ σ ≫ τ) hmul heq
  exact (congrArg₂ (fun u v ↦ u ≫ v) hleft hcomp).trans
    ((Category.comp_id _).trans ((Category.comp_id _).trans (Iso.refl_hom _).symm))

/-- Evaluation identifies the horizontal generator bicategory of left-adjoint squares
with the ambient bicategory, strictly preserving its specified operations and coherence.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def generatorEvaluation : StrictPseudofunctor
    (horizontalRepresentation B).GeneratorBicategory B where
  __ := ((horizontalRepresentation B).singletonPseudofunctor.comp
    (pathEvaluation B).toPseudofunctor).comp (Paths.evaluation B)
  map_id _ := rfl
  map_comp _ _ := rfl
  mapId_eq_eqToIso a := by exact generatorEvaluationAux_mapId B a
  mapComp_eq_eqToIso f g := by exact generatorEvaluationAux_mapComp B f g

variable {B} {a b c : (horizontalRepresentation B).GeneratorBicategory}

@[simp]
theorem generatorEvaluation_obj (a : (horizontalRepresentation B).GeneratorBicategory) :
    (generatorEvaluation B).obj a = a.obj := (rfl)

@[simp]
theorem generatorEvaluation_map (f : a ⟶ b) :
    (generatorEvaluation B).map f = (f : a.obj ⟶ b.obj) := (rfl)

/-- The cell map is precisely horizontal globular evaluation on singleton paths. -/
@[simp]
theorem generatorEvaluation_map₂ {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ α = (horizontalEvaluation B a.obj b.obj).map α.hom := (rfl)

@[simp]
theorem generatorEvaluation_mapId (a : (horizontalRepresentation B).GeneratorBicategory) :
    (generatorEvaluation B).mapId a = Iso.refl (𝟙 a.obj) :=
  generatorEvaluationAux_mapId B a

@[simp]
theorem generatorEvaluation_mapComp (f : a ⟶ b) (g : b ⟶ c) :
    (generatorEvaluation B).mapComp f g = Iso.refl (f ≫ g : a.obj ⟶ c.obj) :=
  generatorEvaluationAux_mapComp B f g

variable (B) in
/-- Every original 2-cell comes from a unique horizontal globular square between
singleton paths. -/
def fullyFaithfulGeneratorEvaluation (a b : (horizontalRepresentation B).GeneratorBicategory) :
    ((generatorEvaluation B).mapFunctor a b).FullyFaithful where
  preimage α := InducedCategory.homMk
    ((fullyFaithfulHorizontalEvaluation B a.obj b.obj).preimage α)
  map_preimage {X Y} α := by
    exact (fullyFaithfulHorizontalEvaluation B a.obj b.obj).map_preimage
      (X := ⟨@Quiver.Hom.toPath B inferInstance a.obj b.obj X⟩)
      (Y := ⟨@Quiver.Hom.toPath B inferInstance a.obj b.obj Y⟩) α
  preimage_map α := by
    apply InducedCategory.hom_ext
    exact (fullyFaithfulHorizontalEvaluation B a.obj b.obj).preimage_map α.hom

instance : ((generatorEvaluation B).mapFunctor a b).Full :=
  (fullyFaithfulGeneratorEvaluation B a b).full

instance : ((generatorEvaluation B).mapFunctor a b).Faithful :=
  (fullyFaithfulGeneratorEvaluation B a b).faithful

/-- Horizontal singleton evaluation sends the generator associator to the ambient associator. -/
theorem horizontalEvaluation_map_associator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (@CategoryTheory.Bicategory.associator (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom = (α_ f g h).hom :=
  eq_of_heq ((generatorEvaluation B).map₂_associator_hom_heq f g h)

variable (B)

/-- Insert each original arrow and 2-cell as a singleton horizontal globular square.
The object and arrow maps compute in dependent cell types. -/
@[expose]
def generatorInclusion : StrictPseudofunctor B
    (horizontalRepresentation B).GeneratorBicategory :=
  (generatorEvaluation B).sectionOf (fullyFaithfulGeneratorEvaluation B)
    (fun a ↦ ⟨a⟩) (fun f ↦ f) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem generatorInclusion_obj (a : B) : ((generatorInclusion B).obj a).obj = a := (rfl)

@[simp]
theorem generatorInclusion_map {a b : B} (f : a ⟶ b) :
    (generatorInclusion B).map f = f := (rfl)

/-- Inserting a `2`-cell of `B` into `GeneratorBicategory` acts by the preimage under
`fullyFaithfulGeneratorEvaluation` with singleton boundaries. -/
@[simp]
theorem generatorInclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ α =
      (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage (X := f) (Y := g) α :=
  (rfl)

/-- Removing the inserted singleton boundaries recovers the original 2-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorEvaluation_generatorInclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ ((generatorInclusion B).map₂ α) = α :=
  eq_of_heq (StrictPseudofunctor.map₂_sectionOf_map₂_heq (generatorEvaluation B)
    (fullyFaithfulGeneratorEvaluation B) (fun a ↦ ⟨a⟩) (fun f ↦ f)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) α)

/-- Reinsert the singleton boundaries of an evaluated globular square. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorInclusion_generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ ((generatorEvaluation B).map₂ α) = α :=
  eq_of_heq (StrictPseudofunctor.sectionOf_map₂_map₂_heq (generatorEvaluation B)
    (fullyFaithfulGeneratorEvaluation B) (fun a ↦ ⟨a⟩) (fun f ↦ f)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) α)

/-- Evaluation after insertion is the identity, including all comparison data. -/
@[simp]
theorem generatorInclusion_comp_generatorEvaluation :
    (generatorInclusion B).comp (generatorEvaluation B) = StrictPseudofunctor.id B :=
  StrictPseudofunctor.sectionOf_comp_self (generatorEvaluation B)
    (fullyFaithfulGeneratorEvaluation B) (fun a ↦ ⟨a⟩) (fun f ↦ f)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Insertion after evaluation recovers the full horizontal generator bicategory. -/
@[simp]
theorem generatorEvaluation_comp_generatorInclusion :
    (generatorEvaluation B).comp (generatorInclusion B) =
      StrictPseudofunctor.id (horizontalRepresentation B).GeneratorBicategory :=
  StrictPseudofunctor.comp_sectionOf_self (generatorEvaluation B)
    (fullyFaithfulGeneratorEvaluation B) (fun a ↦ ⟨a⟩) (fun f ↦ f)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Horizontal evaluation preserves path pasting and the chosen representation comparisons. -/
@[expose]
def horizontalPathEvaluation : (horizontalRepresentation B).PathEvaluation where
  unit_eq _ := rfl
  mul_eq _ _ := rfl
  map {a b} {_ _} α := (horizontalEvaluation B a b).map α
  map_id p := (horizontalEvaluation B _ _).map_id p
  map_comp α β := (horizontalEvaluation B _ _).map_comp α β
  map_whiskerLeft {_ _ _} p {_ _} α := horizontalEvaluation_hWhiskerLeft p α
  map_whiskerRight {_ _ _} {_ _} α r := horizontalEvaluation_hWhiskerRight α r
  map_unitIso_hom a := horizontalRepresentation_unitIso_hom a
  map_mulIso_hom f g := horizontalRepresentation_mulIso_hom f g

/-- Evaluating right whiskering of a horizontal globular cell between nonempty paths by a
singleton path simply whiskers the evaluated 2-cell on the right by that arrow. -/
@[simp]
theorem horizontalEvaluation_hWhiskerRight_toPath {B : Type u} [Bicategory.{w, v} B]
    {a b c b' d : B} {p : Quiver.Path a b} {g : b ⟶ c}
    {q : Quiver.Path a b'} {h : b' ⟶ c}
    (α : (⟨p.cons g⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a c) ⟶ ⟨q.cons h⟩)
    (f : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (((leftAdjointDoubleCategory B).hWhiskerRight f.toPath).map α) =
      (horizontalEvaluation B a c).map α ▷ f :=
  (horizontalPathEvaluation B).map_whiskerRight_toPath α f

/-- Evaluating the recursive horizontal representation isomorphism gives the equality
isomorphism identifying the evaluated path with its representative. -/
@[simp]
theorem horizontalRepresentation_repIso_hom {B : Type u} [Bicategory.{w, v} B]
    {a b : B} (p : Quiver.Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).hom =
      eqToHom (horizontalRepresentation_rep p).symm :=
  (horizontalPathEvaluation B).map_repIso_hom p

/-- Evaluating the inverse recursive horizontal comparison gives the opposite equality map. -/
@[simp]
theorem horizontalRepresentation_repIso_inv {B : Type u} [Bicategory.{w, v} B]
    {a b : B} (p : Quiver.Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).inv =
      eqToHom (horizontalRepresentation_rep p) :=
  (horizontalPathEvaluation B).map_repIso_inv p

variable {B}

/-- Horizontal globular evaluation sends `repCompIso` of arbitrary horizontal paths to
`Path.evalComp`, flanked by the canonical path-evaluation equalities. -/
theorem horizontalEvaluation_repCompIso_hom {a b c : B}
    (p : Path a b) (q : Path b c) :
    (horizontalEvaluation B a c).map
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom =
      eqToHom (horizontalRepresentation_rep (p.comp q)) ≫
        (Path.evalComp p q).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep p).symm
          (horizontalRepresentation_rep q).symm) :=
  (horizontalPathEvaluation B).map_repCompIso_hom p q

/-- Isomorphism form of `leftAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom`. -/
theorem horizontalEvaluation_repCompIso {a b c : B}
    (p : Path a b) (q : Path b c) :
    (horizontalEvaluation B a c).mapIso
        (((leftAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (horizontalRepresentation_rep (p.comp q)) ≪≫
        Path.evalComp p q ≪≫
        eqToIso (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep p).symm
          (horizontalRepresentation_rep q).symm) :=
  Iso.ext (horizontalEvaluation_repCompIso_hom p q)

/-- Evaluating the inverse horizontal `repCompIso` yields the inverse `Path.evalComp`. -/
theorem horizontalEvaluation_repCompIso_inv {a b c : B}
    (p : Path a b) (q : Path b c) :
    (horizontalEvaluation B a c).map
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom =
      eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep p)
          (horizontalRepresentation_rep q)) ≫
        (Path.evalComp p q).inv ≫
        eqToHom (horizontalRepresentation_rep (p.comp q)).symm :=
  (horizontalPathEvaluation B).map_repCompIso_inv p q

/-- Under `cellEquiv`, the forward horizontal `repCompIso` cell evaluates to `Path.evalComp.hom`
flanked by the evaluation equalities and horizontal globular unitors. -/
theorem cellEquiv_horizontalRepresentation_repCompIso_hom {a b c : B}
    (p : Path a b) (q : Path b c) :
    cellEquiv ((horizontalRepresentation B).rep (p.comp q)).toPath
        (((horizontalRepresentation B).rep p).toPath.eval ≫
          ((horizontalRepresentation B).rep q).toPath.eval).toPath
        (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) c)
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell =
      (ρ_ ((horizontalRepresentation B).rep (p.comp q)).toPath.eval).hom ≫
        (eqToHom (horizontalRepresentation_rep (p.comp q)) ≫
          (Path.evalComp p q).hom ≫
          eqToHom (congrArg₂ (· ≫ ·)
            (horizontalRepresentation_rep p).symm
            (horizontalRepresentation_rep q).symm)) ≫
        (λ_ (((horizontalRepresentation B).rep p).toPath.eval ≫
          ((horizontalRepresentation B).rep q).toPath.eval).toPath.eval).inv := by
  exact (cellEquiv_horizontalGlobular
      ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom).trans
    (congrArg (fun σ ↦ (ρ_ _).hom ≫ σ ≫ (λ_ _).inv) (horizontalEvaluation_repCompIso_hom p q))

/-- Under `cellEquiv`, the inverse horizontal `repCompIso` cell evaluates to `Path.evalComp.inv`
flanked by the evaluation equalities and horizontal globular unitors. -/
theorem cellEquiv_horizontalRepresentation_repCompIso_inv {a b c : B}
    (p : Path a b) (q : Path b c) :
    cellEquiv (((horizontalRepresentation B).rep p).toPath.eval ≫
          ((horizontalRepresentation B).rep q).toPath.eval).toPath
        ((horizontalRepresentation B).rep (p.comp q)).toPath
        (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) c)
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell =
      (ρ_ (((horizontalRepresentation B).rep p).toPath.eval ≫
          ((horizontalRepresentation B).rep q).toPath.eval).toPath.eval).hom ≫
        (eqToHom (congrArg₂ (· ≫ ·)
            (horizontalRepresentation_rep p)
            (horizontalRepresentation_rep q)) ≫
          (Path.evalComp p q).inv ≫
          eqToHom (horizontalRepresentation_rep (p.comp q)).symm) ≫
        (λ_ ((horizontalRepresentation B).rep (p.comp q)).toPath.eval).inv := by
  exact (cellEquiv_horizontalGlobular
      ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom).trans
    (congrArg (fun σ ↦ (ρ_ _).hom ≫ σ ≫ (λ_ _).inv) (horizontalEvaluation_repCompIso_inv p q))

end TauCeti.Bicategory.leftAdjointDoubleCategory
