/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# The horizontal bicategory of left-adjoint squares

The horizontal generators and globular squares of the left-adjoint double category
recover the original bicategory. Evaluation strictly preserves the chosen generator
identities and composites, and hence their whiskering, associators and unitors. It is
bijective on 2-cells and retains every original arrow. No strictness of the original
bicategory is assumed: only the intervening path bicategory is strict.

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
  let hr : ((⟨b⟩ : (leftAdjointDoubleCategory B).HorizontalBicategory) ⟶ ⟨c⟩) := ⟨r⟩
  have hm := (pathEvaluation B).toPseudofunctor.map₂_whisker_right
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (f := p) (g := q) α hr
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at hm
  erw [Paths.whiskerRight_def, Paths.comp₂_def, Paths.comp₂_def] at hm
  erw [Paths.eqToHom_def rfl, Paths.eqToHom_def rfl] at hm
  -- The strict comparison endpoints compute to the same paths; expose their identities
  -- before simp, which does not unfold the projection's object map at implicit transparency.
  change _ = 𝟙 _ ≫ Path.whiskerRightEval ((horizontalEvaluation B a b).map α) r ≫ 𝟙 _ at hm
  simp only [Category.id_comp, Category.comp_id] at hm
  -- Path evaluation and globular evaluation have the same underlying cell map.
  exact hm.trans rfl

variable {B} in
/-- Horizontal globular evaluation preserves left whiskering by a path. -/
theorem horizontalEvaluation_hWhiskerLeft {a b c : B} (p : Path a b)
    {q r : (leftAdjointDoubleCategory B).HorizontalGlobular b c} (α : q ⟶ r) :
    (horizontalEvaluation B a c).map (((leftAdjointDoubleCategory B).hWhiskerLeft p).map α) =
      Path.whiskerLeftEval p ((horizontalEvaluation B b c).map α) := by
  let hp : ((⟨a⟩ : (leftAdjointDoubleCategory B).HorizontalBicategory) ⟶ ⟨b⟩) := ⟨p⟩
  have hm := (pathEvaluation B).toPseudofunctor.map₂_whisker_left
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) hp (g := q) (h := r) α
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at hm
  erw [Paths.whiskerLeft_def, Paths.comp₂_def, Paths.comp₂_def] at hm
  erw [Paths.eqToHom_def rfl, Paths.eqToHom_def rfl] at hm
  -- The strict comparison endpoints compute to the same paths; expose their identities
  -- before simp, which does not unfold the projection's object map at implicit transparency.
  change _ = 𝟙 _ ≫ Path.whiskerLeftEval p ((horizontalEvaluation B b c).map α) ≫ 𝟙 _ at hm
  simp only [Category.id_comp, Category.comp_id] at hm
  -- Path evaluation and globular evaluation have the same underlying cell map.
  exact hm.trans rfl

private abbrev generatorEvaluationAux :
    (horizontalRepresentation B).GeneratorBicategory ⥤ᵖ B :=
  ((horizontalRepresentation B).singletonPseudofunctor.comp
    (pathEvaluation B).toPseudofunctor).comp (Paths.evaluation B)

private theorem generatorEvaluationAux_mapId
    (a : (horizontalRepresentation B).GeneratorBicategory) :
    (generatorEvaluationAux B).mapId a = Iso.refl (𝟙 a.obj) := by
  dsimp only [generatorEvaluationAux]
  rw [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapId,
    StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso]
  apply Iso.ext
  -- Normalize the mapped identity comparison before evaluating the globular cell.
  erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_eqToHom]
  change ((horizontalEvaluation B a.obj a.obj).map
    ((horizontalRepresentation B).unitIso a.obj).inv ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  rw [horizontalRepresentation_unitIso_inv]
  -- Normalize the evaluated empty path and chosen identity generator.
  change (𝟙 (𝟙 a.obj) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp only [Category.id_comp]

private theorem generatorEvaluationAux_mapComp
    {a b c : (horizontalRepresentation B).GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (generatorEvaluationAux B).mapComp f g = Iso.refl (f ≫ g : a.obj ⟶ c.obj) := by
  dsimp only [generatorEvaluationAux]
  rw [Pseudofunctor.comp_mapComp, Pseudofunctor.comp_mapComp,
    StrictPseudofunctor.mapComp_eq_eqToIso]
  apply Iso.ext
  -- The final comparison splits two singletons; strictness removes the intervening one.
  erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_eqToHom]
  change ((horizontalEvaluation B a.obj c.obj).map
    ((horizontalRepresentation B).mulIso f g).inv ≫ 𝟙 _) ≫
      (Quiver.Path.evalComp (@Quiver.Hom.toPath B inferInstance a.obj b.obj f)
        (@Quiver.Hom.toPath B inferInstance b.obj c.obj g)).hom = 𝟙 _
  rw [horizontalRepresentation_mulIso_inv]
  erw [Quiver.Path.evalComp_toPath, Quiver.Path.evalCons_cons]
  -- Normalize the evaluations of the singleton and binary paths.
  change (𝟙 (f ≫ g : a.obj ⟶ c.obj) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp only [Category.id_comp]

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

private theorem preimage_whiskerLeft {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c}
    (α : g ⟶ g') :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨c⟩).preimage (X := f ≫ g) (Y := f ≫ g') (f ◁ α) =
      @CategoryTheory.Bicategory.whiskerLeft (horizontalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ ⟨c⟩ f g g'
        ((fullyFaithfulGeneratorEvaluation B ⟨b⟩ ⟨c⟩).preimage (X := g) (Y := g') α) := by
  have hp := Pseudofunctor.preimage_whiskerLeft
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩)
    f (g := g) (g' := g') α
  simp only [generatorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv] at hp
  erw [Category.id_comp, Category.comp_id] at hp
  exact hp

private theorem preimage_whiskerRight {a b c : B} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨c⟩).preimage (X := f ≫ g) (Y := f' ≫ g) (α ▷ g) =
      @CategoryTheory.Bicategory.whiskerRight (horizontalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ ⟨c⟩ f f'
        ((fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage (X := f) (Y := f') α) g := by
  have hp := Pseudofunctor.preimage_whiskerRight
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩)
    (f := f) (f' := f') α g
  simp only [generatorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv] at hp
  erw [Category.id_comp, Category.comp_id] at hp
  exact hp

private theorem preimage_leftUnitor {a b : B} (f : a ⟶ b) :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage
      (X := 𝟙 a ≫ f) (Y := f) (λ_ f).hom =
        (@CategoryTheory.Bicategory.leftUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ f).hom := by
  have hp := Pseudofunctor.preimage_leftUnitor
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩)
    f
  simp only [generatorEvaluation_mapComp, generatorEvaluation_mapId, Iso.refl_hom] at hp
  erw [CategoryTheory.Bicategory.id_whiskerRight, Category.id_comp, Category.id_comp] at hp
  exact hp

private theorem preimage_rightUnitor {a b : B} (f : a ⟶ b) :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage
      (X := f ≫ 𝟙 b) (Y := f) (ρ_ f).hom =
        (@CategoryTheory.Bicategory.rightUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ f).hom := by
  have hp := Pseudofunctor.preimage_rightUnitor
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩)
    f
  simp only [generatorEvaluation_mapComp, generatorEvaluation_mapId, Iso.refl_hom] at hp
  erw [CategoryTheory.Bicategory.whiskerLeft_id, Category.id_comp, Category.id_comp] at hp
  exact hp

private theorem preimage_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨d⟩).preimage
      (X := (f ≫ g) ≫ h) (Y := f ≫ g ≫ h) (α_ f g h).hom =
        (@CategoryTheory.Bicategory.associator (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom := by
  have hp := Pseudofunctor.preimage_associator
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩)
    f g h
  simp only [generatorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv] at hp
  erw [CategoryTheory.Bicategory.id_whiskerRight, CategoryTheory.Bicategory.whiskerLeft_id,
    Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id] at hp
  exact hp

/-- Horizontal singleton evaluation sends the generator associator to the ambient associator. -/
theorem horizontalEvaluation_map_associator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (@CategoryTheory.Bicategory.associator (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom = (α_ f g h).hom := by
  have ha := (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨d⟩).map_preimage
    (X := (f ≫ g) ≫ h) (Y := f ≫ g ≫ h) (α_ f g h).hom
  rw [preimage_associator] at ha
  exact ha

variable (B)

/-- Insert each original arrow and 2-cell as a singleton horizontal globular square.
The object and arrow maps compute in dependent cell types. -/
@[expose]
def generatorInclusion : StrictPseudofunctor B
    (horizontalRepresentation B).GeneratorBicategory :=
  StrictPseudofunctor.mk' {
    obj a := ⟨a⟩
    map f := f
    map₂ {a b} {f g} α := (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage
      (X := f) (Y := g) α
    map₂_id f := (fullyFaithfulGeneratorEvaluation B _ _).preimage_id (X := f)
    map₂_comp {a b} {f g h} α β :=
      (fullyFaithfulGeneratorEvaluation B _ _).preimage_comp (X := f) (Y := g) (Z := h) α β
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left f _ _ α := by
      erw [Category.id_comp, Category.comp_id]
      exact preimage_whiskerLeft f α
    map₂_whisker_right α g := by
      erw [Category.id_comp, Category.comp_id]
      exact preimage_whiskerRight α g
    map₂_left_unitor f := by
      erw [Category.id_comp]
      exact preimage_leftUnitor f
    map₂_right_unitor f := by
      erw [Category.id_comp]
      exact preimage_rightUnitor f
    map₂_associator f g h := by
      erw [Category.id_comp, Category.comp_id]
      exact preimage_associator f g h }

@[simp]
theorem generatorInclusion_obj (a : B) : ((generatorInclusion B).obj a).obj = a := (rfl)

@[simp]
theorem generatorInclusion_map {a b : B} (f : a ⟶ b) :
    (generatorInclusion B).map f = f := (rfl)

/-- Removing the inserted singleton boundaries recovers the original 2-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorEvaluation_generatorInclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ ((generatorInclusion B).map₂ α) = α :=
  (fullyFaithfulGeneratorEvaluation B _ _).map_preimage (X := f) (Y := g) α

/-- Reinsert the singleton boundaries of an evaluated globular square. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorInclusion_generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ ((generatorEvaluation B).map₂ α) = α :=
  (fullyFaithfulGeneratorEvaluation B a b).preimage_map α

/-- Evaluation after insertion is the identity, including all comparison data. -/
@[simp]
theorem generatorInclusion_comp_generatorEvaluation :
    (generatorInclusion B).comp (generatorEvaluation B) = StrictPseudofunctor.id B := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq (generatorEvaluation_generatorInclusion_map₂ B α)

/-- Insertion after evaluation recovers the full horizontal generator bicategory. -/
@[simp]
theorem generatorEvaluation_comp_generatorInclusion :
    (generatorEvaluation B).comp (generatorInclusion B) =
      StrictPseudofunctor.id (horizontalRepresentation B).GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq ((fullyFaithfulGeneratorEvaluation B a b).preimage_map α)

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
      (horizontalEvaluation B a c).map α ▷ f := by
  -- `hWhiskerRight` is bicategorical right whiskering in the horizontal globular bicategory.
  change (pathEvaluation B).map₂
    (@CategoryTheory.Bicategory.whiskerRight (leftAdjointDoubleCategory B).HorizontalBicategory
      _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _ α ⟨f.toPath⟩) = _
  rw [(pathEvaluation B).map₂_whisker_right, StrictPseudofunctor.mapComp_eq_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso]
  simp only [pathEvaluation_map₂, eqToIso.hom, eqToIso.inv, Paths.eqToHom_def]
  -- Unfold the evaluated globular endpoints to apply the path-whiskering formula.
  erw [Paths.whiskerRight_toPath]
  -- The strict path projection preserves concatenation definitionally, so its constraints
  -- are reflexive; normalize only these outer comparison transports.
  change 𝟙 _ ≫ (horizontalEvaluation B a c).map α ▷ f ≫ 𝟙 _ = _
  simp

/-- Evaluating the recursive horizontal representation isomorphism gives the equality
isomorphism identifying the evaluated path with its representative. -/
@[simp]
theorem horizontalRepresentation_repIso_hom {B : Type u} [Bicategory.{w, v} B]
    {a b : B} (p : Quiver.Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).hom =
      eqToHom (horizontalRepresentation_rep p).symm := by
  induction p with
  | nil =>
    -- `HorizontalGlobular` endpoints compute `edgeId` to `Path.nil`.
    erw [HorizontalRepresentation.repIso_nil, horizontalRepresentation_unitIso_hom]
    rfl
  | cons p f ih =>
    cases p with
    | nil =>
      -- Singleton endpoints compute `Quiver.Hom.toPath` to `nil.cons f`.
      erw [HorizontalRepresentation.repIso_cons_nil, Iso.refl_hom,
        (horizontalEvaluation B a _).map_id]
      rfl
    | cons p g =>
      -- erw identifies the globular endpoints with the evaluated path endpoints.
      erw [HorizontalRepresentation.repIso_cons_cons, Iso.trans_hom, Functor.map_comp,
        horizontalRepresentation_mulIso_hom, Category.comp_id]
      exact (horizontalEvaluation_hWhiskerRight_toPath (q := .nil)
        ((horizontalRepresentation B).repIso (p.cons g)).hom f).trans
        (by
          -- The evaluation functor object unfolds to the corresponding path composite.
          erw [ih, CategoryTheory.Bicategory.eqToHom_whiskerRight]
          rfl)

/-- Evaluating the inverse recursive horizontal comparison gives the opposite equality map. -/
@[simp]
theorem horizontalRepresentation_repIso_inv {B : Type u} [Bicategory.{w, v} B]
    {a b : B} (p : Quiver.Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).inv =
      eqToHom (horizontalRepresentation_rep p) := by
  have h : (horizontalEvaluation B a b).mapIso ((horizontalRepresentation B).repIso p) =
      eqToIso (horizontalRepresentation_rep p).symm :=
    Iso.ext (horizontalRepresentation_repIso_hom p)
  exact congrArg Iso.inv h

end TauCeti.Bicategory.leftAdjointDoubleCategory
