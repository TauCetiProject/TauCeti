/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Recovering a bicategory and its path 2-category from the globular path presentation

The strict path 2-category `TauCeti.Bicategory.Paths B` embeds into the horizontal globular
bicategory of `TauCeti.Bicategory.Paths.implicitDoubleCategory B` via `pathInclusion`,
constructed using `StrictPseudofunctor.sectionOf` as a strict two-sided inverse to
`pathEvaluation`.

Similarly, inserting original arrows and 2-cells as singleton horizontal globular cells via
`generatorInclusion`, also constructed via `StrictPseudofunctor.sectionOf` as a strict two-sided
inverse to `generatorEvaluation`, identifies the represented generator bicategory strictly with
`B` (preserving whiskering, unitors, associators, and strictness). Composing
`generatorInclusion` with the singleton inclusion and `pathEvaluation` recovers
`Paths.singleton`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5, Proposition 2.7, and
  comparisons 2.9–2.10.
* Calle Sönne's strict pseudofunctor constructors in Mathlib.
-/

public section

universe w v u

namespace TauCeti.Bicategory.Paths

open CategoryTheory CategoryTheory.Bicategory Quiver TauCeti.StrictDoubleCategory
open scoped Bicategory

variable (B : Type u) [bicB : Bicategory.{w, v} B]

/-! ### Strict 2-isomorphism between `Paths B` and `HorizontalBicategory` -/

/-- Insert the strict path bicategory into the horizontal globular bicategory of its
empty-vertical double presentation. The object and arrow maps compute in dependent 2-cell
types. -/
@[expose]
def pathInclusion :
    StrictPseudofunctor (Paths B) (implicitDoubleCategory B).HorizontalBicategory :=
  (pathEvaluation B).sectionOf (fullyFaithfulPathEvaluation B)
    (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem pathInclusion_obj (a : Paths B) : ((pathInclusion B).obj a).obj = a.as := (rfl)

@[simp]
theorem pathInclusion_map {a b : Paths B} (p : a ⟶ b) : ((pathInclusion B).map p).edge = p := (rfl)

/-- Evaluating an inserted path cell recovers the original 2-cell in `B`. -/
@[simp]
theorem pathInclusion_map₂ {a b : Paths B} {p q : a ⟶ b} (θ : p ⟶ q) :
    pathCellEquiv p q ((pathInclusion B).map₂ θ).cell = θ :=
  eq_of_heq (StrictPseudofunctor.map₂_sectionOf_map₂_heq (pathEvaluation B)
    (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) θ)

/-- Evaluating an inserted path cell along `pathEvaluation` recovers the original 2-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem pathEvaluation_pathInclusion_map₂ {a b : Paths B} {p q : a ⟶ b} (θ : p ⟶ q) :
    (pathEvaluation B).map₂ ((pathInclusion B).map₂ θ) = θ :=
  pathInclusion_map₂ B θ

/-- Reinserting the globular wrapper recovers an evaluated globular cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem pathInclusion_pathEvaluation_map₂
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p q : a ⟶ b} (α : p ⟶ q) :
    (pathInclusion B).map₂ ((pathEvaluation B).map₂ α) = α :=
  eq_of_heq (StrictPseudofunctor.sectionOf_map₂_map₂_heq (pathEvaluation B)
    (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) α)

/-- Evaluating after insertion is the identity strict 2-functor on `Paths B`. -/
@[simp]
theorem pathInclusion_comp_pathEvaluation :
    (pathInclusion B).comp (pathEvaluation B) = StrictPseudofunctor.id (Paths B) :=
  StrictPseudofunctor.sectionOf_comp_self (pathEvaluation B)
    (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Insertion after evaluation is the identity strict 2-functor on the horizontal globular
bicategory. -/
@[simp]
theorem pathEvaluation_comp_pathInclusion :
    (pathEvaluation B).comp (pathInclusion B) =
      StrictPseudofunctor.id (implicitDoubleCategory B).HorizontalBicategory :=
  StrictPseudofunctor.comp_sectionOf_self (pathEvaluation B)
    (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-! ### Strict 2-isomorphism between `B` and `GeneratorBicategory` -/

/-- Insert each original arrow and 2-cell as a singleton horizontal globular square.
The object and arrow maps compute in dependent cell types. -/
@[expose]
def generatorInclusion : StrictPseudofunctor B (horizontalRepresentation B).GeneratorBicategory :=
  (generatorEvaluation B).sectionOf (fullyFaithfulGeneratorEvaluation B)
    (fun a ↦ ⟨a⟩) (fun f ↦ f) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem generatorInclusion_obj (a : B) : ((generatorInclusion B).obj a).obj = a := (rfl)

@[simp]
theorem generatorInclusion_map {a b : B} (f : a ⟶ b) :
    (generatorInclusion B).map f = f := (rfl)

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

/-- The represented generator bicategory is strict whenever `B` is strict. -/
instance instStrictGeneratorBicategory [Bicategory.Strict B] :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory :=
  (generatorEvaluation B).strict_of_comp_eq_id (generatorInclusion B)
    (generatorEvaluation_comp_generatorInclusion B)

/-- Strictness of the represented generator bicategory is equivalent to strictness of `B`. -/
theorem strict_generatorBicategory_iff :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory ↔ Bicategory.Strict B :=
  ⟨fun _ ↦ (generatorInclusion B).strict_of_comp_eq_id (generatorEvaluation B)
      (generatorInclusion_comp_generatorEvaluation B),
    fun _ ↦ instStrictGeneratorBicategory B⟩

/-! ### Compatibility with `Paths.singleton` -/

/-- Passing from represented generators to `Paths B` via singleton inclusion agrees with
evaluating to `B` and applying `Paths.singleton B`. -/
theorem singletonPseudofunctor_comp_pathEvaluation :
    (horizontalRepresentation B).singletonPseudofunctor.comp (pathEvaluation B).toPseudofunctor =
      (generatorEvaluation B).toPseudofunctor.comp (Paths.singleton B) := by
  refine Pseudofunctor.hext rfl (fun a ↦ heq_of_eq (Iso.ext ?_))
    (fun {a _ c} f g ↦ heq_of_eq (Iso.ext ?_))
  · have hl : (((horizontalRepresentation B).singletonPseudofunctor.comp
        (pathEvaluation B).toPseudofunctor).mapId a).hom = 𝟙 (𝟙 a.obj) ≫ 𝟙 (𝟙 a.obj) := by
      rw [Pseudofunctor.comp_mapId_hom, pathEvaluation_map₂, pathEvaluation_mapId_hom,
        ← horizontalEvaluation_map]
      simp only [StrictDoubleCategory.HorizontalRepresentation.singletonPseudofunctor,
        BicategoryInductionData.inclusion_mapId,
        StrictDoubleCategory.HorizontalRepresentation.inductionData_mapUnit, Iso.symm_hom]
      exact congrArg (· ≫ 𝟙 (𝟙 a.obj)) (horizontalRepresentation_unitIso_inv a.obj)
    have hr : (((generatorEvaluation B).toPseudofunctor.comp
        (Paths.singleton B)).mapId a).hom = 𝟙 (𝟙 a.obj) ≫ 𝟙 (𝟙 a.obj) := by
      rw [Pseudofunctor.comp_mapId_hom]
      simp only [generatorEvaluation_mapId, Iso.refl_hom]
      rfl
    exact hl.trans hr.symm
  · have hl : (((horizontalRepresentation B).singletonPseudofunctor.comp
        (pathEvaluation B).toPseudofunctor).mapComp f g).hom =
        𝟙 (f ≫ g : a.obj ⟶ c.obj) ≫ 𝟙 (f ≫ g : a.obj ⟶ c.obj) := by
      rw [Pseudofunctor.comp_mapComp_hom, pathEvaluation_map₂, pathEvaluation_mapComp_hom,
        ← horizontalEvaluation_map]
      simp only [StrictDoubleCategory.HorizontalRepresentation.singletonPseudofunctor,
        BicategoryInductionData.inclusion_mapComp,
        StrictDoubleCategory.HorizontalRepresentation.inductionData_mapMul, Iso.symm_hom]
      exact congrArg (· ≫ 𝟙 (f ≫ g : a.obj ⟶ c.obj))
        (horizontalRepresentation_mulIso_inv (B := B) f g)
    have hr : (((generatorEvaluation B).toPseudofunctor.comp
        (Paths.singleton B)).mapComp f g).hom =
        𝟙 (f ≫ g : a.obj ⟶ c.obj) ≫ 𝟙 (f ≫ g : a.obj ⟶ c.obj) := by
      rw [Pseudofunctor.comp_mapComp_hom]
      simp only [generatorEvaluation_mapComp, Iso.refl_hom]
      rfl
    exact hl.trans hr.symm

/-- Inserting generators, passing to singleton paths, and evaluating to `Paths B` recovers
`Paths.singleton B`, including its identity and composition comparisons. -/
theorem generatorInclusion_comp_singletonPseudofunctor_comp_pathEvaluation :
    (generatorInclusion B).toPseudofunctor.comp
        ((horizontalRepresentation B).singletonPseudofunctor.comp
          (pathEvaluation B).toPseudofunctor) =
      Paths.singleton B := by
  rw [singletonPseudofunctor_comp_pathEvaluation, ← Pseudofunctor.comp_assoc,
    ← StrictPseudofunctor.comp_toPseudofunctor, generatorInclusion_comp_generatorEvaluation,
    StrictPseudofunctor.id_toPseudofunctor, Pseudofunctor.id_comp]

end TauCeti.Bicategory.Paths
