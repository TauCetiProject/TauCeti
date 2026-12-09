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
# Strict 2-isomorphisms for globular path presentations

The strict path evaluation `TauCeti.Bicategory.Paths.pathEvaluation` and the generator evaluation
`TauCeti.Bicategory.Paths.generatorEvaluation` admit strict two-sided inverse `StrictPseudofunctor`s
`pathInclusion` and `generatorInclusion`. Thus the horizontal globular path 2-category of
`Paths.implicitDoubleCategory B` is strictly 2-isomorphic to `Paths B`, and its represented
generator bicategory is strictly 2-isomorphic to `B`, preserving and reflecting strictness.

We also identify the composition of singleton inclusion with `pathEvaluation` in terms of
`Paths.singleton`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5 and comparisons 2.7, 2.9–2.10.
-/

public section

universe w v u

namespace TauCeti.Bicategory.Paths

open CategoryTheory StrictDoubleCategory Quiver
open scoped Bicategory

variable (B : Type u) [bicB : Bicategory.{w, v} B]

/-- Insert the strict path 2-category into the horizontal globular bicategory of
`Paths.implicitDoubleCategory B`. The body is exposed because its object, arrow, and 2-cell
maps appear in dependent types. -/
@[expose]
def pathInclusion :
    StrictPseudofunctor (Paths B) (implicitDoubleCategory B).HorizontalBicategory :=
  (pathEvaluation B).sectionOf (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

variable {B}

@[simp]
theorem pathInclusion_obj (x : Paths B) : ((pathInclusion B).obj x).obj = x.as := (rfl)

@[simp]
theorem pathInclusion_map {x y : Paths B} (p : x ⟶ y) : ((pathInclusion B).map p).edge = p := (rfl)

/-- Evaluating the included path cell recovers the original 2-cell in `B`. -/
-- `pathInclusion_map₂_cell` is the `simp` normal form; use this cancellation explicitly.
theorem pathCellEquiv_pathInclusion_map₂ {x y : Paths B} {p q : x ⟶ y} (α : p ⟶ q) :
    pathCellEquiv p q ((pathInclusion B).map₂ α).cell = α :=
  eq_of_heq (StrictPseudofunctor.map₂_sectionOf_map₂_heq (pathEvaluation B)
    (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) α)

/-- Including a `2`-cell in `Paths B` sets its underlying globular cell via `pathCellEquiv.symm`. -/
@[simp]
theorem pathInclusion_map₂_cell {x y : Paths B} {p q : x ⟶ y} (α : p ⟶ q) :
    ((pathInclusion B).map₂ α).cell = (pathCellEquiv p q).symm α :=
  (pathCellEquiv p q).injective
    ((pathCellEquiv_pathInclusion_map₂ α).trans ((pathCellEquiv p q).apply_symm_apply α).symm)

/-- Reinserting the globular wrapper recovers a horizontal globular 2-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem pathInclusion_pathEvaluation_map₂
    {x y : (implicitDoubleCategory B).HorizontalBicategory} {p q : x ⟶ y} (α : p ⟶ q) :
    (pathInclusion B).map₂ ((pathEvaluation B).map₂ α) = α :=
  eq_of_heq (StrictPseudofunctor.sectionOf_map₂_map₂_heq (pathEvaluation B)
    (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) α)

/-- Evaluation after inclusion is the identity strict 2-functor on `Paths B`. -/
@[simp]
theorem pathInclusion_comp_pathEvaluation :
    (pathInclusion B).comp (pathEvaluation B) = StrictPseudofunctor.id (Paths B) :=
  StrictPseudofunctor.sectionOf_comp_self (pathEvaluation B) (fullyFaithfulPathEvaluation B)
    (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Inclusion after evaluation is the identity strict 2-functor on the horizontal globular
bicategory. -/
@[simp]
theorem pathEvaluation_comp_pathInclusion :
    (pathEvaluation B).comp (pathInclusion B) =
      StrictPseudofunctor.id (implicitDoubleCategory B).HorizontalBicategory :=
  StrictPseudofunctor.comp_sectionOf_self (pathEvaluation B) (fullyFaithfulPathEvaluation B)
    (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

variable (B)

/-- Insert each original arrow and 2-cell of `B` as a singleton horizontal globular square.
The body is exposed because its object, arrow, and 2-cell maps appear in dependent types. -/
@[expose]
def generatorInclusion :
    StrictPseudofunctor B (horizontalRepresentation B).GeneratorBicategory :=
  (generatorEvaluation B).sectionOf (fullyFaithfulGeneratorEvaluation B)
    (fun a ↦ ⟨a⟩) (fun f ↦ f) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

variable {B}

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

/-- Inserting a `2`-cell of `B` into `GeneratorBicategory` yields the singleton globular cell via
`pathCellEquiv.symm`. -/
@[simp]
theorem generatorInclusion_map₂_cell {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    ((generatorInclusion B).map₂ α).hom.cell =
      (pathCellEquiv (B := B) f.toPath g.toPath).symm α :=
  (pathCellEquiv (B := B) f.toPath g.toPath).injective
    ((generatorEvaluation_generatorInclusion_map₂ α).trans
      ((pathCellEquiv (B := B) f.toPath g.toPath).apply_symm_apply α).symm)

/-- Reinserting the singleton boundaries recovers an evaluated globular square. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorInclusion_generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ ((generatorEvaluation B).map₂ α) = α :=
  eq_of_heq (StrictPseudofunctor.sectionOf_map₂_map₂_heq (generatorEvaluation B)
    (fullyFaithfulGeneratorEvaluation B) (fun a ↦ ⟨a⟩) (fun f ↦ f)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) α)

/-- Evaluation after insertion is the identity strict 2-functor on `B`. -/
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

variable (B) in
/-- The represented generator bicategory is strict if and only if `B` is strict. -/
theorem strict_generatorBicategory_iff :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory ↔ Bicategory.Strict B :=
  ⟨fun _ ↦ (generatorInclusion B).strict_of_comp_eq_id (generatorEvaluation B)
      generatorInclusion_comp_generatorEvaluation,
   fun _ ↦ (generatorEvaluation B).strict_of_comp_eq_id (generatorInclusion B)
      generatorEvaluation_comp_generatorInclusion⟩

variable (B) in
/-- Singleton inclusion followed by `pathEvaluation` agrees with `generatorEvaluation` followed
by `Paths.singleton`, including their unit and composition comparison isomorphisms. -/
theorem singletonPseudofunctor_comp_pathEvaluation :
    (horizontalRepresentation B).singletonPseudofunctor.comp (pathEvaluation B).toPseudofunctor =
      (generatorEvaluation B).toPseudofunctor.comp (Paths.singleton B) := by
  refine Pseudofunctor.hext ?_ (fun a ↦ ?_) (fun {a b c} f g ↦ ?_)
  · apply PrelaxFunctor.hext
    · intro a; rfl
    · intro a b f; rfl
    · intro a b f g α
      rw [Pseudofunctor.comp_toPrelaxFunctor, Pseudofunctor.comp_toPrelaxFunctor,
        PrelaxFunctor.comp_toPrelaxFunctorStruct, PrelaxFunctor.comp_toPrelaxFunctorStruct,
        PrelaxFunctorStruct.comp_map₂, PrelaxFunctorStruct.comp_map₂,
        BicategoryInductionData.inclusion_map₂, singleton_map₂, generatorEvaluation_map₂]
      -- `singletonPseudofunctor` and `inductionData` agree definitionally on `1`-cells.
      erw [pathEvaluation_map₂]
      rfl
  · apply heq_of_eq
    apply Iso.ext
    rw [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapId]
    -- The two `comp` sides and `inductionData` agree definitionally on `homCategory`.
    erw [Iso.trans_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_hom]
    rw [BicategoryInductionData.inclusion_mapId, HorizontalRepresentation.inductionData_mapUnit,
      Iso.symm_hom, pathEvaluation_mapId_hom]
    erw [Category.comp_id]
    rw [generatorEvaluation_mapId, Iso.refl_hom]
    erw [PrelaxFunctor.map₂_id, singleton_mapId_hom, Category.id_comp]
    exact (pathEvaluation_map₂ _).trans
      ((horizontalEvaluation_map _).symm.trans (horizontalRepresentation_unitIso_inv a.obj))
  · apply heq_of_eq
    apply Iso.ext
    rw [Pseudofunctor.comp_mapComp, Pseudofunctor.comp_mapComp]
    -- The two `comp` sides and `inductionData` agree definitionally on `homCategory`.
    erw [Iso.trans_hom, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_hom]
    rw [BicategoryInductionData.inclusion_mapComp, HorizontalRepresentation.inductionData_mapMul,
      Iso.symm_hom, pathEvaluation_mapComp_hom]
    erw [Category.comp_id]
    rw [generatorEvaluation_mapComp, Iso.refl_hom]
    erw [PrelaxFunctor.map₂_id, singleton_mapComp_hom, Category.id_comp]
    exact (pathEvaluation_map₂ _).trans
      ((horizontalEvaluation_map _).symm.trans (horizontalRepresentation_mulIso_inv (B := B) f g))

end TauCeti.Bicategory.Paths
