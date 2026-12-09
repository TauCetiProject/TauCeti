/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Recovering a bicategory and its path 2-category from the globular path presentation

The strict path 2-category `TauCeti.Bicategory.Paths B` embeds into the horizontal globular
bicategory of `TauCeti.Bicategory.Paths.implicitDoubleCategory B` via `pathInclusion`, which is a
strict two-sided inverse to `pathEvaluation`.

Similarly, inserting original arrows and 2-cells as singleton horizontal globular cells via
`generatorInclusion` provides a strict two-sided inverse to `generatorEvaluation`, identifying
the represented generator bicategory strictly with `B` (preserving whiskering, unitors,
associators, and strictness). Composing `generatorInclusion` with the singleton inclusion and
`pathEvaluation` recovers `Paths.singleton`.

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
  StrictPseudofunctor.mk'' {
    obj a := ⟨a.as⟩
    map p := ⟨p⟩
    map₂ {a b p q} θ := ⟨(pathCellEquiv p q).symm θ⟩
    map₂_id p := by
      apply HorizontalGlobular.hom_ext
      apply (pathCellEquiv p p).injective
      rw [HorizontalGlobular.id_cell, pathCellEquiv_vId, Equiv.apply_symm_apply]
      -- Path identities are ambient identities between evaluated arrows.
      rfl
    map₂_comp {a b} {p q r} θ₁ θ₂ := by
      apply HorizontalGlobular.hom_ext
      apply (pathCellEquiv p r).injective
      erw [HorizontalGlobular.comp_cell, DoubleCategoryStruct.Cell.cast_rfl, pathCellEquiv_vComp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      -- Path vertical composition is ambient composition of evaluated cells.
      rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left {a b c} p {q q'} θ := by
      apply HorizontalGlobular.hom_ext
      apply (pathCellEquiv _ _).injective
      erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell, DoubleCategoryStruct.Cell.cast_rfl,
        HorizontalBicategory.whiskerLeft_cell, pathCellEquiv_hComp, pathCellEquiv_vId,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Path.id_whiskerRightEval,
        Category.id_comp]
      -- Left whiskering in Paths is Path.whiskerLeftEval on the underlying cell.
      rfl
    map₂_whisker_right {a b c} {p p'} θ q := by
      apply HorizontalGlobular.hom_ext
      apply (pathCellEquiv _ _).injective
      erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell, DoubleCategoryStruct.Cell.cast_rfl,
        HorizontalBicategory.whiskerRight_cell, pathCellEquiv_hComp, pathCellEquiv_vId,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Path.whiskerLeftEval_id,
        Category.comp_id]
      -- Right whiskering in Paths is Path.whiskerRightEval on the underlying cell.
      rfl }

@[simp]
theorem pathInclusion_obj (a : Paths B) : ((pathInclusion B).obj a).obj = a.as := (rfl)

@[simp]
theorem pathInclusion_map {a b : Paths B} (p : a ⟶ b) : ((pathInclusion B).map p).edge = p := (rfl)

/-- Evaluating an inserted path cell recovers the original 2-cell in `B`. -/
@[simp]
theorem pathInclusion_map₂ {a b : Paths B} {p q : a ⟶ b} (θ : p ⟶ q) :
    pathCellEquiv p q ((pathInclusion B).map₂ θ).cell = θ :=
  (pathCellEquiv p q).apply_symm_apply θ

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
  HorizontalGlobular.hom_ext ((pathCellEquiv p.edge q.edge).symm_apply_apply α.cell)

/-- Evaluating after insertion is the identity strict 2-functor on `Paths B`. -/
@[simp]
theorem pathInclusion_comp_pathEvaluation :
    (pathInclusion B).comp (pathEvaluation B) = StrictPseudofunctor.id (Paths B) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q θ
    exact heq_of_eq (pathInclusion_map₂ B θ)

/-- Insertion after evaluation is the identity strict 2-functor on the horizontal globular
bicategory. -/
@[simp]
theorem pathEvaluation_comp_pathInclusion :
    (pathEvaluation B).comp (pathInclusion B) =
      StrictPseudofunctor.id (implicitDoubleCategory B).HorizontalBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q α
    apply heq_of_eq
    apply HorizontalGlobular.hom_ext
    exact (pathCellEquiv p.edge q.edge).symm_apply_apply α.cell

/-! ### Strict 2-isomorphism between `B` and `GeneratorBicategory` -/

/-- Insert each original arrow and 2-cell as a singleton horizontal globular square.
The object and arrow maps compute in dependent cell types. -/
@[expose]
def generatorInclusion : StrictPseudofunctor B (horizontalRepresentation B).GeneratorBicategory :=
  StrictPseudofunctor.ofComp (generatorEvaluation B)
    (fun a b ↦ (fullyFaithfulGeneratorEvaluation B a b).faithful)
    {
      obj a := ⟨a⟩
      map f := f
      map₂ {a b} {f g} α :=
        (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage (X := f) (Y := g) α
      map₂_id f := (fullyFaithfulGeneratorEvaluation B _ _).preimage_id (X := f)
      map₂_comp {a b} {f g h} α β :=
        (fullyFaithfulGeneratorEvaluation B _ _).preimage_comp (X := f) (Y := g) (Z := h) α β }
    (StrictPseudofunctor.id B)
    (by
      apply PrelaxFunctor.hext
      · intro a; rfl
      · intro a b f; rfl
      · intro a b f g α
        exact heq_of_eq ((fullyFaithfulGeneratorEvaluation B _ _).map_preimage
          (X := f) (Y := g) α))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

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
  erw [@Pseudofunctor.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · apply heq_of_eq
    funext a
    apply Iso.ext
    erw [generatorEvaluation_mapId]
    -- After normalizing the evaluated constraint, both comparisons are cells in B.
    change (horizontalEvaluation B a.obj a.obj).map
        ((horizontalRepresentation B).unitIso a.obj).inv ≫ 𝟙 (𝟙 a.obj) =
      𝟙 (𝟙 a.obj) ≫ 𝟙 (𝟙 a.obj)
    rw [horizontalRepresentation_unitIso_inv]
    -- Both sides are the same composite of ambient identity cells.
    rfl
  · apply heq_of_eq
    funext a b c f g
    apply Iso.ext
    erw [generatorEvaluation_mapComp]
    -- Fix the ambient hom-category explicitly; f and g also denote represented generators.
    change (horizontalEvaluation B a.obj c.obj).map
        ((horizontalRepresentation B).mulIso f g).inv ≫ 𝟙 (f ≫ g : a.obj ⟶ c.obj) =
      𝟙 (f ≫ g : a.obj ⟶ c.obj) ≫ 𝟙 (f ≫ g : a.obj ⟶ c.obj)
    rw [horizontalRepresentation_mulIso_inv]
    -- Both sides are the same composite of ambient identity cells.
    rfl

/-- Inserting generators, passing to singleton paths, and evaluating to `Paths B` recovers
`Paths.singleton B`, including its identity and composition comparisons. -/
theorem generatorInclusion_comp_singletonPseudofunctor_comp_pathEvaluation :
    (generatorInclusion B).toPseudofunctor.comp
        ((horizontalRepresentation B).singletonPseudofunctor.comp
          (pathEvaluation B).toPseudofunctor) =
      Paths.singleton B := by
  rw [singletonPseudofunctor_comp_pathEvaluation]
  erw [@Pseudofunctor.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply PrelaxFunctor.hext
    · intro a; rfl
    · intro a b f; rfl
    · intro a b f g α
      exact heq_of_eq (generatorEvaluation_generatorInclusion_map₂ B α)
  · apply heq_of_eq
    funext a
    apply Iso.ext
    erw [Pseudofunctor.comp_mapId, generatorEvaluation_mapId]
    -- The inclusion constraint and the evaluated constraint are identities on generators.
    change (singleton B).map₂ ((generatorEvaluation B).map₂
        (𝟙 ((generatorInclusion B).map (𝟙 a)))) ≫
        ((singleton B).map₂ (𝟙 (𝟙 a)) ≫ ((singleton B).mapId a).hom) =
      ((singleton B).mapId a).hom
    erw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id,
      Category.id_comp, Category.id_comp]
  · apply heq_of_eq
    funext a b c f g
    apply Iso.ext
    erw [Pseudofunctor.comp_mapComp, generatorEvaluation_mapComp]
    -- Both strict constraints compute to identities before the singleton comparison.
    change (singleton B).map₂ ((generatorEvaluation B).map₂
        (𝟙 ((generatorInclusion B).map (f ≫ g)))) ≫
        ((singleton B).map₂ (𝟙 (f ≫ g)) ≫ ((singleton B).mapComp f g).hom) =
      ((singleton B).mapComp f g).hom
    erw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id,
      Category.id_comp, Category.id_comp]

end TauCeti.Bicategory.Paths
