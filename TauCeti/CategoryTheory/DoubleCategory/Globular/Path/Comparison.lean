/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Strict 2-isomorphisms for globular path presentations

The strict path evaluation `TauCeti.Bicategory.Paths.pathEvaluation` and the generator evaluation
`TauCeti.Bicategory.Paths.generatorEvaluation` admit strict two-sided inverse `StrictPseudofunctor`s
`pathInclusion` and `generatorInclusion`. Thus the horizontal globular path 2-category of
`Paths.implicitDoubleCategory B` is strictly 2-isomorphic to `Paths B`, and its represented
generator bicategory is strictly 2-isomorphic to `B`, preserving and reflecting strictness.

We also identify the composition of singleton inclusion with `pathEvaluation` in terms of
`Paths.singleton` and verify generator coherence evaluation.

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
  (pathEvaluation B).inv (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

variable {B}

@[simp]
theorem pathInclusion_obj (x : Paths B) : ((pathInclusion B).obj x).obj = x.as := (rfl)

@[simp]
theorem pathInclusion_map {x y : Paths B} (p : x ⟶ y) : ((pathInclusion B).map p).edge = p := (rfl)

/-- Evaluating the included path cell recovers the original 2-cell in `B`. -/
@[simp]
theorem pathCellEquiv_pathInclusion_map₂ {x y : Paths B} {p q : x ⟶ y} (α : p ⟶ q) :
    pathCellEquiv p q ((pathInclusion B).map₂ α).cell = α :=
  eq_of_heq (StrictPseudofunctor.map₂_inv_map₂_heq (pathEvaluation B)
    (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) α)

/-- Reinserting the globular wrapper recovers a horizontal globular 2-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem pathInclusion_pathEvaluation_map₂
    {x y : (implicitDoubleCategory B).HorizontalBicategory} {p q : x ⟶ y} (α : p ⟶ q) :
    (pathInclusion B).map₂ ((pathEvaluation B).map₂ α) = α :=
  eq_of_heq (StrictPseudofunctor.inv_map₂_map₂_heq (pathEvaluation B)
    (fullyFaithfulPathEvaluation B) (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) α)

/-- Evaluation after inclusion is the identity strict 2-functor on `Paths B`. -/
@[simp]
theorem pathInclusion_comp_pathEvaluation :
    (pathInclusion B).comp (pathEvaluation B) = StrictPseudofunctor.id (Paths B) :=
  StrictPseudofunctor.inv_comp (pathEvaluation B) (fullyFaithfulPathEvaluation B)
    (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Inclusion after evaluation is the identity strict 2-functor on the horizontal globular
bicategory. -/
@[simp]
theorem pathEvaluation_comp_pathInclusion :
    (pathEvaluation B).comp (pathInclusion B) =
      StrictPseudofunctor.id (implicitDoubleCategory B).HorizontalBicategory :=
  StrictPseudofunctor.comp_inv (pathEvaluation B) (fullyFaithfulPathEvaluation B)
    (fun a ↦ ⟨a.as⟩) (fun p ↦ ⟨p⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)

variable (B)

/-- Insert each original arrow and 2-cell of `B` as a singleton horizontal globular square.
The body is exposed because its object, arrow, and 2-cell maps appear in dependent types. -/
@[expose]
def generatorInclusion :
    StrictPseudofunctor B (horizontalRepresentation B).GeneratorBicategory :=
  (generatorEvaluation B).inv (fullyFaithfulGeneratorEvaluation B)
    (fun a ↦ ⟨a⟩) (fun f ↦ f) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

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
  eq_of_heq (StrictPseudofunctor.map₂_inv_map₂_heq (generatorEvaluation B)
    (fullyFaithfulGeneratorEvaluation B) (fun a ↦ ⟨a⟩) (fun f ↦ f)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) α)

/-- Reinserting the singleton boundaries recovers an evaluated globular square. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorInclusion_generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ ((generatorEvaluation B).map₂ α) = α :=
  eq_of_heq (StrictPseudofunctor.inv_map₂_map₂_heq (generatorEvaluation B)
    (fullyFaithfulGeneratorEvaluation B) (fun a ↦ ⟨a⟩) (fun f ↦ f)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) α)

/-- Evaluation after insertion is the identity strict 2-functor on `B`. -/
@[simp]
theorem generatorInclusion_comp_generatorEvaluation :
    (generatorInclusion B).comp (generatorEvaluation B) = StrictPseudofunctor.id B :=
  StrictPseudofunctor.inv_comp (generatorEvaluation B) (fullyFaithfulGeneratorEvaluation B)
    (fun a ↦ ⟨a⟩) (fun f ↦ f) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Insertion after evaluation recovers the full horizontal generator bicategory. -/
@[simp]
theorem generatorEvaluation_comp_generatorInclusion :
    (generatorEvaluation B).comp (generatorInclusion B) =
      StrictPseudofunctor.id (horizontalRepresentation B).GeneratorBicategory :=
  StrictPseudofunctor.comp_inv (generatorEvaluation B) (fullyFaithfulGeneratorEvaluation B)
    (fun a ↦ ⟨a⟩) (fun f ↦ f) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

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
    · intro a b f g α; rfl
  · apply heq_of_eq
    apply Iso.ext
    rw [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapId]
    -- Expose the underlying unit comparison `unitIso.inv` and `pathEvaluation.mapId`.
    change (pathEvaluation B).map₂ ((horizontalRepresentation B).unitIso a.obj).inv ≫
        ((pathEvaluation B).mapId ⟨a.obj⟩).hom =
      (Paths.singleton B).map₂ ((generatorEvaluation B).mapId a).hom ≫
        ((Paths.singleton B).mapId a.obj).hom
    rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom, singleton_mapId_hom]
    -- Unfold `(pathEvaluation B).map_id` and `singleton.map₂_id`.
    erw [eqToHom_refl, Category.comp_id, generatorEvaluation_mapId, Iso.refl_hom,
      PrelaxFunctor.map₂_id, Category.id_comp]
    exact (pathEvaluation_map₂ _).trans
      ((horizontalEvaluation_map _).symm.trans (horizontalRepresentation_unitIso_inv a.obj))
  · apply heq_of_eq
    apply Iso.ext
    rw [Pseudofunctor.comp_mapComp, Pseudofunctor.comp_mapComp]
    -- Expose the underlying multiplication comparison `mulIso.inv` and `pathEvaluation.mapComp`.
    change (pathEvaluation B).map₂ ((horizontalRepresentation B).mulIso f g).inv ≫
        ((pathEvaluation B).mapComp
          (⟨@Quiver.Hom.toPath B inferInstance a.obj b.obj f⟩ :
            (⟨a.obj⟩ : (implicitDoubleCategory B).HorizontalBicategory) ⟶ ⟨b.obj⟩)
          (⟨@Quiver.Hom.toPath B inferInstance b.obj c.obj g⟩ :
            (⟨b.obj⟩ : (implicitDoubleCategory B).HorizontalBicategory) ⟶ ⟨c.obj⟩)).hom =
      (Paths.singleton B).map₂ ((generatorEvaluation B).mapComp f g).hom ≫
        ((Paths.singleton B).mapComp f g).hom
    rw [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, singleton_mapComp_hom]
    -- Unfold `(pathEvaluation B).map_comp` and `singleton.map₂_id`.
    erw [eqToHom_refl, Category.comp_id, generatorEvaluation_mapComp, Iso.refl_hom,
      PrelaxFunctor.map₂_id, Category.id_comp]
    exact (pathEvaluation_map₂ _).trans
      ((horizontalEvaluation_map _).symm.trans (horizontalRepresentation_mulIso_inv (B := B) f g))

variable (B) in
/-- Inserting `B` into generators, taking singleton paths, and evaluating in `Paths B`
recovers `Paths.singleton B`. -/
theorem generatorInclusion_comp_singletonPseudofunctor_comp_pathEvaluation :
    (generatorInclusion B).toPseudofunctor.comp
        ((horizontalRepresentation B).singletonPseudofunctor.comp
          (pathEvaluation B).toPseudofunctor) =
      Paths.singleton B := by
  rw [singletonPseudofunctor_comp_pathEvaluation]
  refine Pseudofunctor.hext ?_ (fun a ↦ ?_) (fun {a b c} f g ↦ ?_)
  · apply PrelaxFunctor.hext
    · intro a; rfl
    · intro a b f; rfl
    · intro a b f g α
      exact heq_of_eq (congrArg (Paths.singleton B).map₂
        (generatorEvaluation_generatorInclusion_map₂ α))
  · apply heq_of_eq
    apply Iso.ext
    rw [Pseudofunctor.comp_mapId]
    -- Unfold the composite `mapId` and cancel strict identity comparisons.
    change (Paths.singleton B).map₂ ((generatorEvaluation B).map₂
        ((generatorInclusion B).mapId a).hom) ≫
      ((Paths.singleton B).map₂ ((generatorEvaluation B).mapId ⟨a⟩).hom ≫
        ((Paths.singleton B).mapId a).hom) = ((Paths.singleton B).mapId a).hom
    rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom]
    -- Unfold `(generatorInclusion B).map_id` and cancel `eqToHom` on the strict identity map.
    erw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, generatorEvaluation_mapId,
      Iso.refl_hom, PrelaxFunctor.map₂_id, Category.id_comp, Category.id_comp]
  · apply heq_of_eq
    apply Iso.ext
    rw [Pseudofunctor.comp_mapComp]
    -- Unfold the composite `mapComp` and cancel strict composition comparisons.
    change (Paths.singleton B).map₂ ((generatorEvaluation B).map₂
        ((generatorInclusion B).mapComp f g).hom) ≫
      ((Paths.singleton B).map₂ ((generatorEvaluation B).mapComp
        (f : (⟨a⟩ : (horizontalRepresentation B).GeneratorBicategory) ⟶ ⟨b⟩)
        (g : (⟨b⟩ : (horizontalRepresentation B).GeneratorBicategory) ⟶ ⟨c⟩)).hom ≫
        ((Paths.singleton B).mapComp f g).hom) = ((Paths.singleton B).mapComp f g).hom
    rw [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom]
    -- Unfold `(generatorInclusion B).map_comp` and cancel `eqToHom` on the strict composition map.
    erw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, generatorEvaluation_mapComp,
      Iso.refl_hom, PrelaxFunctor.map₂_id, Category.id_comp, Category.id_comp]

/-- Horizontal globular evaluation sends the generator left unitor to the ambient left unitor. -/
theorem horizontalEvaluation_map_leftUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (@CategoryTheory.Bicategory.leftUnitor
          (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom.hom =
      (λ_ f).hom := by
  have hl := (generatorEvaluation B).map₂_leftUnitor_hom (a := ⟨a⟩) (b := ⟨b⟩) f
  have hl' : HEq ((generatorEvaluation B).map₂
      (@CategoryTheory.Bicategory.leftUnitor
        (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom)
      (λ_ ((generatorEvaluation B).map (X := ⟨a⟩) (Y := ⟨b⟩) f)).hom :=
    (heq_of_eq hl).trans (eqToHom_comp_heq _ _)
  have hl'' := eq_of_heq (hl'.trans (Bicategory.leftUnitor_hom_heq rfl rfl
    (heq_of_eq (generatorEvaluation_map (B := B) (x := ⟨a⟩) (y := ⟨b⟩) f))))
  exact (horizontalEvaluation_map _).trans ((generatorEvaluation_map₂ _).symm.trans hl'')

/-- Horizontal globular evaluation sends the generator right unitor to the ambient right
unitor. -/
theorem horizontalEvaluation_map_rightUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (@CategoryTheory.Bicategory.rightUnitor
          (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom.hom =
      (ρ_ f).hom := by
  have hr := (generatorEvaluation B).map₂_rightUnitor_hom (a := ⟨a⟩) (b := ⟨b⟩) f
  have hr' : HEq ((generatorEvaluation B).map₂
      (@CategoryTheory.Bicategory.rightUnitor
        (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom)
      (ρ_ ((generatorEvaluation B).map (X := ⟨a⟩) (Y := ⟨b⟩) f)).hom :=
    (heq_of_eq hr).trans (eqToHom_comp_heq _ _)
  have hr'' := eq_of_heq (hr'.trans (Bicategory.rightUnitor_hom_heq rfl rfl
    (heq_of_eq (generatorEvaluation_map (B := B) (x := ⟨a⟩) (y := ⟨b⟩) f))))
  exact (horizontalEvaluation_map _).trans ((generatorEvaluation_map₂ _).symm.trans hr'')

/-- Horizontal globular evaluation sends the generator associator to the ambient associator. -/
theorem horizontalEvaluation_map_associator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (@CategoryTheory.Bicategory.associator
          (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom =
      (α_ f g h).hom := by
  have ha :=
    (generatorEvaluation B).map₂_associator_hom (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) f g h
  have ha' : HEq ((generatorEvaluation B).map₂
      (@CategoryTheory.Bicategory.associator
        (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom)
      (α_ ((generatorEvaluation B).map (X := ⟨a⟩) (Y := ⟨b⟩) f)
          ((generatorEvaluation B).map (X := ⟨b⟩) (Y := ⟨c⟩) g)
          ((generatorEvaluation B).map (X := ⟨c⟩) (Y := ⟨d⟩) h)).hom :=
    (heq_of_eq ha).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  have ha'' := eq_of_heq (ha'.trans (Bicategory.associator_hom_heq rfl rfl rfl rfl
    (heq_of_eq (generatorEvaluation_map (B := B) (x := ⟨a⟩) (y := ⟨b⟩) f))
    (heq_of_eq (generatorEvaluation_map (B := B) (x := ⟨b⟩) (y := ⟨c⟩) g))
    (heq_of_eq (generatorEvaluation_map (B := B) (x := ⟨c⟩) (y := ⟨d⟩) h))))
  exact (horizontalEvaluation_map _).trans ((generatorEvaluation_map₂ _).symm.trans ha'')

end TauCeti.Bicategory.Paths
