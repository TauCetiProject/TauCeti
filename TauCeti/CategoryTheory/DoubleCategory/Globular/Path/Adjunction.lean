/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Adjunction
public import TauCeti.CategoryTheory.Bicategory.Adjunction.FullyFaithful
public import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Evaluation

/-!
# Adjunction comparisons for globular path presentations

For any bicategory `B` (without strictness hypotheses), the strict 2-isomorphisms
`pathEvaluation` / `pathInclusion` and `generatorEvaluation` / `generatorInclusion` induce
equivalences on specified bicategorical adjunctions:

* `generatorAdjunctionEquiv` identifies specified adjunctions in the represented horizontal
  generator bicategory `(horizontalRepresentation B).GeneratorBicategory` with specified
  adjunctions in `B`.
* `pathAdjunctionEquiv` identifies specified adjunctions in the horizontal globular path
  2-category `(implicitDoubleCategory B).HorizontalBicategory` with specified adjunctions
  in `Paths B`.

We also relate these equivalences to `HorizontalRepresentation.singletonAdjunctionEquiv`,
`Paths.evaluationAdjunctionEquiv`, `Paths.singleton`, the specified identity and composition
adjunction comparison 2-cells (`singletonAdjunctionIdIso` and `singletonAdjunctionCompIso`),
and the horizontal zigzag triangle identities via `Adjunction.leftZigzag_eq_eqToHom` and
`Adjunction.rightZigzag_eq_eqToHom`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Section 2 and Proposition 2.5 comparisons.
* Mathlib's bicategorical adjunctions `Mathlib.CategoryTheory.Bicategory.Adjunction.Basic`
  (Yuma Mizuno and Fernando Chu) and `Mathlib.CategoryTheory.Bicategory.Adjunction.Adj`
  (Joël Riou).
-/

public section

universe w v u

namespace TauCeti.Bicategory.Paths

open CategoryTheory CategoryTheory.Bicategory StrictDoubleCategory Quiver
open scoped Bicategory

variable {B : Type u} [bicB : Bicategory.{w, v} B]

/-- Specified adjunctions in `(horizontalRepresentation B).GeneratorBicategory` correspond
bijectively to specified adjunctions in `B`. -/
def generatorAdjunctionEquiv {a b : B} (f : a ⟶ b) (g : b ⟶ a) :
    @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g ≃ (f ⊣ g) :=
  (generatorEvaluation B).toPseudofunctor.adjunctionEquiv
    (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g)

-- `generatorAdjunctionEquiv_unit` and `generatorAdjunctionEquiv_counit` are the `simp` lemmas.
theorem generatorAdjunctionEquiv_apply {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g) :
    generatorAdjunctionEquiv f g adj = (generatorEvaluation B).toPseudofunctor.mapAdjunction adj :=
  (generatorEvaluation B).toPseudofunctor.adjunctionEquiv_apply
    (fullyFaithfulGeneratorEvaluation B) adj

theorem generatorAdjunctionEquiv_symm_apply {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    HEq ((generatorAdjunctionEquiv f g).symm adj) ((generatorInclusion B).mapAdjunction adj) := by
  have hs : (generatorAdjunctionEquiv f g).symm adj =
      (generatorEvaluation B).toPseudofunctor.liftAdjunction
        (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj :=
    (generatorEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
      (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj
  exact (heq_of_eq hs).trans (StrictPseudofunctor.liftAdjunction_heq_mapAdjunction
    (generatorEvaluation B) (generatorInclusion B) (fullyFaithfulGeneratorEvaluation B)
    generatorEvaluation_comp_generatorInclusion generatorInclusion_comp_generatorEvaluation
    (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj)

@[simp]
theorem generatorAdjunctionEquiv_unit {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g) :
    (generatorAdjunctionEquiv f g adj).unit = (generatorEvaluation B).map₂ adj.unit := by
  rw [generatorAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_unit]
  simp only [generatorEvaluation_mapId, generatorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv]
  -- Unfold `(generatorEvaluation B).toPseudofunctor.map₂` and cancel identity boundaries.
  change 𝟙 _ ≫ (generatorEvaluation B).map₂ adj.unit ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

@[simp]
theorem generatorAdjunctionEquiv_counit {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g) :
    (generatorAdjunctionEquiv f g adj).counit = (generatorEvaluation B).map₂ adj.counit := by
  rw [generatorAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_counit]
  simp only [generatorEvaluation_mapId, generatorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv]
  -- Unfold `(generatorEvaluation B).toPseudofunctor.map₂` and cancel identity boundaries.
  change 𝟙 _ ≫ (generatorEvaluation B).map₂ adj.counit ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

@[simp]
theorem generatorAdjunctionEquiv_symm_unit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    ((generatorAdjunctionEquiv f g).symm adj).unit = (generatorInclusion B).map₂ adj.unit := by
  apply (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨a⟩).map_injective
  have hu := (generatorEvaluation B).toPseudofunctor.map₂_liftAdjunction_unit
    (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj
  simp only [generatorEvaluation_mapId, generatorEvaluation_mapComp, Iso.refl_hom,
    Iso.refl_inv] at hu
  have hs : ((generatorAdjunctionEquiv f g).symm adj).unit =
      ((generatorEvaluation B).toPseudofunctor.liftAdjunction
        (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj).unit :=
    congrArg CategoryTheory.Bicategory.Adjunction.unit
      ((generatorEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
        (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj)
  -- Express `(mapFunctor _ _).map` as `(generatorEvaluation B).map₂` on both sides.
  change (generatorEvaluation B).map₂ ((generatorAdjunctionEquiv f g).symm adj).unit =
    (generatorEvaluation B).map₂ ((generatorInclusion B).map₂ adj.unit)
  rw [hs, generatorEvaluation_generatorInclusion_map₂]
  refine hu.trans ?_
  change 𝟙 _ ≫ adj.unit ≫ 𝟙 _ = adj.unit
  simp only [Category.id_comp, Category.comp_id]

@[simp]
theorem generatorAdjunctionEquiv_symm_counit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    ((generatorAdjunctionEquiv f g).symm adj).counit = (generatorInclusion B).map₂ adj.counit := by
  apply (fullyFaithfulGeneratorEvaluation B ⟨b⟩ ⟨b⟩).map_injective
  have hc := (generatorEvaluation B).toPseudofunctor.map₂_liftAdjunction_counit
    (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj
  simp only [generatorEvaluation_mapId, generatorEvaluation_mapComp, Iso.refl_hom,
    Iso.refl_inv] at hc
  have hs : ((generatorAdjunctionEquiv f g).symm adj).counit =
      ((generatorEvaluation B).toPseudofunctor.liftAdjunction
        (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj).counit :=
    congrArg CategoryTheory.Bicategory.Adjunction.counit
      ((generatorEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
        (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj)
  -- Express `(mapFunctor _ _).map` as `(generatorEvaluation B).map₂` on both sides.
  change (generatorEvaluation B).map₂ ((generatorAdjunctionEquiv f g).symm adj).counit =
    (generatorEvaluation B).map₂ ((generatorInclusion B).map₂ adj.counit)
  rw [hs, generatorEvaluation_generatorInclusion_map₂]
  refine hc.trans ?_
  change 𝟙 _ ≫ adj.counit ≫ 𝟙 _ = adj.counit
  simp only [Category.id_comp, Category.comp_id]

/-- Specified adjunctions in `(implicitDoubleCategory B).HorizontalBicategory` correspond
bijectively to specified adjunctions in `Paths B`. -/
def pathAdjunctionEquiv {a b : B} (p : Quiver.Path a b) (q : Quiver.Path b a) :
    @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
        (HorizontalGlobular.mk p) (HorizontalGlobular.mk q) ≃
      @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q :=
  (pathEvaluation B).toPseudofunctor.adjunctionEquiv
    (fullyFaithfulPathEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩)
    (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q)

-- `pathAdjunctionEquiv_unit` and `pathAdjunctionEquiv_counit` are the `simp` lemmas.
theorem pathAdjunctionEquiv_apply {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)) :
    pathAdjunctionEquiv p q adj = (pathEvaluation B).toPseudofunctor.mapAdjunction adj :=
  (pathEvaluation B).toPseudofunctor.adjunctionEquiv_apply
    (fullyFaithfulPathEvaluation B) adj

theorem pathAdjunctionEquiv_symm_apply {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q) :
    HEq ((pathAdjunctionEquiv p q).symm adj) ((pathInclusion B).mapAdjunction adj) := by
  have hs : (pathAdjunctionEquiv p q).symm adj =
      (pathEvaluation B).toPseudofunctor.liftAdjunction
        (fullyFaithfulPathEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩)
        (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q) adj :=
    (pathEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
      (fullyFaithfulPathEvaluation B) adj
  exact (heq_of_eq hs).trans (StrictPseudofunctor.liftAdjunction_heq_mapAdjunction
    (pathEvaluation B) (pathInclusion B) (fullyFaithfulPathEvaluation B)
    pathEvaluation_comp_pathInclusion pathInclusion_comp_pathEvaluation
    (a := ⟨a⟩) (b := ⟨b⟩) (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q) adj)

@[simp]
theorem pathAdjunctionEquiv_unit {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)) :
    (pathAdjunctionEquiv p q adj).unit = pathCellEquiv _ _ adj.unit.cell := by
  rw [pathAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_unit,
    StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv]
  -- Cancel strict identity/composition `eqToHom` transports on `pathEvaluation`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp]
theorem pathAdjunctionEquiv_counit {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)) :
    (pathAdjunctionEquiv p q adj).counit = pathCellEquiv _ _ adj.counit.cell := by
  rw [pathAdjunctionEquiv_apply, Pseudofunctor.mapAdjunction_counit,
    StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv]
  -- Cancel strict identity/composition `eqToHom` transports on `pathEvaluation`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

-- Not `@[simp]`: `Path.eval_nil` simplifies inside `pathCellEquiv`'s `DFunLike` target type.
theorem pathCellEquiv_pathAdjunctionEquiv_symm_unit {a b : B}
    {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q) :
    pathCellEquiv Quiver.Path.nil (p.comp q)
        ((pathAdjunctionEquiv p q).symm adj).unit.cell = adj.unit := by
  have hs : ((pathAdjunctionEquiv p q).symm adj).unit =
      ((pathEvaluation B).toPseudofunctor.liftAdjunction
        (fullyFaithfulPathEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩)
        (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q) adj).unit :=
    congrArg CategoryTheory.Bicategory.Adjunction.unit
      ((pathEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
        (fullyFaithfulPathEvaluation B) adj)
  have hu := (pathEvaluation B).toPseudofunctor.map₂_liftAdjunction_unit
    (fullyFaithfulPathEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩)
    (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q) adj
  rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv] at hu
  -- Cancel strict identity/composition `eqToHom` transports on `pathEvaluation`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hu
  -- Normalize path boundary endpoints `id_edge` and `comp_edge` before matching `hu`.
  change pathCellEquiv _ _ ((pathAdjunctionEquiv p q).symm adj).unit.cell = adj.unit
  rw [← pathEvaluation_map₂, hs]
  exact hu

-- Not `@[simp]`: `Path.eval_nil` simplifies inside `pathCellEquiv`'s `DFunLike` target type.
theorem pathCellEquiv_pathAdjunctionEquiv_symm_counit {a b : B}
    {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q) :
    pathCellEquiv (q.comp p) Quiver.Path.nil
        ((pathAdjunctionEquiv p q).symm adj).counit.cell = adj.counit := by
  have hs : ((pathAdjunctionEquiv p q).symm adj).counit =
      ((pathEvaluation B).toPseudofunctor.liftAdjunction
        (fullyFaithfulPathEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩)
        (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q) adj).counit :=
    congrArg CategoryTheory.Bicategory.Adjunction.counit
      ((pathEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
        (fullyFaithfulPathEvaluation B) adj)
  have hc := (pathEvaluation B).toPseudofunctor.map₂_liftAdjunction_counit
    (fullyFaithfulPathEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩)
    (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q) adj
  rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv] at hc
  -- Cancel strict identity/composition `eqToHom` transports on `pathEvaluation`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hc
  -- Normalize path boundary endpoints `comp_edge` and `id_edge` before matching `hc`.
  change pathCellEquiv _ _ ((pathAdjunctionEquiv p q).symm adj).counit.cell = adj.counit
  rw [← pathEvaluation_map₂, hs]
  exact hc

/-- Transferring a generator adjunction to singleton horizontal paths and then evaluating in
`Paths B` agrees with `(Paths.singleton B).mapAdjunction` on the evaluated adjunction. -/
theorem pathAdjunctionEquiv_singletonAdjunctionEquiv_symm {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g) :
    pathAdjunctionEquiv f.toPath g.toPath
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj) =
      (Paths.singleton B).mapAdjunction (generatorAdjunctionEquiv f g adj) := by
  rw [HorizontalRepresentation.singletonAdjunctionEquiv_symm_apply, generatorAdjunctionEquiv_apply]
  -- Unfold `(horizontalRepresentation B).singletonPseudofunctor.map` on generator arrows.
  erw [pathAdjunctionEquiv_apply]
  exact heq_iff_eq.mp (by
    have hl : HEq
        ((pathEvaluation B).toPseudofunctor.mapAdjunction
          ((horizontalRepresentation B).singletonPseudofunctor.mapAdjunction adj))
        (((horizontalRepresentation B).singletonPseudofunctor.comp
          (pathEvaluation B).toPseudofunctor).mapAdjunction adj) :=
      heq_of_eq (Pseudofunctor.comp_mapAdjunction
        (horizontalRepresentation B).singletonPseudofunctor
        (pathEvaluation B).toPseudofunctor adj).symm
    have hs := congr_arg_heq (fun F : (horizontalRepresentation B).GeneratorBicategory ⥤ᵖ Paths B ↦
        F.mapAdjunction (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj)
      (singletonPseudofunctor_comp_pathEvaluation B)
    exact hl.trans (hs.trans (heq_of_eq (Pseudofunctor.comp_mapAdjunction
      (generatorEvaluation B).toPseudofunctor (Paths.singleton B) adj))))

/-- Evaluating a singleton horizontal path adjunction via `generatorAdjunctionEquiv` agrees with
evaluating via `pathAdjunctionEquiv` and `evaluationAdjunctionEquiv`. -/
theorem generatorAdjunctionEquiv_singletonAdjunctionEquiv {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _
      ⟨a⟩ ⟨b⟩ (HorizontalGlobular.mk f.toPath) (HorizontalGlobular.mk g.toPath)) :
    generatorAdjunctionEquiv f g ((horizontalRepresentation B).singletonAdjunctionEquiv adj) =
      evaluationAdjunctionEquiv f.toPath g.toPath (pathAdjunctionEquiv f.toPath g.toPath adj) := by
  let adj₀ := (horizontalRepresentation B).singletonAdjunctionEquiv adj
  have hadj : adj = (horizontalRepresentation B).singletonAdjunctionEquiv.symm adj₀ :=
    ((horizontalRepresentation B).singletonAdjunctionEquiv.symm_apply_apply adj).symm
  rw [hadj, Equiv.apply_symm_apply, pathAdjunctionEquiv_singletonAdjunctionEquiv_symm,
    singleton_mapAdjunction, ← liftAdjunction_toPath]
  exact ((evaluationAdjunctionEquiv_apply f.toPath g.toPath _).trans
    (mapAdjunction_liftAdjunction f.toPath g.toPath _)).symm

/-- Evaluating a globular path adjunction through `pathEvaluation` and then `Paths.evaluation`
equals the composite pseudofunctor action
`(pathEvaluation B).toPseudofunctor.comp (Paths.evaluation B)`. -/
theorem evaluationAdjunctionEquiv_pathAdjunctionEquiv {a b : B}
    {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)) :
    evaluationAdjunctionEquiv p q (pathAdjunctionEquiv p q adj) =
      ((pathEvaluation B).toPseudofunctor.comp (Paths.evaluation B)).mapAdjunction adj := by
  rw [evaluationAdjunctionEquiv_apply, pathAdjunctionEquiv_apply,
    Pseudofunctor.comp_mapAdjunction]
  -- Both sides represent the same evaluation of the unit and counit 2-cells.
  rfl

/-- Evaluating the left 2-cell component of `(horizontalRepresentation B).singletonAdjunctionIdIso`
gives `((Paths.singleton B).mapAdjunctionIdIso a.obj).hom.τl`. -/
-- `singletonAdjunctionIdIso_hom_τl` + `pathEvaluation_map₂` is the `simp` normal form.
theorem pathEvaluation_map₂_singletonAdjunctionIdIso_hom_τl
    (a : (horizontalRepresentation B).GeneratorBicategory) :
    (pathEvaluation B).map₂ ((horizontalRepresentation B).singletonAdjunctionIdIso a).hom.τl =
      ((Paths.singleton B).mapAdjunctionIdIso a.obj).hom.τl := by
  rw [Pseudofunctor.mapAdjunctionIdIso_hom_τl, singleton_mapId_hom]
  exact (congrArg (pathEvaluation B).map₂
      (HorizontalRepresentation.singletonAdjunctionIdIso_hom_τl
        (R := horizontalRepresentation B) a)).trans
    ((pathEvaluation_map₂ _).trans (horizontalRepresentation_unitIso_inv a.obj))

/-- Evaluating the right 2-cell component of `(horizontalRepresentation B).singletonAdjunctionIdIso`
gives `((Paths.singleton B).mapAdjunctionIdIso a.obj).hom.τr`. -/
-- `singletonAdjunctionIdIso_hom_τr` + `pathEvaluation_map₂` is the `simp` normal form.
theorem pathEvaluation_map₂_singletonAdjunctionIdIso_hom_τr
    (a : (horizontalRepresentation B).GeneratorBicategory) :
    (pathEvaluation B).map₂ ((horizontalRepresentation B).singletonAdjunctionIdIso a).hom.τr =
      ((Paths.singleton B).mapAdjunctionIdIso a.obj).hom.τr := by
  rw [Pseudofunctor.mapAdjunctionIdIso_hom_τr, singleton_mapId_inv]
  exact (congrArg (pathEvaluation B).map₂
      (HorizontalRepresentation.singletonAdjunctionIdIso_hom_τr
        (R := horizontalRepresentation B) a)).trans
    ((pathEvaluation_map₂ _).trans (horizontalRepresentation_unitIso_hom a.obj))

/-- Evaluating the left 2-cell component of
`(horizontalRepresentation B).singletonAdjunctionCompIso` gives the left 2-cell component of
`(Paths.singleton B).mapAdjunctionCompIso` on the evaluated adjunctions. -/
-- `singletonAdjunctionCompIso_hom_τl` + `pathEvaluation_map₂` is the `simp` normal form.
theorem pathEvaluation_map₂_singletonAdjunctionCompIso_hom_τl
    {a b c : (horizontalRepresentation B).GeneratorBicategory}
    {f : a ⟶ b} {g : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : (horizontalRepresentation B).singletonPseudofunctor.map f ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map g)
    (adj₂ : (horizontalRepresentation B).singletonPseudofunctor.map f₂ ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map g₂) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionCompIso adj₁ adj₂).hom.τl =
      ((Paths.singleton B).mapAdjunctionCompIso
        (generatorAdjunctionEquiv (a := a.obj) (b := b.obj) f g
          ((horizontalRepresentation B).singletonAdjunctionEquiv adj₁))
        (generatorAdjunctionEquiv (a := b.obj) (b := c.obj) f₂ g₂
          ((horizontalRepresentation B).singletonAdjunctionEquiv adj₂))).hom.τl := by
  rw [Pseudofunctor.mapAdjunctionCompIso_hom_τl, singleton_mapComp_hom]
  exact (congrArg (pathEvaluation B).map₂
      (HorizontalRepresentation.singletonAdjunctionCompIso_hom_τl
        (R := horizontalRepresentation B) adj₁ adj₂)).trans
    ((pathEvaluation_map₂ _).trans (horizontalRepresentation_mulIso_inv (B := B) f f₂))

/-- Evaluating the right 2-cell component of
`(horizontalRepresentation B).singletonAdjunctionCompIso` gives the right 2-cell component of
`(Paths.singleton B).mapAdjunctionCompIso` on the evaluated adjunctions. -/
-- `singletonAdjunctionCompIso_hom_τr` + `pathEvaluation_map₂` is the `simp` normal form.
theorem pathEvaluation_map₂_singletonAdjunctionCompIso_hom_τr
    {a b c : (horizontalRepresentation B).GeneratorBicategory}
    {f : a ⟶ b} {g : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : (horizontalRepresentation B).singletonPseudofunctor.map f ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map g)
    (adj₂ : (horizontalRepresentation B).singletonPseudofunctor.map f₂ ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map g₂) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionCompIso adj₁ adj₂).hom.τr =
      ((Paths.singleton B).mapAdjunctionCompIso
        (generatorAdjunctionEquiv (a := a.obj) (b := b.obj) f g
          ((horizontalRepresentation B).singletonAdjunctionEquiv adj₁))
        (generatorAdjunctionEquiv (a := b.obj) (b := c.obj) f₂ g₂
          ((horizontalRepresentation B).singletonAdjunctionEquiv adj₂))).hom.τr := by
  rw [Pseudofunctor.mapAdjunctionCompIso_hom_τr, singleton_mapComp_inv]
  exact (congrArg (pathEvaluation B).map₂
      (HorizontalRepresentation.singletonAdjunctionCompIso_hom_τr
        (R := horizontalRepresentation B) adj₁ adj₂)).trans
    ((pathEvaluation_map₂ _).trans (horizontalRepresentation_mulIso_hom (B := B) g₂ g))

/-- The horizontal left zigzag of a singleton-transferred adjunction in
`Paths.implicitDoubleCategory B` is heterogeneously equal to `𝟙 f` after evaluation. -/
theorem pathCellEquiv_leftZigzag_singletonAdjunctionEquiv_symm
    {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g) :
    HEq (pathCellEquiv _ _
        (CategoryTheory.Bicategory.leftZigzag
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).unit
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).counit).cell)
      (𝟙 f) := by
  rw [Adjunction.leftZigzag_eq_eqToHom, pathCellEquiv_eqToHom]
  have h₁ : (𝟙 ((horizontalRepresentation B).singletonPseudofunctor.obj ⟨a⟩) ≫
      (horizontalRepresentation B).singletonPseudofunctor.map f).edge.eval = f := by
    rw [Bicategory.Strict.id_comp]
    exact Quiver.Path.eval_toPath f
  have h₂ : ((horizontalRepresentation B).singletonPseudofunctor.map f ≫
      𝟙 ((horizontalRepresentation B).singletonPseudofunctor.obj ⟨b⟩)).edge.eval = f := by
    rw [Bicategory.Strict.comp_id]
    exact Quiver.Path.eval_toPath f
  generalize_proofs hp
  revert hp
  rw [h₁, h₂]
  intro hp
  exact heq_of_eq (eqToHom_refl f hp)

/-- The horizontal right zigzag of a singleton-transferred adjunction in
`Paths.implicitDoubleCategory B` is heterogeneously equal to `𝟙 g` after evaluation. -/
theorem pathCellEquiv_rightZigzag_singletonAdjunctionEquiv_symm
    {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g) :
    HEq (pathCellEquiv _ _
        (CategoryTheory.Bicategory.rightZigzag
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).unit
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).counit).cell)
      (𝟙 g) := by
  rw [Adjunction.rightZigzag_eq_eqToHom, pathCellEquiv_eqToHom]
  have h₁ : ((horizontalRepresentation B).singletonPseudofunctor.map g ≫
      𝟙 ((horizontalRepresentation B).singletonPseudofunctor.obj ⟨a⟩)).edge.eval = g := by
    rw [Bicategory.Strict.comp_id]
    exact Quiver.Path.eval_toPath g
  have h₂ : (𝟙 ((horizontalRepresentation B).singletonPseudofunctor.obj ⟨b⟩) ≫
      (horizontalRepresentation B).singletonPseudofunctor.map g).edge.eval = g := by
    rw [Bicategory.Strict.id_comp]
    exact Quiver.Path.eval_toPath g
  generalize_proofs hp
  revert hp
  rw [h₁, h₂]
  intro hp
  exact heq_of_eq (eqToHom_refl g hp)

end TauCeti.Bicategory.Paths
