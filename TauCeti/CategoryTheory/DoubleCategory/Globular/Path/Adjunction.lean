/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Adjunction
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

/-- The forward map of `generatorAdjunctionEquiv` acts by pseudofunctorial mapping along
`generatorEvaluation B`. -/
-- `generatorAdjunctionEquiv_unit` and `generatorAdjunctionEquiv_counit` are the `simp` lemmas.
theorem generatorAdjunctionEquiv_apply {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g) :
    generatorAdjunctionEquiv f g adj = (generatorEvaluation B).toPseudofunctor.mapAdjunction adj :=
  (generatorEvaluation B).toPseudofunctor.adjunctionEquiv_apply
    (fullyFaithfulGeneratorEvaluation B) adj

/-- The inverse of `generatorAdjunctionEquiv` is heterogeneously equal to mapping the
adjunction along `generatorInclusion`. -/
theorem generatorAdjunctionEquiv_symm_apply_heq {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    HEq ((generatorAdjunctionEquiv f g).symm adj) ((generatorInclusion B).mapAdjunction adj) := by
  have hs : (generatorAdjunctionEquiv f g).symm adj =
      (generatorEvaluation B).toPseudofunctor.liftAdjunction
        (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj :=
    (generatorEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
      (fullyFaithfulGeneratorEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj
  exact (heq_of_eq hs).trans
    ((generatorEvaluation B).toPseudofunctor.liftAdjunction_heq_mapAdjunction
      (fullyFaithfulGeneratorEvaluation B) (generatorInclusion B).toPseudofunctor
      (by
        rw [← StrictPseudofunctor.comp_toPseudofunctor,
          generatorEvaluation_comp_generatorInclusion, StrictPseudofunctor.id_toPseudofunctor])
      (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) adj)

/-- The unit of `generatorAdjunctionEquiv f g adj` evaluates `adj.unit` under
`generatorEvaluation B`. -/
@[simp]
theorem generatorAdjunctionEquiv_unit {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g) :
    (generatorAdjunctionEquiv f g adj).unit = (generatorEvaluation B).map₂ adj.unit := by
  rw [generatorAdjunctionEquiv_apply]
  exact eq_of_heq ((generatorEvaluation B).mapAdjunction_unit_heq adj)

/-- The counit of `generatorAdjunctionEquiv f g adj` evaluates `adj.counit` under
`generatorEvaluation B`. -/
@[simp]
theorem generatorAdjunctionEquiv_counit {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : @Adjunction (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f g) :
    (generatorAdjunctionEquiv f g adj).counit = (generatorEvaluation B).map₂ adj.counit := by
  rw [generatorAdjunctionEquiv_apply]
  exact eq_of_heq ((generatorEvaluation B).mapAdjunction_counit_heq adj)

/-- The unit of `(generatorAdjunctionEquiv f g).symm adj` inserts `adj.unit` via
`generatorInclusion B`. -/
@[simp]
theorem generatorAdjunctionEquiv_symm_unit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    ((generatorAdjunctionEquiv f g).symm adj).unit = (generatorInclusion B).map₂ adj.unit := by
  have h := (Adjunction.heq_iff_unit_counit rfl rfl HEq.rfl HEq.rfl
    ((generatorAdjunctionEquiv f g).symm adj)
    ((generatorInclusion B).mapAdjunction adj)).mp
    (generatorAdjunctionEquiv_symm_apply_heq adj)
  exact eq_of_heq (h.1.trans ((generatorInclusion B).mapAdjunction_unit_heq adj))

/-- The counit of `(generatorAdjunctionEquiv f g).symm adj` inserts `adj.counit` via
`generatorInclusion B`. -/
@[simp]
theorem generatorAdjunctionEquiv_symm_counit {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    ((generatorAdjunctionEquiv f g).symm adj).counit = (generatorInclusion B).map₂ adj.counit := by
  have h := (Adjunction.heq_iff_unit_counit rfl rfl HEq.rfl HEq.rfl
    ((generatorAdjunctionEquiv f g).symm adj)
    ((generatorInclusion B).mapAdjunction adj)).mp
    (generatorAdjunctionEquiv_symm_apply_heq adj)
  exact eq_of_heq (h.2.trans ((generatorInclusion B).mapAdjunction_counit_heq adj))

/-- Specified adjunctions in `(implicitDoubleCategory B).HorizontalBicategory` correspond
bijectively to specified adjunctions in `Paths B`. -/
def pathAdjunctionEquiv {a b : B} (p : Quiver.Path a b) (q : Quiver.Path b a) :
    @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
        (HorizontalGlobular.mk p) (HorizontalGlobular.mk q) ≃
      @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q :=
  (pathEvaluation B).toPseudofunctor.adjunctionEquiv
    (fullyFaithfulPathEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩)
    (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q)

/-- The forward map of `pathAdjunctionEquiv` acts by pseudofunctorial mapping along
`pathEvaluation B`. -/
-- `pathAdjunctionEquiv_unit` and `pathAdjunctionEquiv_counit` are the `simp` lemmas.
theorem pathAdjunctionEquiv_apply {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)) :
    pathAdjunctionEquiv p q adj = (pathEvaluation B).toPseudofunctor.mapAdjunction adj :=
  (pathEvaluation B).toPseudofunctor.adjunctionEquiv_apply
    (fullyFaithfulPathEvaluation B) adj

/-- The inverse of `pathAdjunctionEquiv` is heterogeneously equal to mapping the
adjunction along `pathInclusion`. -/
theorem pathAdjunctionEquiv_symm_apply_heq {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q) :
    HEq ((pathAdjunctionEquiv p q).symm adj) ((pathInclusion B).mapAdjunction adj) := by
  have hs : (pathAdjunctionEquiv p q).symm adj =
      (pathEvaluation B).toPseudofunctor.liftAdjunction
        (fullyFaithfulPathEvaluation B) (a := ⟨a⟩) (b := ⟨b⟩)
        (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q) adj :=
    (pathEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
      (fullyFaithfulPathEvaluation B) adj
  exact (heq_of_eq hs).trans
    ((pathEvaluation B).toPseudofunctor.liftAdjunction_heq_mapAdjunction
      (fullyFaithfulPathEvaluation B) (pathInclusion B).toPseudofunctor
      (by
        rw [← StrictPseudofunctor.comp_toPseudofunctor,
          pathEvaluation_comp_pathInclusion, StrictPseudofunctor.id_toPseudofunctor])
      (a := ⟨a⟩) (b := ⟨b⟩) (f := HorizontalGlobular.mk p) (g := HorizontalGlobular.mk q) adj)

/-- The unit of `pathAdjunctionEquiv p q adj` is obtained by evaluating `adj.unit.cell` via
`pathCellEquiv`. -/
@[simp]
theorem pathAdjunctionEquiv_unit {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)) :
    (pathAdjunctionEquiv p q adj).unit = pathCellEquiv _ _ adj.unit.cell := by
  rw [pathAdjunctionEquiv_apply]
  exact eq_of_heq (((pathEvaluation B).mapAdjunction_unit_heq adj).trans
    (heq_of_eq (pathEvaluation_map₂ adj.unit)))

/-- The counit of `pathAdjunctionEquiv p q adj` is obtained by evaluating `adj.counit.cell` via
`pathCellEquiv`. -/
@[simp]
theorem pathAdjunctionEquiv_counit {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)) :
    (pathAdjunctionEquiv p q adj).counit = pathCellEquiv _ _ adj.counit.cell := by
  rw [pathAdjunctionEquiv_apply]
  exact eq_of_heq (((pathEvaluation B).mapAdjunction_counit_heq adj).trans
    (heq_of_eq (pathEvaluation_map₂ adj.counit)))

/-- The unit of `(pathAdjunctionEquiv p q).symm adj` inserts `adj.unit` via
`pathInclusion B`. -/
@[simp]
theorem pathAdjunctionEquiv_symm_unit {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q) :
    ((pathAdjunctionEquiv p q).symm adj).unit = (pathInclusion B).map₂ adj.unit := by
  have h := (Adjunction.heq_iff_unit_counit rfl rfl HEq.rfl HEq.rfl
    ((pathAdjunctionEquiv p q).symm adj) ((pathInclusion B).mapAdjunction adj)).mp
    (pathAdjunctionEquiv_symm_apply_heq adj)
  exact eq_of_heq (h.1.trans ((pathInclusion B).mapAdjunction_unit_heq adj))

/-- The counit of `(pathAdjunctionEquiv p q).symm adj` inserts `adj.counit` via
`pathInclusion B`. -/
@[simp]
theorem pathAdjunctionEquiv_symm_counit {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q) :
    ((pathAdjunctionEquiv p q).symm adj).counit = (pathInclusion B).map₂ adj.counit := by
  have h := (Adjunction.heq_iff_unit_counit rfl rfl HEq.rfl HEq.rfl
    ((pathAdjunctionEquiv p q).symm adj) ((pathInclusion B).mapAdjunction adj)).mp
    (pathAdjunctionEquiv_symm_apply_heq adj)
  exact eq_of_heq (h.2.trans ((pathInclusion B).mapAdjunction_counit_heq adj))

/-- Evaluating the unit cell of `(pathAdjunctionEquiv p q).symm adj` via `pathCellEquiv`
recovers `adj.unit`. -/
-- Not `@[simp]`: `Path.eval_nil` simplifies inside `pathCellEquiv`'s `DFunLike` target type.
theorem pathCellEquiv_pathAdjunctionEquiv_symm_unit {a b : B}
    {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q) :
    pathCellEquiv Quiver.Path.nil (p.comp q)
        ((pathAdjunctionEquiv p q).symm adj).unit.cell = adj.unit := by
  have h := congrArg CategoryTheory.Bicategory.Adjunction.unit
    ((pathAdjunctionEquiv p q).apply_symm_apply adj)
  rw [pathAdjunctionEquiv_unit] at h
  exact h

/-- Evaluating the counit cell of `(pathAdjunctionEquiv p q).symm adj` via `pathCellEquiv`
recovers `adj.counit`. -/
-- Not `@[simp]`: `Path.eval_nil` simplifies inside `pathCellEquiv`'s `DFunLike` target type.
theorem pathCellEquiv_pathAdjunctionEquiv_symm_counit {a b : B}
    {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (Paths B) _ ⟨a⟩ ⟨b⟩ p q) :
    pathCellEquiv (q.comp p) Quiver.Path.nil
        ((pathAdjunctionEquiv p q).symm adj).counit.cell = adj.counit := by
  have h := congrArg CategoryTheory.Bicategory.Adjunction.counit
    ((pathAdjunctionEquiv p q).apply_symm_apply adj)
  rw [pathAdjunctionEquiv_counit] at h
  exact h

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

/-- The horizontal left zigzag of any adjunction in
`(implicitDoubleCategory B).HorizontalBicategory` is heterogeneously equal to `𝟙 p.eval`
after evaluation. -/
theorem pathCellEquiv_leftZigzag_heq_id
    {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)) :
    HEq (pathCellEquiv _ _
        (CategoryTheory.Bicategory.leftZigzag adj.unit adj.counit).cell)
      (𝟙 p.eval) := by
  rw [← pathEvaluation_map₂, Adjunction.leftZigzag_eq_eqToHom, PrelaxFunctor.map₂_eqToHom,
    Paths.eqToHom_def]
  have h₁ : (𝟙 (⟨a⟩ : (implicitDoubleCategory B).HorizontalBicategory) ≫
      HorizontalGlobular.mk p).edge.eval = p.eval := by
    rw [Bicategory.Strict.id_comp]
  exact (eqToHom_heq_id_dom _ _ _).trans (congr_arg_heq (fun x ↦ 𝟙 x) h₁)

/-- The horizontal right zigzag of any adjunction in
`(implicitDoubleCategory B).HorizontalBicategory` is heterogeneously equal to `𝟙 q.eval`
after evaluation. -/
theorem pathCellEquiv_rightZigzag_heq_id
    {a b : B} {p : Quiver.Path a b} {q : Quiver.Path b a}
    (adj : @Adjunction (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)) :
    HEq (pathCellEquiv _ _
        (CategoryTheory.Bicategory.rightZigzag adj.unit adj.counit).cell)
      (𝟙 q.eval) := by
  rw [← pathEvaluation_map₂, Adjunction.rightZigzag_eq_eqToHom, PrelaxFunctor.map₂_eqToHom,
    Paths.eqToHom_def]
  have h₁ : (HorizontalGlobular.mk q ≫
      𝟙 (⟨a⟩ : (implicitDoubleCategory B).HorizontalBicategory)).edge.eval = q.eval := by
    rw [Bicategory.Strict.comp_id]
  exact (eqToHom_heq_id_dom _ _ _).trans (congr_arg_heq (fun x ↦ 𝟙 x) h₁)

end TauCeti.Bicategory.Paths
