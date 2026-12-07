/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Implicit
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path
public import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.FullyFaithful
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

/-!
# The walking adjunction in represented implicit 2-categories and general bicategories

When an implicit 2-category admits a horizontal representation `R`, generator-preserving
strict 2-functors out of `TauCeti.WalkingAdjunction.implicitTwoCategory` correspond
bijectively to specified adjunctions between generators in `R.GeneratorBicategory`.

Specializing to the canonical horizontal representation on
`TauCeti.Bicategory.Paths.implicitDoubleCategory B` for an arbitrary (non-strict) bicategory `B`
shows that specified adjunctions in `B`—with their full units and counits—correspond bijectively
to generator-preserving strict 2-functors from the walking adjunction into
`TauCeti.Bicategory.Paths.implicitDoubleCategory B`.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1, 3.1, and Propositions 2.5, 2.7.
-/

public section

universe w v s u h

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory
open scoped Bicategory

section Represented

variable {O : Type u} {H : Quiver.{h} O} {D : ImplicitTwoCategory.{s} O H}
  (R : D.HorizontalRepresentation)

/-- In a horizontally represented implicit 2-category, generator-preserving strict 2-functors
from the walking adjunction correspond bijectively to specified adjunctions in the
represented generator bicategory. Its body is exposed so object and generator projections compute
in dependent adjunction types. -/
@[expose]
def representedAdjunctionEquiv :
    (Σ a b : R.GeneratorBicategory, Adj.Hom a b) ≃
      ImplicitTwoFunctor implicitTwoCategory D :=
  R.singletonAdjunctionBundleEquiv.trans (implicitAdjunctionEquiv D)

theorem representedAdjunctionEquiv_apply
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    representedAdjunctionEquiv R d =
      implicitExtension D d.2.2.l d.2.2.r (R.singletonAdjunctionEquiv.symm d.2.2.adj) :=
  (rfl)

@[simp]
theorem representedAdjunctionEquiv_obj_plus
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    (representedAdjunctionEquiv R d).obj ⟨plus⟩ = ⟨d.1.obj⟩ :=
  (rfl)

@[simp]
theorem representedAdjunctionEquiv_obj_minus
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    (representedAdjunctionEquiv R d).obj ⟨minus⟩ = ⟨d.2.1.obj⟩ :=
  (rfl)

@[simp]
theorem representedAdjunctionEquiv_generator_f
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    (representedAdjunctionEquiv R d).generator WalkingAdjunctionQuiver.Arrow.f = d.2.2.l :=
  (rfl)

@[simp]
theorem representedAdjunctionEquiv_generator_g
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    (representedAdjunctionEquiv R d).generator WalkingAdjunctionQuiver.Arrow.g = d.2.2.r :=
  (rfl)

@[simp]
theorem representedAdjunctionEquiv_symm_fst (K : ImplicitTwoFunctor implicitTwoCategory D) :
    ((representedAdjunctionEquiv R).symm K).1 = ⟨(K.obj ⟨plus⟩).obj⟩ :=
  (rfl)

@[simp]
theorem representedAdjunctionEquiv_symm_snd_fst
    (K : ImplicitTwoFunctor implicitTwoCategory D) :
    ((representedAdjunctionEquiv R).symm K).2.1 = ⟨(K.obj ⟨minus⟩).obj⟩ :=
  (rfl)

@[simp]
theorem representedAdjunctionEquiv_symm_snd_snd_l
    (K : ImplicitTwoFunctor implicitTwoCategory D) :
    ((representedAdjunctionEquiv R).symm K).2.2.l = K.generator .f :=
  (rfl)

@[simp]
theorem representedAdjunctionEquiv_symm_snd_snd_r
    (K : ImplicitTwoFunctor implicitTwoCategory D) :
    ((representedAdjunctionEquiv R).symm K).2.2.r = K.generator .g :=
  (rfl)

@[simp]
theorem representedAdjunctionEquiv_symm_snd_snd_adj
    (K : ImplicitTwoFunctor implicitTwoCategory D) :
    ((representedAdjunctionEquiv R).symm K).2.2.adj =
      R.singletonAdjunctionEquiv (K.mapSingletonAdjunction implicitSingletonAdjunction).adj :=
  (rfl)

end Represented

section GeneralBicategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B]

/-- For an arbitrary (not necessarily strict) bicategory `B`, specified adjunctions in `B`
correspond bijectively to generator-preserving strict 2-functors from the walking adjunction
into the implicit path double presentation `TauCeti.Bicategory.Paths.implicitDoubleCategory B`.
Its body is exposed so object and generator projections compute in dependent 2-cell types. -/
@[expose]
def pathsAdjunctionEquiv :
    (Σ a b : B, Adj.Hom a b) ≃
      ImplicitTwoFunctor implicitTwoCategory
        (TauCeti.Bicategory.Paths.implicitDoubleCategory B) :=
  let R := TauCeti.Bicategory.Paths.horizontalRepresentation B
  let eObj : B ≃ R.GeneratorBicategory :=
    { toFun := fun a ↦ ⟨a⟩
      invFun := fun a ↦ a.obj
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eAdj {a b : B} (f : a ⟶ b) (g : b ⟶ a) :=
    (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.adjunctionEquiv
      (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g)
      (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
  let eHom (a b : B) : Adj.Hom a b ≃ Adj.Hom (⟨a⟩ : R.GeneratorBicategory) ⟨b⟩ :=
    { toFun := fun h ↦ Adj.Hom.mk ((eAdj h.l h.r).symm h.adj)
      invFun := fun h ↦ Adj.Hom.mk (eAdj h.l h.r h.adj)
      left_inv := fun h ↦ congrArg (Adj.Hom.mk (l := h.l) (r := h.r))
        ((eAdj h.l h.r).apply_symm_apply h.adj)
      right_inv := fun h ↦ congrArg (Adj.Hom.mk (l := h.l) (r := h.r))
        ((eAdj h.l h.r).symm_apply_apply h.adj) }
  (Equiv.sigmaCongr eObj fun a ↦ Equiv.sigmaCongr eObj fun b ↦ eHom a b).trans
    (representedAdjunctionEquiv R)

variable {B}

theorem pathsAdjunctionEquiv_apply (d : Σ a b : B, Adj.Hom a b) :
    pathsAdjunctionEquiv B d =
      representedAdjunctionEquiv (TauCeti.Bicategory.Paths.horizontalRepresentation B)
        ⟨⟨d.1⟩, ⟨d.2.1⟩, Adj.Hom.mk
          (((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.adjunctionEquiv
            (a := ⟨d.1⟩) (b := ⟨d.2.1⟩) (f := d.2.2.l) (g := d.2.2.r)
            (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)).symm
            d.2.2.adj)⟩ :=
  (rfl)

@[simp]
theorem pathsAdjunctionEquiv_obj_plus (d : Σ a b : B, Adj.Hom a b) :
    (pathsAdjunctionEquiv B d).obj ⟨plus⟩ = ⟨d.1⟩ :=
  (rfl)

@[simp]
theorem pathsAdjunctionEquiv_obj_minus (d : Σ a b : B, Adj.Hom a b) :
    (pathsAdjunctionEquiv B d).obj ⟨minus⟩ = ⟨d.2.1⟩ :=
  (rfl)

@[simp]
theorem pathsAdjunctionEquiv_generator_f (d : Σ a b : B, Adj.Hom a b) :
    (pathsAdjunctionEquiv B d).generator WalkingAdjunctionQuiver.Arrow.f = d.2.2.l :=
  (rfl)

@[simp]
theorem pathsAdjunctionEquiv_generator_g (d : Σ a b : B, Adj.Hom a b) :
    (pathsAdjunctionEquiv B d).generator WalkingAdjunctionQuiver.Arrow.g = d.2.2.r :=
  (rfl)

@[simp]
theorem pathsAdjunctionEquiv_symm_fst (K : ImplicitTwoFunctor implicitTwoCategory
    (TauCeti.Bicategory.Paths.implicitDoubleCategory B)) :
    ((pathsAdjunctionEquiv B).symm K).1 = (K.obj ⟨plus⟩).obj :=
  (rfl)

@[simp]
theorem pathsAdjunctionEquiv_symm_snd_fst (K : ImplicitTwoFunctor implicitTwoCategory
    (TauCeti.Bicategory.Paths.implicitDoubleCategory B)) :
    ((pathsAdjunctionEquiv B).symm K).2.1 = (K.obj ⟨minus⟩).obj :=
  (rfl)

@[simp]
theorem pathsAdjunctionEquiv_symm_snd_snd_l (K : ImplicitTwoFunctor implicitTwoCategory
    (TauCeti.Bicategory.Paths.implicitDoubleCategory B)) :
    ((pathsAdjunctionEquiv B).symm K).2.2.l = K.generator .f :=
  (rfl)

@[simp]
theorem pathsAdjunctionEquiv_symm_snd_snd_r (K : ImplicitTwoFunctor implicitTwoCategory
    (TauCeti.Bicategory.Paths.implicitDoubleCategory B)) :
    ((pathsAdjunctionEquiv B).symm K).2.2.r = K.generator .g :=
  (rfl)

@[simp]
theorem pathsAdjunctionEquiv_symm_snd_snd_adj (K : ImplicitTwoFunctor implicitTwoCategory
    (TauCeti.Bicategory.Paths.implicitDoubleCategory B)) :
    ((pathsAdjunctionEquiv B).symm K).2.2.adj =
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.mapAdjunction
        ((TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv
          (K.mapSingletonAdjunction implicitSingletonAdjunction).adj) :=
  Pseudofunctor.adjunctionEquiv_apply _ _ _

private abbrev liftedAdj {a b : B} (h : Adj.Hom a b) :
    CategoryTheory.Bicategory.Adjunction
      (B := (TauCeti.Bicategory.Paths.horizontalRepresentation B).GeneratorBicategory)
      (a := ⟨a⟩) (b := ⟨b⟩) h.l h.r :=
  ((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.adjunctionEquiv
    (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
    (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)).symm h.adj

private theorem generatorEvaluation_map₂_liftedAdj_unit {a b : B} (h : Adj.Hom a b) :
    (TauCeti.Bicategory.Paths.generatorEvaluation B).map₂ (liftedAdj h).unit = h.adj.unit := by
  have hunit := congrArg Bicategory.Adjunction.unit
    (((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.adjunctionEquiv
      (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
      (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)).apply_symm_apply
      h.adj)
  simp only [Pseudofunctor.adjunctionEquiv_apply, Pseudofunctor.mapAdjunction_unit,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapId,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapComp] at hunit
  -- Align `GeneratorBicategory` identity/composite endpoints with `B`.
  erw [Category.id_comp, Category.comp_id] at hunit
  exact hunit

private theorem generatorEvaluation_map₂_liftedAdj_counit {a b : B} (h : Adj.Hom a b) :
    (TauCeti.Bicategory.Paths.generatorEvaluation B).map₂ (liftedAdj h).counit =
      h.adj.counit := by
  have hcounit := congrArg Bicategory.Adjunction.counit
    (((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.adjunctionEquiv
      (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
      (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)).apply_symm_apply
      h.adj)
  simp only [Pseudofunctor.adjunctionEquiv_apply, Pseudofunctor.mapAdjunction_counit,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapId,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapComp] at hcounit
  -- Align `GeneratorBicategory` identity/composite endpoints with `B`.
  erw [Category.id_comp, Category.comp_id] at hcounit
  exact hcounit

private theorem pathCellEquiv_singleton_unit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv (Quiver.Path.nil : Quiver.Path a a)
      (h.l.toPath.comp h.r.toPath)
      ((TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
        (liftedAdj h)).unit.cell =
      h.adj.unit := by
  let R := TauCeti.Bicategory.Paths.horizontalRepresentation B
  -- Express `pathCellEquiv` on the singleton-path boundary as `horizontalEvaluation.map`.
  change (TauCeti.Bicategory.Paths.horizontalEvaluation B a a).map
    (R.singletonAdjunctionEquiv.symm (liftedAdj h)).unit = h.adj.unit
  rw [HorizontalRepresentation.singletonAdjunctionEquiv_symm_unit]
  dsimp only [R]
  -- Reduce `singletonPseudofunctor` endpoints in `horizontalEvaluation` comparison maps.
  erw [Functor.map_comp, Functor.map_comp,
    TauCeti.Bicategory.Paths.horizontalRepresentation_unitIso_hom,
    TauCeti.Bicategory.Paths.horizontalRepresentation_mulIso_inv,
    Category.id_comp, Category.comp_id]
  exact generatorEvaluation_map₂_liftedAdj_unit h

private theorem pathCellEquiv_singleton_counit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv (h.r.toPath.comp h.l.toPath)
      (Quiver.Path.nil : Quiver.Path b b)
      ((TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
        (liftedAdj h)).counit.cell =
      h.adj.counit := by
  let R := TauCeti.Bicategory.Paths.horizontalRepresentation B
  -- Express `pathCellEquiv` on the singleton-path boundary as `horizontalEvaluation.map`.
  change (TauCeti.Bicategory.Paths.horizontalEvaluation B b b).map
    (R.singletonAdjunctionEquiv.symm (liftedAdj h)).counit = h.adj.counit
  rw [HorizontalRepresentation.singletonAdjunctionEquiv_symm_counit]
  dsimp only [R]
  -- Reduce `singletonPseudofunctor` endpoints in `horizontalEvaluation` comparison maps.
  erw [Functor.map_comp, Functor.map_comp,
    TauCeti.Bicategory.Paths.horizontalRepresentation_mulIso_hom,
    TauCeti.Bicategory.Paths.horizontalRepresentation_unitIso_inv,
    Category.id_comp, Category.comp_id]
  exact generatorEvaluation_map₂_liftedAdj_counit h

private theorem pathCellEquiv_eqToHom_comp_eqToHom_heq
    {x y : (TauCeti.Bicategory.Paths.implicitDoubleCategory B).HorizontalBicategory}
    {p p' q q' : x ⟶ y} (hp : p = p') (hq : q' = q) (α : p' ⟶ q') :
    HEq (TauCeti.Bicategory.Paths.pathCellEquiv p.edge q.edge
      (eqToHom hp ≫ α ≫ eqToHom hq).cell)
      (TauCeti.Bicategory.Paths.pathCellEquiv p'.edge q'.edge α.cell) := by
  subst hp hq
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact HEq.rfl

/-- Evaluating `pathsAdjunctionEquiv` on the generating unit recovers `h.adj.unit` in `B`. -/
@[simp]
theorem pathCellEquiv_pathsAdjunctionEquiv_map₂_unit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv _ _
      ((pathsAdjunctionEquiv B ⟨a, b, h⟩).map₂ implicitAdjunction.unit).cell =
      h.adj.unit := by
  let A := (TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
    (liftedAdj h)
  have h1 := congrArg (fun α ↦ TauCeti.Bicategory.Paths.pathCellEquiv _ _ α.cell)
    (implicitExtension_map₂_unit (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r A)
  exact eq_of_heq ((heq_of_eq h1).trans
    ((pathCellEquiv_eqToHom_comp_eqToHom_heq _ _ A.unit).trans
      (heq_of_eq (pathCellEquiv_singleton_unit h))))

/-- Evaluating `pathsAdjunctionEquiv` on the generating counit recovers `h.adj.counit` in `B`. -/
@[simp]
theorem pathCellEquiv_pathsAdjunctionEquiv_map₂_counit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv _ _
      ((pathsAdjunctionEquiv B ⟨a, b, h⟩).map₂ implicitAdjunction.counit).cell =
      h.adj.counit := by
  let A := (TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
    (liftedAdj h)
  have h1 := congrArg (fun α ↦ TauCeti.Bicategory.Paths.pathCellEquiv _ _ α.cell)
    (implicitExtension_map₂_counit (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r A)
  exact eq_of_heq ((heq_of_eq h1).trans
    ((pathCellEquiv_eqToHom_comp_eqToHom_heq _ _ A.counit).trans
      (heq_of_eq (pathCellEquiv_singleton_counit h))))

/-- Precomposing with the inclusion of the walking adjunction and postcomposing with
`pathEvaluation B` turns `pathsAdjunctionEquiv B ⟨a, b, h⟩` into `h.adj.toPaths.walkingExtension`.
-/
theorem inclusion_comp_pathsAdjunctionEquiv_comp_pathEvaluation {a b : B} (h : Adj.Hom a b) :
    ((GlobularDouble.inclusion WalkingAdjunction).comp
      (pathsAdjunctionEquiv B ⟨a, b, h⟩).toStrictPseudofunctor).comp
        (TauCeti.Bicategory.Paths.pathEvaluation B) =
      h.adj.toPaths.walkingExtension := by
  let A := (TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
    (liftedAdj h)
  have h1 : (GlobularDouble.inclusion WalkingAdjunction).comp
      (pathsAdjunctionEquiv B ⟨a, b, h⟩).toStrictPseudofunctor = A.walkingExtension :=
    inclusion_comp_implicitExtension _ _ _ _
  refine (congrArg (fun F ↦ F.comp (TauCeti.Bicategory.Paths.pathEvaluation B)) h1).trans ?_
  rw [Bicategory.Adjunction.walkingExtension_comp]
  have hadj : (TauCeti.Bicategory.Paths.pathEvaluation B).mapAdjunction A = h.adj.toPaths := by
    ext
    · rw [StrictPseudofunctor.mapAdjunction_unit']
      have hcell := pathCellEquiv_singleton_unit h
      -- Reduce `singletonPseudofunctor` and `pathEvaluation` path endpoints inside `eqToHom`.
      erw [TauCeti.Bicategory.Paths.pathEvaluation_map₂, hcell, eqToHom_refl, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      exact (Bicategory.Adjunction.toPaths_unit h.adj).symm
    · rw [StrictPseudofunctor.mapAdjunction_counit']
      have hcell := pathCellEquiv_singleton_counit h
      -- Reduce `singletonPseudofunctor` and `pathEvaluation` path endpoints inside `eqToHom`.
      erw [TauCeti.Bicategory.Paths.pathEvaluation_map₂, hcell, eqToHom_refl, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      exact (Bicategory.Adjunction.toPaths_counit h.adj).symm
  rw [hadj]
  -- `(pathEvaluation B).map` sends singleton paths to themselves definitionally.
  rfl

end GeneralBicategory

end TauCeti.WalkingAdjunction
