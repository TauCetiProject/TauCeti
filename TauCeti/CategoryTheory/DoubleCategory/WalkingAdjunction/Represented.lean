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
      (TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B)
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
          ((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
            (a := ⟨d.1⟩) (b := ⟨d.2.1⟩) (f := d.2.2.l) (g := d.2.2.r)
            (TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B) d.2.2.adj)⟩ := by
  exact congrArg
    (fun adj ↦ representedAdjunctionEquiv (TauCeti.Bicategory.Paths.horizontalRepresentation B)
      ⟨⟨d.1⟩, ⟨d.2.1⟩, Adj.Hom.mk adj⟩)
    (Pseudofunctor.adjunctionEquiv_symm_apply _ _ _)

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
  (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
    (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
    (TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B) h.adj

private abbrev liftedSingletonAdj {a b : B} (h : Adj.Hom a b) :=
  (TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
    (liftedAdj h)

private theorem pathCellEquiv_comp_generator_comp {x : B}
    {p₁ p₂ p₃ p₄ : (TauCeti.Bicategory.Paths.implicitDoubleCategory B).HorizontalGlobular x x}
    (u : p₁ ⟶ p₂) (w : p₂ ⟶ p₃) (v : p₃ ⟶ p₄)
    (h1 : p₁.edge.eval = p₂.edge.eval) (h4 : p₃.edge.eval = p₄.edge.eval)
    (hu : (TauCeti.Bicategory.Paths.horizontalEvaluation B x x).map u = eqToHom h1)
    (hv : (TauCeti.Bicategory.Paths.horizontalEvaluation B x x).map v = eqToHom h4)
    {β : p₂.edge.eval ⟶ p₃.edge.eval}
    (hw : (TauCeti.Bicategory.Paths.horizontalEvaluation B x x).map w = β)
    {γ : p₁.edge.eval ⟶ p₄.edge.eval} (hγ : HEq β γ) :
    TauCeti.Bicategory.Paths.pathCellEquiv p₁.edge p₄.edge (u ≫ w ≫ v).cell = γ := by
  rw [← TauCeti.Bicategory.Paths.horizontalEvaluation_map, Functor.map_comp, Functor.map_comp,
    hu, hw, hv]
  exact eq_of_heq ((eqToHom_comp_heq _ h1).trans ((comp_eqToHom_heq _ h4).trans hγ))

private theorem generatorEvaluation_map₂_liftedAdj_unit {a b : B} (h : Adj.Hom a b) :
    (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map₂ (liftedAdj h).unit =
      h.adj.unit := by
  refine (Pseudofunctor.map₂_liftAdjunction_unit _ _ _).trans ?_
  simp only [TauCeti.Bicategory.Paths.generatorEvaluation_mapId, Iso.refl_hom,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapComp, Iso.refl_inv]
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem generatorEvaluation_map₂_liftedAdj_counit {a b : B} (h : Adj.Hom a b) :
    (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map₂ (liftedAdj h).counit =
      h.adj.counit := by
  refine (Pseudofunctor.map₂_liftAdjunction_counit _ _ _).trans ?_
  simp only [TauCeti.Bicategory.Paths.generatorEvaluation_mapId, Iso.refl_hom,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapComp, Iso.refl_inv]
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem pathCellEquiv_singleton_unit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv (Quiver.Path.nil : Quiver.Path a a)
      (h.l.toPath.comp h.r.toPath) (liftedSingletonAdj h).unit.cell = h.adj.unit := by
  rw [HorizontalRepresentation.singletonAdjunctionEquiv_symm_unit]
  exact pathCellEquiv_comp_generator_comp
    ((TauCeti.Bicategory.Paths.horizontalRepresentation B).unitIso a).hom
    ((TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonPseudofunctor.map₂
      (liftedAdj h).unit)
    ((TauCeti.Bicategory.Paths.horizontalRepresentation B).mulIso h.l h.r).inv rfl rfl
    (TauCeti.Bicategory.Paths.horizontalRepresentation_unitIso_hom a)
    (TauCeti.Bicategory.Paths.horizontalRepresentation_mulIso_inv h.l h.r)
    (generatorEvaluation_map₂_liftedAdj_unit h) HEq.rfl

private theorem pathCellEquiv_singleton_counit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv (h.r.toPath.comp h.l.toPath)
      (Quiver.Path.nil : Quiver.Path b b) (liftedSingletonAdj h).counit.cell = h.adj.counit := by
  rw [HorizontalRepresentation.singletonAdjunctionEquiv_symm_counit]
  exact pathCellEquiv_comp_generator_comp
    ((TauCeti.Bicategory.Paths.horizontalRepresentation B).mulIso h.r h.l).hom
    ((TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonPseudofunctor.map₂
      (liftedAdj h).counit)
    ((TauCeti.Bicategory.Paths.horizontalRepresentation B).unitIso b).inv rfl rfl
    (TauCeti.Bicategory.Paths.horizontalRepresentation_mulIso_hom h.r h.l)
    (TauCeti.Bicategory.Paths.horizontalRepresentation_unitIso_inv b)
    (generatorEvaluation_map₂_liftedAdj_counit h) HEq.rfl

private theorem pathCellEquiv_eqToHom_comp_eqToHom_heq
    {x y : (TauCeti.Bicategory.Paths.implicitDoubleCategory B).HorizontalBicategory}
    {p p' q q' : x ⟶ y} (hp : p = p') (hq : q' = q) (α : p' ⟶ q') :
    HEq (TauCeti.Bicategory.Paths.pathCellEquiv p.edge q.edge
      (eqToHom hp ≫ α ≫ eqToHom hq).cell)
      (TauCeti.Bicategory.Paths.pathCellEquiv p'.edge q'.edge α.cell) := by
  rw [TauCeti.Bicategory.Paths.pathCellEquiv_eqToHom_comp_eqToHom hp hq α]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private theorem pathsAdjunctionEquiv_eq_implicitExtension {a b : B} (h : Adj.Hom a b) :
    pathsAdjunctionEquiv B ⟨a, b, h⟩ =
      implicitExtension (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r
        (liftedSingletonAdj h) :=
  pathsAdjunctionEquiv_apply ⟨a, b, h⟩

private theorem pathCellEquiv_pathsAdjunctionEquiv_map₂ {a b : B} (h : Adj.Hom a b)
    {x y : implicitTwoCategory.HorizontalBicategory} {p q : x ⟶ y} (α : p ⟶ q)
    {p' q' : (implicitExtension (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r
        (liftedSingletonAdj h)).obj x ⟶
      (implicitExtension (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r
        (liftedSingletonAdj h)).obj y}
    {hp : (implicitExtension (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r
        (liftedSingletonAdj h)).map p = p'}
    {hq : q' = (implicitExtension (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r
        (liftedSingletonAdj h)).map q}
    {β : p' ⟶ q'}
    (hmap : (implicitExtension (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r
        (liftedSingletonAdj h)).map₂ α = eqToHom hp ≫ β ≫ eqToHom hq)
    {γ : ((pathsAdjunctionEquiv B ⟨a, b, h⟩).map p).edge.eval ⟶
      ((pathsAdjunctionEquiv B ⟨a, b, h⟩).map q).edge.eval}
    (hβ : HEq (TauCeti.Bicategory.Paths.pathCellEquiv p'.edge q'.edge β.cell) γ) :
    TauCeti.Bicategory.Paths.pathCellEquiv _ _
      ((pathsAdjunctionEquiv B ⟨a, b, h⟩).map₂ α).cell = γ := by
  have h0 := congr_arg_heq
    (fun K : ImplicitTwoFunctor implicitTwoCategory
        (TauCeti.Bicategory.Paths.implicitDoubleCategory B) ↦
      TauCeti.Bicategory.Paths.pathCellEquiv _ _ (K.map₂ α).cell)
    (pathsAdjunctionEquiv_eq_implicitExtension h)
  have h1 := congrArg (fun θ ↦ TauCeti.Bicategory.Paths.pathCellEquiv _ _ θ.cell) hmap
  exact eq_of_heq (h0.trans ((heq_of_eq h1).trans
    ((pathCellEquiv_eqToHom_comp_eqToHom_heq hp hq β).trans hβ)))

/-- Evaluating `pathsAdjunctionEquiv` on the generating unit recovers `h.adj.unit` in `B`. -/
@[simp]
theorem pathCellEquiv_pathsAdjunctionEquiv_map₂_unit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv _ _
      ((pathsAdjunctionEquiv B ⟨a, b, h⟩).map₂ implicitAdjunction.unit).cell =
      h.adj.unit :=
  pathCellEquiv_pathsAdjunctionEquiv_map₂ h implicitAdjunction.unit
    (implicitExtension_map₂_unit _ _ _ _) (heq_of_eq (pathCellEquiv_singleton_unit h))

/-- Evaluating `pathsAdjunctionEquiv` on the generating counit recovers `h.adj.counit` in `B`. -/
@[simp]
theorem pathCellEquiv_pathsAdjunctionEquiv_map₂_counit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv _ _
      ((pathsAdjunctionEquiv B ⟨a, b, h⟩).map₂ implicitAdjunction.counit).cell =
      h.adj.counit :=
  pathCellEquiv_pathsAdjunctionEquiv_map₂ h implicitAdjunction.counit
    (implicitExtension_map₂_counit _ _ _ _) (heq_of_eq (pathCellEquiv_singleton_counit h))

private theorem eqToHom_pathEvaluation_map₂_eqToHom
    {x y : (TauCeti.Bicategory.Paths.implicitDoubleCategory B).HorizontalBicategory}
    {p q : x ⟶ y}
    {p' q' : (TauCeti.Bicategory.Paths.pathEvaluation B).obj x ⟶
      (TauCeti.Bicategory.Paths.pathEvaluation B).obj y}
    (hp : p' = (TauCeti.Bicategory.Paths.pathEvaluation B).map p)
    (hq : (TauCeti.Bicategory.Paths.pathEvaluation B).map q = q')
    (α : p ⟶ q) {β : p' ⟶ q'}
    (hα : HEq (TauCeti.Bicategory.Paths.pathCellEquiv p.edge q.edge α.cell) β) :
    eqToHom hp ≫ (TauCeti.Bicategory.Paths.pathEvaluation B).map₂ α ≫ eqToHom hq = β := by
  subst hp hq
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    TauCeti.Bicategory.Paths.pathEvaluation_map₂]
  exact eq_of_heq hα

/-- Precomposing with the inclusion of the walking adjunction and postcomposing with
`pathEvaluation B` turns `pathsAdjunctionEquiv B ⟨a, b, h⟩` into `h.adj.toPaths.walkingExtension`.
-/
theorem inclusion_comp_pathsAdjunctionEquiv_comp_pathEvaluation {a b : B} (h : Adj.Hom a b) :
    ((GlobularDouble.inclusion WalkingAdjunction).comp
      (pathsAdjunctionEquiv B ⟨a, b, h⟩).toStrictPseudofunctor).comp
        (TauCeti.Bicategory.Paths.pathEvaluation B) =
      h.adj.toPaths.walkingExtension := by
  have h1 : (GlobularDouble.inclusion WalkingAdjunction).comp
      (pathsAdjunctionEquiv B ⟨a, b, h⟩).toStrictPseudofunctor =
      (liftedSingletonAdj h).walkingExtension :=
    (congrArg (fun K ↦ (GlobularDouble.inclusion WalkingAdjunction).comp K.toStrictPseudofunctor)
      (pathsAdjunctionEquiv_eq_implicitExtension h)).trans
      (inclusion_comp_implicitExtension _ _ _ _)
  refine (congrArg (fun F ↦ F.comp (TauCeti.Bicategory.Paths.pathEvaluation B)) h1).trans ?_
  rw [Bicategory.Adjunction.walkingExtension_comp]
  have hadj : (TauCeti.Bicategory.Paths.pathEvaluation B).mapAdjunction (liftedSingletonAdj h) =
      h.adj.toPaths := by
    ext
    · rw [StrictPseudofunctor.mapAdjunction_unit']
      exact eqToHom_pathEvaluation_map₂_eqToHom _ _ (liftedSingletonAdj h).unit
        (heq_of_eq ((pathCellEquiv_singleton_unit h).trans
          (Bicategory.Adjunction.toPaths_unit h.adj).symm))
    · rw [StrictPseudofunctor.mapAdjunction_counit']
      exact eqToHom_pathEvaluation_map₂_eqToHom _ _ (liftedSingletonAdj h).counit
        (heq_of_eq ((pathCellEquiv_singleton_counit h).trans
          (Bicategory.Adjunction.toPaths_counit h.adj).symm))
  rw [hadj]
  -- `(pathEvaluation B).map` sends singleton paths to themselves definitionally.
  rfl

end GeneralBicategory

end TauCeti.WalkingAdjunction
