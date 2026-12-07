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
import TauCeti.CategoryTheory.Bicategory.Adj.Basic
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
        (TauCeti.Bicategory.Paths.implicitDoubleCategory B) where
  toFun d := representedAdjunctionEquiv (TauCeti.Bicategory.Paths.horizontalRepresentation B)
    ⟨⟨d.1⟩, ⟨d.2.1⟩, Adj.Hom.mk
      ((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
        (a := ⟨d.1⟩) (b := ⟨d.2.1⟩) (f := d.2.2.l) (g := d.2.2.r)
        (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
        (d.2.2.adj :
          (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
            (X := ⟨d.1⟩) (Y := ⟨d.2.1⟩) d.2.2.l ⊣
          (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
            (X := ⟨d.2.1⟩) (Y := ⟨d.1⟩) d.2.2.r))⟩
  invFun K :=
    let d := (representedAdjunctionEquiv
      (TauCeti.Bicategory.Paths.horizontalRepresentation B)).symm K
    ⟨d.1.obj, d.2.1.obj, Adj.Hom.mk
      ((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.mapAdjunction
        d.2.2.adj)⟩
  left_inv d := by
    rcases d with ⟨a, b, h⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    apply Adj.Hom.ext
    · exact TauCeti.Bicategory.Paths.generatorEvaluation_map _
    · exact TauCeti.Bicategory.Paths.generatorEvaluation_map _
    · exact heq_of_eq (congrArg Bicategory.Adjunction.unit
        ((TauCeti.Bicategory.Paths.generatorEvaluation
          B).toPseudofunctor.mapAdjunction_liftAdjunction
          (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
          (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
          (h.adj :
            (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
              (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
            (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
              (X := ⟨b⟩) (Y := ⟨a⟩) h.r)))
    · exact heq_of_eq (congrArg Bicategory.Adjunction.counit
        ((TauCeti.Bicategory.Paths.generatorEvaluation
          B).toPseudofunctor.mapAdjunction_liftAdjunction
          (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
          (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
          (h.adj :
            (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
              (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
            (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
              (X := ⟨b⟩) (Y := ⟨a⟩) h.r)))
  right_inv K := by
    dsimp only
    conv_rhs =>
      rw [← (representedAdjunctionEquiv
        (TauCeti.Bicategory.Paths.horizontalRepresentation B)).apply_symm_apply K]
    congr 1
    rcases (representedAdjunctionEquiv
        (TauCeti.Bicategory.Paths.horizontalRepresentation B)).symm K with ⟨⟨x⟩, ⟨y⟩, H⟩
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    apply Adj.Hom.ext
    · exact (TauCeti.Bicategory.Paths.generatorEvaluation_map _).symm
    · exact (TauCeti.Bicategory.Paths.generatorEvaluation_map _).symm
    · exact heq_of_eq (congrArg Bicategory.Adjunction.unit
        ((TauCeti.Bicategory.Paths.generatorEvaluation
          B).toPseudofunctor.liftAdjunction_mapAdjunction
          (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y) H.adj))
    · exact heq_of_eq (congrArg Bicategory.Adjunction.counit
        ((TauCeti.Bicategory.Paths.generatorEvaluation
          B).toPseudofunctor.liftAdjunction_mapAdjunction
          (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y) H.adj))

variable {B}

theorem pathsAdjunctionEquiv_apply (d : Σ a b : B, Adj.Hom a b) :
    pathsAdjunctionEquiv B d =
      representedAdjunctionEquiv (TauCeti.Bicategory.Paths.horizontalRepresentation B)
        ⟨⟨d.1⟩, ⟨d.2.1⟩, Adj.Hom.mk
          ((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
            (a := ⟨d.1⟩) (b := ⟨d.2.1⟩) (f := d.2.2.l) (g := d.2.2.r)
            (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
            (d.2.2.adj :
              (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
                (X := ⟨d.1⟩) (Y := ⟨d.2.1⟩) d.2.2.l ⊣
              (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
                (X := ⟨d.2.1⟩) (Y := ⟨d.1⟩) d.2.2.r))⟩ :=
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

private theorem pathCellEquiv_singleton_unit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv (Quiver.Path.nil : Quiver.Path a a)
      (h.l.toPath.comp h.r.toPath)
      ((TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
        ((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
          (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
          (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
          (h.adj :
            (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
              (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
            (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
              (X := ⟨b⟩) (Y := ⟨a⟩) h.r))).unit.cell =
      h.adj.unit := by
  let R := TauCeti.Bicategory.Paths.horizontalRepresentation B
  let adj' := (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
    (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
    (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
    (h.adj :
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨b⟩) (Y := ⟨a⟩) h.r)
  -- Express `pathCellEquiv` on the singleton-path boundary as `horizontalEvaluation.map`.
  change (TauCeti.Bicategory.Paths.horizontalEvaluation B a a).map
    (R.singletonAdjunctionEquiv.symm adj').unit = h.adj.unit
  rw [HorizontalRepresentation.singletonAdjunctionEquiv_symm_unit]
  dsimp only [R]
  -- Reduce `singletonPseudofunctor` endpoints in `horizontalEvaluation` comparison maps.
  erw [Functor.map_comp, Functor.map_comp,
    TauCeti.Bicategory.Paths.horizontalRepresentation_unitIso_hom,
    TauCeti.Bicategory.Paths.horizontalRepresentation_mulIso_inv]
  have hunit := congrArg Bicategory.Adjunction.unit
    ((TauCeti.Bicategory.Paths.generatorEvaluation
      B).toPseudofunctor.mapAdjunction_liftAdjunction
      (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
      (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
      (h.adj :
        (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
          (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
        (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
          (X := ⟨b⟩) (Y := ⟨a⟩) h.r))
  simp only [Pseudofunctor.mapAdjunction_unit,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapId,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapComp,
    TauCeti.Bicategory.Paths.generatorEvaluation_map₂] at hunit
  -- Align `singletonPseudofunctor` endpoints with `generatorEvaluation` to close with `hunit`.
  erw [Category.id_comp, Category.comp_id] at hunit ⊢
  exact hunit

private theorem pathCellEquiv_singleton_counit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv (h.r.toPath.comp h.l.toPath)
      (Quiver.Path.nil : Quiver.Path b b)
      ((TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
        ((TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
          (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
          (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
          (h.adj :
            (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
              (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
            (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
              (X := ⟨b⟩) (Y := ⟨a⟩) h.r))).counit.cell =
      h.adj.counit := by
  let R := TauCeti.Bicategory.Paths.horizontalRepresentation B
  let adj' := (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
    (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
    (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
    (h.adj :
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨b⟩) (Y := ⟨a⟩) h.r)
  -- Express `pathCellEquiv` on the singleton-path boundary as `horizontalEvaluation.map`.
  change (TauCeti.Bicategory.Paths.horizontalEvaluation B b b).map
    (R.singletonAdjunctionEquiv.symm adj').counit = h.adj.counit
  rw [HorizontalRepresentation.singletonAdjunctionEquiv_symm_counit]
  dsimp only [R]
  -- Reduce `singletonPseudofunctor` endpoints in `horizontalEvaluation` comparison maps.
  erw [Functor.map_comp, Functor.map_comp,
    TauCeti.Bicategory.Paths.horizontalRepresentation_mulIso_hom,
    TauCeti.Bicategory.Paths.horizontalRepresentation_unitIso_inv]
  have hcounit := congrArg Bicategory.Adjunction.counit
    ((TauCeti.Bicategory.Paths.generatorEvaluation
      B).toPseudofunctor.mapAdjunction_liftAdjunction
      (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
      (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
      (h.adj :
        (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
          (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
        (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
          (X := ⟨b⟩) (Y := ⟨a⟩) h.r))
  simp only [Pseudofunctor.mapAdjunction_counit,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapId,
    TauCeti.Bicategory.Paths.generatorEvaluation_mapComp,
    TauCeti.Bicategory.Paths.generatorEvaluation_map₂] at hcounit
  -- Align `singletonPseudofunctor` endpoints with `generatorEvaluation` to close with `hcounit`.
  erw [Category.id_comp, Category.comp_id] at hcounit ⊢
  exact hcounit

/-- Evaluating `pathsAdjunctionEquiv` on the generating unit recovers `h.adj.unit` in `B`. -/
@[simp]
theorem pathCellEquiv_pathsAdjunctionEquiv_map₂_unit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv _ _
      ((pathsAdjunctionEquiv B ⟨a, b, h⟩).map₂ implicitAdjunction.unit).cell =
      h.adj.unit := by
  let adj' := (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
    (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
    (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
    (h.adj :
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨b⟩) (Y := ⟨a⟩) h.r)
  let A : CategoryTheory.Bicategory.Adjunction
      (B := (TauCeti.Bicategory.Paths.implicitDoubleCategory B).HorizontalBicategory)
      (a := ⟨a⟩) (b := ⟨b⟩)
      (HorizontalGlobular.mk h.l.toPath) (HorizontalGlobular.mk h.r.toPath) :=
    (TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm adj'
  have h1 := implicitExtension_map₂_unit
    (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r A
  refine (congrArg
    (fun α ↦ TauCeti.Bicategory.Paths.pathCellEquiv _ _ α.cell) h1).trans ?_
  dsimp only [A]
  -- Reduce the vertical composition and singleton unit cell wrappers in `Paths B`.
  erw [TauCeti.Bicategory.Paths.pathCellEquiv_vComp, TauCeti.Bicategory.Paths.pathCellEquiv_vComp,
    pathCellEquiv_singleton_unit h]
  -- Reduce `pathCellEquiv` on the boundary `eqToHom`s via `pathEvaluation_map₂`.
  erw [← TauCeti.Bicategory.Paths.pathEvaluation_map₂,
    ← TauCeti.Bicategory.Paths.pathEvaluation_map₂,
    PrelaxFunctor.map₂_eqToHom, PrelaxFunctor.map₂_eqToHom, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- Evaluating `pathsAdjunctionEquiv` on the generating counit recovers `h.adj.counit` in `B`. -/
@[simp]
theorem pathCellEquiv_pathsAdjunctionEquiv_map₂_counit {a b : B} (h : Adj.Hom a b) :
    TauCeti.Bicategory.Paths.pathCellEquiv _ _
      ((pathsAdjunctionEquiv B ⟨a, b, h⟩).map₂ implicitAdjunction.counit).cell =
      h.adj.counit := by
  let adj' := (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
    (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
    (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
    (h.adj :
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨b⟩) (Y := ⟨a⟩) h.r)
  let A : CategoryTheory.Bicategory.Adjunction
      (B := (TauCeti.Bicategory.Paths.implicitDoubleCategory B).HorizontalBicategory)
      (a := ⟨a⟩) (b := ⟨b⟩)
      (HorizontalGlobular.mk h.l.toPath) (HorizontalGlobular.mk h.r.toPath) :=
    (TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm adj'
  have h1 := implicitExtension_map₂_counit
    (TauCeti.Bicategory.Paths.implicitDoubleCategory B) h.l h.r A
  refine (congrArg
    (fun α ↦ TauCeti.Bicategory.Paths.pathCellEquiv _ _ α.cell) h1).trans ?_
  dsimp only [A]
  -- Reduce the vertical composition and singleton counit cell wrappers in `Paths B`.
  erw [TauCeti.Bicategory.Paths.pathCellEquiv_vComp, TauCeti.Bicategory.Paths.pathCellEquiv_vComp,
    pathCellEquiv_singleton_counit h]
  -- Reduce `pathCellEquiv` on the boundary `eqToHom`s via `pathEvaluation_map₂`.
  erw [← TauCeti.Bicategory.Paths.pathEvaluation_map₂,
    ← TauCeti.Bicategory.Paths.pathEvaluation_map₂,
    PrelaxFunctor.map₂_eqToHom, PrelaxFunctor.map₂_eqToHom, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- Evaluating the strict 2-functor `pathsAdjunctionEquiv B ⟨a, b, h⟩` into `Paths B` recovers
the universal extension of `h.adj.toPaths`. -/
theorem inclusion_comp_pathsAdjunctionEquiv_comp_pathEvaluation {a b : B} (h : Adj.Hom a b) :
    ((GlobularDouble.inclusion WalkingAdjunction).comp
      (pathsAdjunctionEquiv B ⟨a, b, h⟩).toStrictPseudofunctor).comp
        (TauCeti.Bicategory.Paths.pathEvaluation B) =
      h.adj.toPaths.walkingExtension := by
  let adj' := (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.liftAdjunction
    (a := ⟨a⟩) (b := ⟨b⟩) (f := h.l) (g := h.r)
    (fun x y ↦ TauCeti.Bicategory.Paths.fullyFaithfulGeneratorEvaluation B x y)
    (h.adj :
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨a⟩) (Y := ⟨b⟩) h.l ⊣
      (TauCeti.Bicategory.Paths.generatorEvaluation B).toPseudofunctor.map
        (X := ⟨b⟩) (Y := ⟨a⟩) h.r)
  have h1 : (GlobularDouble.inclusion WalkingAdjunction).comp
      (pathsAdjunctionEquiv B ⟨a, b, h⟩).toStrictPseudofunctor =
      ((TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
        adj').walkingExtension :=
    inclusion_comp_implicitExtension _ _ _ _
  refine (congrArg (fun F ↦ F.comp (TauCeti.Bicategory.Paths.pathEvaluation B)) h1).trans ?_
  rw [Bicategory.Adjunction.walkingExtension_comp]
  have hadj : (TauCeti.Bicategory.Paths.pathEvaluation B).mapAdjunction
      ((TauCeti.Bicategory.Paths.horizontalRepresentation B).singletonAdjunctionEquiv.symm
        adj') = h.adj.toPaths := by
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
  rfl

end GeneralBicategory

end TauCeti.WalkingAdjunction
