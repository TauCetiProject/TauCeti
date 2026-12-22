/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Map
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.TwoCategory.Represented

/-!
# Functoriality of represented globular path 2-categories

The globular path double presentation `TauCeti.Bicategory.Paths.implicitDoubleCategory B`
has empty vertical generating quiver, so on any nonempty bicategory it admits no full
two-directional `Representation`. Instead, it carries the canonical one-directional
`HorizontalRepresentation`, and this module lifts every strict `2`-functor
`F : StrictPseudofunctor B C` to a `RepresentedImplicitTwoFunctor` between these
canonical presentations.

The induced functor is natural with respect to `Paths.pathEvaluation`, `Paths.pathInclusion`,
`Paths.generatorEvaluation`, and `Paths.generatorInclusion`. Strictly invertible strict
`2`-functors induce `RepresentedImplicitTwoIso`s.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Propositions 2.5 and 2.7 and comparisons 2.9–2.10.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.StrictPseudofunctor

open Bicategory Quiver
open TauCeti TauCeti.Bicategory TauCeti.StrictDoubleCategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {E : Type u₃} [Bicategory.{w₃, v₃} E]

private theorem map_repIso_hom_aux (F : StrictPseudofunctor B C) {a b : B}
    {p₁ p₂ : Path a b}
    (i₁ : (⟨p₁⟩ : (Paths.implicitDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p₂⟩)
    {q₁ q₂ : Path (F.obj a) (F.obj b)}
    (i₂ : (⟨q₁⟩ : (Paths.implicitDoubleCategory C).HorizontalGlobular (F.obj a) (F.obj b)) ⟶
      ⟨q₂⟩)
    {hp : p₁.eval = p₂.eval} (hi₁ : (Paths.horizontalEvaluation B a b).map i₁ = eqToHom hp)
    {hq : q₁.eval = q₂.eval}
    (hi₂ : (Paths.horizontalEvaluation C (F.obj a) (F.obj b)).map i₂ = eqToHom hq)
    {e₁ : (⟨F.toPrefunctor.mapPath p₁⟩ :
        (Paths.implicitDoubleCategory C).HorizontalGlobular (F.obj a) (F.obj b)) = ⟨q₁⟩}
    {e₂ : (⟨q₂⟩ :
        (Paths.implicitDoubleCategory C).HorizontalGlobular (F.obj a) (F.obj b)) =
      ⟨F.toPrefunctor.mapPath p₂⟩} :
    ((Paths.pathEvaluation B).comp (F.mapPaths.comp (Paths.pathInclusion C))).map₂ i₁ =
      eqToHom e₁ ≫ i₂ ≫ eqToHom e₂ := by
  obtain rfl : F.toPrefunctor.mapPath p₁ = q₁ := congrArg HorizontalGlobular.edge e₁
  obtain rfl : q₂ = F.toPrefunctor.mapPath p₂ := congrArg HorizontalGlobular.edge e₂
  apply (Paths.fullyFaithfulHorizontalEvaluation C (F.obj a) (F.obj b)).map_injective
  have hm : F.mapPaths.map₂ (a := ⟨a⟩) (b := ⟨b⟩) (f := p₁) (g := p₂)
      (Paths.pathCellEquiv p₁ p₂ i₁.cell) = eqToHom hq := by
    rw [F.mapPaths_map₂, ← Paths.horizontalEvaluation_map, hi₁,
      PrelaxFunctor.map₂_eqToHom]
    simp only [eqToHom_trans]
    rfl
  have hL :
      (Paths.horizontalEvaluation C (F.obj a) (F.obj b)).map
        (((Paths.pathEvaluation B).comp (F.mapPaths.comp (Paths.pathInclusion C))).map₂ i₁) =
      (Paths.horizontalEvaluation C (F.obj a) (F.obj b)).map i₂ :=
    (Paths.pathInclusion_map₂ C _).trans (hm.trans hi₂.symm)
  have hR :
      (Paths.horizontalEvaluation C (F.obj a) (F.obj b)).map (eqToHom e₁ ≫ i₂ ≫ eqToHom e₂) =
      (Paths.horizontalEvaluation C (F.obj a) (F.obj b)).map i₂ := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hL.trans hR.symm

/-- Lift a strict `2`-functor between arbitrary bicategories to a represented implicit
`2`-functor between the canonical represented globular path presentations. The body is
exposed so object, generator, and path maps compute cleanly. -/
@[expose]
def representedImplicitTwoFunctor (F : StrictPseudofunctor B C) :
    RepresentedImplicitTwoFunctor
      (Paths.horizontalRepresentation B) (Paths.horizontalRepresentation C) where
  toStrictPseudofunctor :=
    (Paths.pathEvaluation B).comp (F.mapPaths.comp (Paths.pathInclusion C))
  generator f := F.map f
  map_singleton _ := rfl
  preserves := {
    map_unit a := F.map_id a
    map_mul f g := F.map_comp f g
    map_unitIso_hom a := by
      exact map_repIso_hom_aux F ((Paths.horizontalRepresentation B).unitIso a).hom
        ((Paths.horizontalRepresentation C).unitIso (F.obj a)).hom
        (hp := (Path.eval_nil.trans (Paths.horizontalRepresentation_unit a).symm).trans
          (Path.eval_toPath _).symm)
        ((Paths.horizontalRepresentation_unitIso_hom a).trans (eqToHom_refl _ rfl).symm)
        (hq := (Path.eval_nil.trans (Paths.horizontalRepresentation_unit (F.obj a)).symm).trans
          (Path.eval_toPath _).symm)
        ((Paths.horizontalRepresentation_unitIso_hom (F.obj a)).trans (eqToHom_refl _ rfl).symm)
    map_mulIso_hom {a b c} f g := by
      exact map_repIso_hom_aux F ((Paths.horizontalRepresentation B).mulIso f g).hom
        ((Paths.horizontalRepresentation C).mulIso (F.map f) (F.map g)).hom
        (hp := ((Path.eval_cons_cons .nil f g).trans
          (congrArg (· ≫ g) (Path.eval_cons_nil f))).trans
          ((Paths.horizontalRepresentation_mul f g).symm.trans (Path.eval_toPath _).symm))
        ((Paths.horizontalRepresentation_mulIso_hom f g).trans (eqToHom_refl _ rfl).symm)
        (hq := ((Path.eval_cons_cons .nil (F.map f) (F.map g)).trans
          (congrArg (· ≫ F.map g) (Path.eval_cons_nil (F.map f)))).trans
          ((Paths.horizontalRepresentation_mul (F.map f) (F.map g)).symm.trans
            (Path.eval_toPath _).symm))
        ((Paths.horizontalRepresentation_mulIso_hom (F.map f) (F.map g)).trans
          (eqToHom_refl _ rfl).symm) }

@[simp]
theorem representedImplicitTwoFunctor_obj (F : StrictPseudofunctor B C)
    (a : (Paths.implicitDoubleCategory B).HorizontalBicategory) :
    (F.representedImplicitTwoFunctor.obj a).obj = F.obj a.obj := (rfl)

@[simp]
theorem representedImplicitTwoFunctor_generator (F : StrictPseudofunctor B C)
    {a b : B} (f : a ⟶ b) :
    F.representedImplicitTwoFunctor.generator f = F.map f := (rfl)

@[simp]
theorem representedImplicitTwoFunctor_map (F : StrictPseudofunctor B C)
    {a b : (Paths.implicitDoubleCategory B).HorizontalBicategory} (p : a ⟶ b) :
    (F.representedImplicitTwoFunctor.map p).edge = F.toPrefunctor.mapPath p.edge := (rfl)

/-- Evaluating the 2-cell action of `F.representedImplicitTwoFunctor` through `pathCellEquiv`
recovers the action of `F.mapPaths`. -/
@[simp]
theorem pathCellEquiv_representedImplicitTwoFunctor_map₂ (F : StrictPseudofunctor B C)
    {a b : (Paths.implicitDoubleCategory B).HorizontalBicategory} {p q : a ⟶ b} (α : p ⟶ q) :
    Paths.pathCellEquiv _ _ (F.representedImplicitTwoFunctor.map₂ α).cell =
      F.mapPaths.map₂ (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) (f := p.edge) (g := q.edge)
        (Paths.pathCellEquiv p.edge q.edge α.cell) :=
  Paths.pathInclusion_map₂ C _

/-- Lifting the identity strict `2`-functor gives the identity represented implicit
`2`-functor. -/
@[simp]
theorem id_representedImplicitTwoFunctor :
    (StrictPseudofunctor.id B).representedImplicitTwoFunctor =
      RepresentedImplicitTwoFunctor.id (Paths.horizontalRepresentation B) := by
  apply RepresentedImplicitTwoFunctor.ext
  apply ImplicitTwoFunctor.ext
  dsimp only [representedImplicitTwoFunctor, RepresentedImplicitTwoFunctor.id,
    ImplicitTwoFunctor.id_toStrictPseudofunctor]
  rw [id_mapPaths, StrictPseudofunctor.id_comp, Paths.pathEvaluation_comp_pathInclusion]
  exact ImplicitTwoFunctor.id_toStrictPseudofunctor.symm

/-- Lifting strict `2`-functors preserves composition. -/
@[simp]
theorem comp_representedImplicitTwoFunctor (F : StrictPseudofunctor B C)
    (G : StrictPseudofunctor C E) :
    (F.comp G).representedImplicitTwoFunctor =
      F.representedImplicitTwoFunctor.comp G.representedImplicitTwoFunctor := by
  apply RepresentedImplicitTwoFunctor.ext
  apply ImplicitTwoFunctor.ext
  dsimp only [representedImplicitTwoFunctor, RepresentedImplicitTwoFunctor.comp]
  rw [ImplicitTwoFunctor.comp_toStrictPseudofunctor]
  calc
    (Paths.pathEvaluation B).comp ((F.comp G).mapPaths.comp (Paths.pathInclusion E))
        = (Paths.pathEvaluation B).comp
            ((F.mapPaths.comp G.mapPaths).comp (Paths.pathInclusion E)) := by
          rw [comp_mapPaths]
    _ = (Paths.pathEvaluation B).comp
          ((F.mapPaths.comp (StrictPseudofunctor.id (TauCeti.Bicategory.Paths C))).comp
            (G.mapPaths.comp (Paths.pathInclusion E))) := by
          simp only [StrictPseudofunctor.comp_id, StrictPseudofunctor.comp_assoc]
    _ = (Paths.pathEvaluation B).comp
          ((F.mapPaths.comp ((Paths.pathInclusion C).comp (Paths.pathEvaluation C))).comp
            (G.mapPaths.comp (Paths.pathInclusion E))) := by
          rw [Paths.pathInclusion_comp_pathEvaluation]
    _ = ((Paths.pathEvaluation B).comp (F.mapPaths.comp (Paths.pathInclusion C))).comp
          ((Paths.pathEvaluation C).comp (G.mapPaths.comp (Paths.pathInclusion E))) := by
          simp only [StrictPseudofunctor.comp_assoc]

/-- Passing to the represented generator `2`-functor intertwines `Paths.generatorEvaluation`
with the original strict `2`-functor. -/
theorem representedImplicitTwoFunctor_generatorPseudofunctor_comp_generatorEvaluation
    (F : StrictPseudofunctor B C) :
    F.representedImplicitTwoFunctor.generatorPseudofunctor.comp (Paths.generatorEvaluation C) =
      (Paths.generatorEvaluation B).comp F := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    dsimp only [StrictPseudofunctor.comp, StrictlyUnitaryPseudofunctor.comp,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
    rw [Paths.generatorEvaluation_map₂, Paths.generatorEvaluation_map₂]
    have hgp : HEq (F.representedImplicitTwoFunctor.generatorPseudofunctor.map₂ α).hom
        (F.representedImplicitTwoFunctor.map₂ α.hom) :=
      (conj_eqToHom_iff_heq' ..).mp
        (ImplicitTwoFunctor.PreservesHorizontalRepresentation.generatorPseudofunctor_map₂ _ α)
    have hcell := Paths.pathCellEquiv_heq C
      (congrArg HorizontalGlobular.edge
        (HorizontalGlobular.ext (F.representedImplicitTwoFunctor.map_singleton f)).symm)
      (congrArg HorizontalGlobular.edge
        (HorizontalGlobular.ext (F.representedImplicitTwoFunctor.map_singleton g)).symm)
      (HorizontalGlobular.cell_heq
        (HorizontalGlobular.ext (F.representedImplicitTwoFunctor.map_singleton f)).symm
        (HorizontalGlobular.ext (F.representedImplicitTwoFunctor.map_singleton g)).symm hgp)
    refine hcell.trans (heq_of_eq ?_)
    exact (pathCellEquiv_representedImplicitTwoFunctor_map₂ F α.hom).trans
      (F.mapPaths_map₂_toPath _)

/-- Evaluating globular paths after `F.representedImplicitTwoFunctor` agrees with evaluating first
and applying `F.mapPaths`. -/
theorem representedImplicitTwoFunctor_comp_pathEvaluation (F : StrictPseudofunctor B C) :
    F.representedImplicitTwoFunctor.toStrictPseudofunctor.comp (Paths.pathEvaluation C) =
      (Paths.pathEvaluation B).comp F.mapPaths := by
  dsimp only [representedImplicitTwoFunctor]
  simp only [StrictPseudofunctor.comp_assoc, Paths.pathInclusion_comp_pathEvaluation,
    StrictPseudofunctor.comp_id]

/-- Inserting `Paths B` as horizontal globular cells intertwines `F.mapPaths` with
`F.representedImplicitTwoFunctor`. -/
theorem pathInclusion_comp_representedImplicitTwoFunctor (F : StrictPseudofunctor B C) :
    (Paths.pathInclusion B).comp F.representedImplicitTwoFunctor.toStrictPseudofunctor =
      F.mapPaths.comp (Paths.pathInclusion C) :=
  StrictPseudofunctor.section_comp_eq_comp_retraction
    (Paths.pathInclusion_comp_pathEvaluation B) (Paths.pathEvaluation_comp_pathInclusion C)
    (representedImplicitTwoFunctor_comp_pathEvaluation F)

/-- Inserting generators as singleton squares intertwines `F` with
`F.representedImplicitTwoFunctor.generatorPseudofunctor`. -/
theorem generatorInclusion_comp_representedImplicitTwoFunctor_generatorPseudofunctor
    (F : StrictPseudofunctor B C) :
    (Paths.generatorInclusion B).comp F.representedImplicitTwoFunctor.generatorPseudofunctor =
      F.comp (Paths.generatorInclusion C) :=
  StrictPseudofunctor.section_comp_eq_comp_retraction
    (Paths.generatorInclusion_comp_generatorEvaluation B)
    (Paths.generatorEvaluation_comp_generatorInclusion C)
    (representedImplicitTwoFunctor_generatorPseudofunctor_comp_generatorEvaluation F)

/-- Strict two-sided inverse strict `2`-functors induce a represented implicit `2`-isomorphism
between the canonical globular path presentations. -/
def representedImplicitTwoIso (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C B)
    (hFG : F.comp G = StrictPseudofunctor.id B)
    (hGF : G.comp F = StrictPseudofunctor.id C) :
    RepresentedImplicitTwoIso
      (Paths.horizontalRepresentation B) (Paths.horizontalRepresentation C) where
  hom := F.representedImplicitTwoFunctor
  inv := G.representedImplicitTwoFunctor
  hom_inv_id := by
    rw [← comp_representedImplicitTwoFunctor, hFG, id_representedImplicitTwoFunctor]
  inv_hom_id := by
    rw [← comp_representedImplicitTwoFunctor, hGF, id_representedImplicitTwoFunctor]

@[simp]
theorem representedImplicitTwoIso_hom (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C B)
    (hFG : F.comp G = StrictPseudofunctor.id B)
    (hGF : G.comp F = StrictPseudofunctor.id C) :
    (representedImplicitTwoIso F G hFG hGF).hom = F.representedImplicitTwoFunctor := (rfl)

@[simp]
theorem representedImplicitTwoIso_inv (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C B)
    (hFG : F.comp G = StrictPseudofunctor.id B)
    (hGF : G.comp F = StrictPseudofunctor.id C) :
    (representedImplicitTwoIso F G hFG hGF).inv = G.representedImplicitTwoFunctor := (rfl)

end CategoryTheory.StrictPseudofunctor
