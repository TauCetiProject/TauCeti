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

Restricting to represented generators intertwines `Paths.generatorEvaluation`, lifting to
paths intertwines `Paths.pathEvaluation` and the strict inclusions `Paths.pathInclusion` and
`Paths.generatorInclusion`, and strictly invertible strict `2`-functors induce
`RepresentedImplicitTwoIso`s.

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

private theorem pathCellEquiv_symm_mapPaths (F : StrictPseudofunctor B C)
    {a b : B} (p q : Path a b) (θ : p.eval ⟶ q.eval) :
    Paths.pathCellEquiv (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)
        ((Paths.pathCellEquiv (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).symm
          (F.mapPaths.map₂ (a := ⟨a⟩) (b := ⟨b⟩) (f := p) (g := q) θ)) =
      F.mapPaths.map₂ (a := ⟨a⟩) (b := ⟨b⟩) (f := p) (g := q) θ :=
  (Paths.pathCellEquiv _ _).apply_symm_apply _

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
    (⟨(Paths.pathCellEquiv _ _).symm
        (F.mapPaths.map₂ (a := { as := a }) (b := { as := b }) (f := p₁) (g := p₂)
          (Paths.pathCellEquiv p₁ p₂ i₁.cell))⟩ :
        (⟨F.toPrefunctor.mapPath p₁⟩ :
          (Paths.implicitDoubleCategory C).HorizontalGlobular (F.obj a) (F.obj b)) ⟶
          ⟨F.toPrefunctor.mapPath p₂⟩) =
      eqToHom e₁ ≫ i₂ ≫ eqToHom e₂ := by
  obtain rfl : F.toPrefunctor.mapPath p₁ = q₁ := congrArg HorizontalGlobular.edge e₁
  obtain rfl : q₂ = F.toPrefunctor.mapPath p₂ := congrArg HorizontalGlobular.edge e₂
  apply (Paths.fullyFaithfulHorizontalEvaluation C (F.obj a) (F.obj b)).map_injective
  refine ((Paths.pathCellEquiv _ _).apply_symm_apply _).trans ?_
  rw [F.mapPaths_map₂, ← Paths.horizontalEvaluation_map, hi₁, PrelaxFunctor.map₂_eqToHom,
    eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, hi₂]
  simp only [eqToHom_trans]

/-- Lift a strict `2`-functor between arbitrary bicategories to a represented implicit
`2`-functor between the canonical represented globular path presentations. The body is
exposed so object, generator, and path maps compute cleanly. -/
@[expose]
def representedImplicitTwoFunctor (F : StrictPseudofunctor B C) :
    RepresentedImplicitTwoFunctor
      (Paths.horizontalRepresentation B) (Paths.horizontalRepresentation C) where
  toStrictPseudofunctor := StrictPseudofunctor.mk'' {
    obj a := ⟨F.obj a.obj⟩
    map p := ⟨F.toPrefunctor.mapPath p.edge⟩
    map₂ {a b p q} α :=
      ⟨(Paths.pathCellEquiv _ _).symm
        (F.mapPaths.map₂ (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) (f := p.edge) (g := q.edge)
          (Paths.pathCellEquiv p.edge q.edge α.cell))⟩
    map₂_id {a b} p := by
      apply HorizontalGlobular.hom_ext
      apply (Paths.pathCellEquiv _ _).injective
      rw [pathCellEquiv_symm_mapPaths]
      conv_rhs => rw [← Paths.pathEvaluation_map₂, (Paths.pathEvaluation C).map₂_id]
      conv_lhs =>
        arg 2
        rw [← Paths.pathEvaluation_map₂, (Paths.pathEvaluation B).map₂_id]
      exact F.mapPaths.map₂_id (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) p.edge
    map₂_comp {a b f g h} α β := by
      apply HorizontalGlobular.hom_ext
      apply (Paths.pathCellEquiv _ _).injective
      rw [pathCellEquiv_symm_mapPaths]
      conv_rhs =>
        rw [← Paths.pathEvaluation_map₂, (Paths.pathEvaluation C).map₂_comp,
          Paths.pathEvaluation_map₂, Paths.pathEvaluation_map₂,
          pathCellEquiv_symm_mapPaths, pathCellEquiv_symm_mapPaths]
      conv_lhs =>
        arg 2
        rw [← Paths.pathEvaluation_map₂, (Paths.pathEvaluation B).map₂_comp]
      exact F.mapPaths.map₂_comp (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) (f := f.edge) (g := g.edge)
        (h := h.edge) (Paths.pathCellEquiv _ _ α.cell) (Paths.pathCellEquiv _ _ β.cell)
    map_id _ := rfl
    map_comp p q := HorizontalGlobular.ext (F.toPrefunctor.mapPath_comp p.edge q.edge)
    map₂_whisker_left {a b c} p {q q'} α := by
      apply HorizontalGlobular.hom_ext
      apply (Paths.pathCellEquiv _ _).injective
      rw [pathCellEquiv_symm_mapPaths]
      conv_lhs => arg 2; rw [Paths.pathCellEquiv_whiskerLeft]
      conv_rhs =>
        rw [Paths.pathCellEquiv_eqToHom_comp_eqToHom, Paths.pathCellEquiv_whiskerLeft,
          pathCellEquiv_symm_mapPaths]
      exact F.mapPaths_map₂_whiskerLeftEval p.edge (Paths.pathCellEquiv q.edge q'.edge α.cell)
    map₂_whisker_right {a b c} {p p'} α q := by
      apply HorizontalGlobular.hom_ext
      apply (Paths.pathCellEquiv _ _).injective
      rw [pathCellEquiv_symm_mapPaths]
      conv_lhs => arg 2; rw [Paths.pathCellEquiv_whiskerRight]
      conv_rhs =>
        rw [Paths.pathCellEquiv_eqToHom_comp_eqToHom, Paths.pathCellEquiv_whiskerRight,
          pathCellEquiv_symm_mapPaths]
      exact F.mapPaths_map₂_whiskerRightEval (Paths.pathCellEquiv p.edge p'.edge α.cell) q.edge }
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
  pathCellEquiv_symm_mapPaths F p.edge q.edge _

/-- Lifting the identity strict `2`-functor gives the identity represented implicit
`2`-functor. -/
@[simp]
theorem id_representedImplicitTwoFunctor :
    (StrictPseudofunctor.id B).representedImplicitTwoFunctor =
      RepresentedImplicitTwoFunctor.id (Paths.horizontalRepresentation B) := by
  apply RepresentedImplicitTwoFunctor.ext
  apply ImplicitTwoFunctor.ext
  · apply StrictPseudofunctor.hext
    · intro a; rfl
    · intro a b p
      exact heq_of_eq (HorizontalGlobular.ext (Prefunctor.mapPath_id p.edge))
    · intro a b p q α
      refine Paths.hom_heq_of_pathCellEquiv_heq B
        ((HorizontalGlobular.ext (Prefunctor.mapPath_id p.edge)) :
          (StrictPseudofunctor.id B).representedImplicitTwoFunctor.map p =
            (RepresentedImplicitTwoFunctor.id (Paths.horizontalRepresentation B)).map p)
        ((HorizontalGlobular.ext (Prefunctor.mapPath_id q.edge)) :
          (StrictPseudofunctor.id B).representedImplicitTwoFunctor.map q =
            (RepresentedImplicitTwoFunctor.id (Paths.horizontalRepresentation B)).map q) ?_
      rw [pathCellEquiv_representedImplicitTwoFunctor_map₂]
      exact congr_arg_heq (fun K : StrictPseudofunctor (TauCeti.Bicategory.Paths B)
          (TauCeti.Bicategory.Paths B) ↦
        K.map₂ (a := { as := a.obj }) (b := { as := b.obj }) (f := p.edge) (g := q.edge)
          (Paths.pathCellEquiv p.edge q.edge α.cell)) (id_mapPaths (B := B))

/-- Lifting strict `2`-functors preserves composition. -/
@[simp]
theorem comp_representedImplicitTwoFunctor (F : StrictPseudofunctor B C)
    (G : StrictPseudofunctor C E) :
    (F.comp G).representedImplicitTwoFunctor =
      F.representedImplicitTwoFunctor.comp G.representedImplicitTwoFunctor := by
  apply RepresentedImplicitTwoFunctor.ext
  apply ImplicitTwoFunctor.ext
  · apply StrictPseudofunctor.hext
    · intro a; rfl
    · intro a b p
      exact heq_of_eq (HorizontalGlobular.ext
        (Prefunctor.mapPath_comp_apply F.toPrefunctor G.toPrefunctor p.edge))
    · intro a b p q α
      refine Paths.hom_heq_of_pathCellEquiv_heq E
        ((HorizontalGlobular.ext
          (Prefunctor.mapPath_comp_apply F.toPrefunctor G.toPrefunctor p.edge)) :
          (F.comp G).representedImplicitTwoFunctor.map p =
            (F.representedImplicitTwoFunctor.comp G.representedImplicitTwoFunctor).map p)
        ((HorizontalGlobular.ext
          (Prefunctor.mapPath_comp_apply F.toPrefunctor G.toPrefunctor q.edge)) :
          (F.comp G).representedImplicitTwoFunctor.map q =
            (F.representedImplicitTwoFunctor.comp G.representedImplicitTwoFunctor).map q) ?_
      have hl : Paths.pathCellEquiv _ _ ((F.comp G).representedImplicitTwoFunctor.map₂ α).cell =
          (F.comp G).mapPaths.map₂ (a := { as := a.obj }) (b := { as := b.obj })
            (f := p.edge) (g := q.edge) (Paths.pathCellEquiv p.edge q.edge α.cell) :=
        pathCellEquiv_representedImplicitTwoFunctor_map₂ (F.comp G) α
      have hG := pathCellEquiv_representedImplicitTwoFunctor_map₂ G
        (F.representedImplicitTwoFunctor.map₂ α)
      have hF := pathCellEquiv_representedImplicitTwoFunctor_map₂ F α
      have hr : Paths.pathCellEquiv _ _
          ((F.representedImplicitTwoFunctor.comp G.representedImplicitTwoFunctor).map₂ α).cell =
          (F.mapPaths.comp G.mapPaths).map₂ (a := { as := a.obj }) (b := { as := b.obj })
            (f := p.edge) (g := q.edge) (Paths.pathCellEquiv p.edge q.edge α.cell) :=
        hG.trans (congrArg (G.mapPaths.map₂ (a := { as := F.obj a.obj })
          (b := { as := F.obj b.obj }) (f := F.toPrefunctor.mapPath p.edge)
          (g := F.toPrefunctor.mapPath q.edge)) hF)
      exact (heq_of_eq hl).trans ((congr_arg_heq
        (fun K : StrictPseudofunctor (TauCeti.Bicategory.Paths B)
          (TauCeti.Bicategory.Paths E) ↦
          K.map₂ (a := { as := a.obj }) (b := { as := b.obj }) (f := p.edge) (g := q.edge)
            (Paths.pathCellEquiv p.edge q.edge α.cell)) (comp_mapPaths F G)).trans
              (heq_of_eq hr.symm))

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
    -- Express both composed 2-cell maps explicitly before stripping generator singletons.
    change HEq ((Paths.generatorEvaluation C).map₂
        (F.representedImplicitTwoFunctor.generatorPseudofunctor.map₂ α))
      (F.map₂ ((Paths.generatorEvaluation B).map₂ α))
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

/-- Lifting a strict `2`-functor to globular paths intertwines `Paths.pathEvaluation` with
`mapPaths`. -/
theorem representedImplicitTwoFunctor_comp_pathEvaluation (F : StrictPseudofunctor B C) :
    F.representedImplicitTwoFunctor.toStrictPseudofunctor.comp (Paths.pathEvaluation C) =
      (Paths.pathEvaluation B).comp F.mapPaths := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q α
    exact heq_of_eq (pathCellEquiv_representedImplicitTwoFunctor_map₂ F α)

/-- Including strict paths before applying a lifted `2`-functor agrees with mapping paths first
and including into the target globular path `2`-category. -/
theorem pathInclusion_comp_representedImplicitTwoFunctor (F : StrictPseudofunctor B C) :
    (Paths.pathInclusion B).comp F.representedImplicitTwoFunctor.toStrictPseudofunctor =
      F.mapPaths.comp (Paths.pathInclusion C) := by
  apply StrictPseudofunctor.hext
  · intro x; rfl
  · intro x y p; rfl
  · intro x y p q α
    apply heq_of_eq
    apply (Paths.fullyFaithfulPathEvaluation C ⟨F.obj x.as⟩ ⟨F.obj y.as⟩).map_injective
    have h : HEq
        ((F.representedImplicitTwoFunctor.toStrictPseudofunctor.comp
          (Paths.pathEvaluation C)).map₂ ((Paths.pathInclusion B).map₂ α))
        (((Paths.pathEvaluation B).comp F.mapPaths).map₂ ((Paths.pathInclusion B).map₂ α)) :=
      congr_arg_heq (fun K : StrictPseudofunctor
          (Paths.implicitDoubleCategory B).HorizontalBicategory (Bicategory.Paths C) ↦
        K.map₂ (a := ⟨x.as⟩) (b := ⟨y.as⟩) (f := ⟨p⟩) (g := ⟨q⟩) ((Paths.pathInclusion B).map₂ α))
        (representedImplicitTwoFunctor_comp_pathEvaluation F)
    -- Express both `(mapFunctor _ _).map` images as `(Paths.pathEvaluation C).map₂`.
    change (F.representedImplicitTwoFunctor.toStrictPseudofunctor.comp
          (Paths.pathEvaluation C)).map₂ ((Paths.pathInclusion B).map₂ α) =
      (Paths.pathEvaluation C).map₂ ((Paths.pathInclusion C).map₂ (F.mapPaths.map₂ α))
    refine (eq_of_heq h).trans ?_
    -- Compute the RHS of `h` and the target via `pathCellEquiv_pathInclusion_map₂`.
    change F.mapPaths.map₂ (Paths.pathCellEquiv p q ((Paths.pathInclusion B).map₂ α).cell) =
      Paths.pathCellEquiv (F.mapPaths.map p) (F.mapPaths.map q)
        ((Paths.pathInclusion C).map₂ (F.mapPaths.map₂ α)).cell
    rw [Paths.pathCellEquiv_pathInclusion_map₂, Paths.pathCellEquiv_pathInclusion_map₂]

/-- Including `B` into globular generators before applying a lifted generator `2`-functor
agrees with mapping first and including `C`. -/
theorem generatorInclusion_comp_representedImplicitTwoFunctor_generatorPseudofunctor
    (F : StrictPseudofunctor B C) :
    (Paths.generatorInclusion B).comp
        F.representedImplicitTwoFunctor.generatorPseudofunctor =
      F.comp (Paths.generatorInclusion C) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    apply heq_of_eq
    apply (Paths.fullyFaithfulGeneratorEvaluation C ⟨F.obj a⟩ ⟨F.obj b⟩).map_injective
    have h : HEq
        ((F.representedImplicitTwoFunctor.generatorPseudofunctor.comp
          (Paths.generatorEvaluation C)).map₂ ((Paths.generatorInclusion B).map₂ α))
        (((Paths.generatorEvaluation B).comp F).map₂ ((Paths.generatorInclusion B).map₂ α)) :=
      congr_arg_heq (fun K : StrictPseudofunctor
          (Paths.horizontalRepresentation B).GeneratorBicategory C ↦
        K.map₂ (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) ((Paths.generatorInclusion B).map₂ α))
        (representedImplicitTwoFunctor_generatorPseudofunctor_comp_generatorEvaluation F)
    -- Express `(mapFunctor).map` as `(generatorEvaluation C).map₂` on both sides.
    change (Paths.generatorEvaluation C).map₂
        (F.representedImplicitTwoFunctor.generatorPseudofunctor.map₂
          ((Paths.generatorInclusion B).map₂ α)) =
      (Paths.generatorEvaluation C).map₂ ((Paths.generatorInclusion C).map₂ (F.map₂ α))
    refine (eq_of_heq h).trans ?_
    -- Compute the RHS of `h` as `F.map₂` applied to `(generatorEvaluation B).map₂`.
    change F.map₂ ((Paths.generatorEvaluation B).map₂ ((Paths.generatorInclusion B).map₂ α)) = _
    rw [Paths.generatorEvaluation_generatorInclusion_map₂,
      Paths.generatorEvaluation_generatorInclusion_map₂]
    -- Both sides reduce to `F.map₂ α`.
    rfl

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
