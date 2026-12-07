/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Map
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.TwoCategory.Represented

/-!
# Functoriality of represented globular path 2-categories

The globular path double presentation `TauCeti.Bicategory.Paths.implicitDoubleCategory B`
has empty vertical generating quiver, so on any nonempty bicategory it admits no full
two-directional `Representation`. Instead, it carries the canonical one-directional
`HorizontalRepresentation`, and this module lifts every strict `2`-functor
`F : StrictPseudofunctor B C` to a `RepresentedImplicitTwoFunctor` between these
canonical presentations.

Restricting to represented generators intertwines `Paths.generatorEvaluation`, and strictly
invertible strict `2`-functors induce `RepresentedImplicitTwoIso`s.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Propositions 2.5 and 2.7 and comparisons 2.9–2.10.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace TauCeti.Bicategory.Paths

open CategoryTheory StrictDoubleCategory

/-- On a nonempty bicategory, the empty-vertical globular path double presentation admits
no two-directional `Representation`, because it has no vertical generators at all. -/
theorem isEmpty_representation (B : Type u₁) [Bicategory.{w₁, v₁} B] [Nonempty B] :
    IsEmpty (implicitDoubleCategory B).Representation := by
  obtain ⟨a⟩ := ‹Nonempty B›
  let _inst : IsEmpty (@Quiver.Hom B (GlobularDouble.emptyQuiver B) a a) := ⟨fun h ↦ by cases h⟩
  exact (implicitDoubleCategory B).isEmpty_representation_of_isEmpty_vertical_hom
    (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) a)

end TauCeti.Bicategory.Paths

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

private theorem pathEvaluation_map₂_eqToHom_conj (B : Type u₁) [Bicategory.{w₁, v₁} B]
    {a b : (Paths.implicitDoubleCategory B).HorizontalBicategory}
    {p₁ p₂ q₁ q₂ : a ⟶ b} (hp : p₂ = p₁) (hq : q₁ = q₂) (α : p₁ ⟶ q₁) :
    Paths.pathCellEquiv p₂.edge q₂.edge (eqToHom hp ≫ α ≫ eqToHom hq).cell =
      (eqToHom (congrArg (fun p : a ⟶ b ↦ p.edge.eval) hp) :
          p₂.edge.eval ⟶ p₁.edge.eval) ≫
        Paths.pathCellEquiv p₁.edge q₁.edge α.cell ≫
          (eqToHom (congrArg (fun q : a ⟶ b ↦ q.edge.eval) hq) :
            q₁.edge.eval ⟶ q₂.edge.eval) := by
  subst hp hq
  simp

private theorem eqToHom_comp_comp_eqToHom_heq' {C : Type*} [Category C]
    {x x' y y' : C} (hx : x = x') (θ : x' ⟶ y') (hy : y' = y) :
    HEq (eqToHom hx ≫ θ ≫ eqToHom hy) θ := by
  subst hx hy
  simp

private theorem map₂_heq_id_of_heq (F : StrictPseudofunctor B C) {a b : B}
    {u₁ u₂ g₁ : a ⟶ b} (hu₁ : u₁ = g₁) (hu₂ : u₂ = g₁)
    {θ : u₁ ⟶ u₂} (hθ : HEq θ (𝟙 g₁))
    {g₂ : F.obj a ⟶ F.obj b} (hg : F.map g₁ = g₂) :
    HEq (F.map₂ θ) (𝟙 g₂) := by
  subst hu₁ hu₂
  cases hθ
  rw [F.map₂_id]
  subst hg
  rfl

private theorem map_repIso_hom_aux (F : StrictPseudofunctor B C) {a b : B}
    {p₁ p₂ : Path a b}
    (i₁ : (⟨p₁⟩ : (Paths.implicitDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p₂⟩)
    {q₁ q₃ q₄ : Path (F.obj a) (F.obj b)}
    (hq₁ : F.toPrefunctor.mapPath p₁ = q₁)
    (hq₂ : F.toPrefunctor.mapPath p₂ = q₃) (hq₃ : q₃ = q₄)
    {g₁ : a ⟶ b} (hp₁ : p₁.eval = g₁) (hp₂ : p₂.eval = g₁)
    (hi₁ : HEq ((Paths.horizontalEvaluation B a b).map i₁) (𝟙 g₁))
    {g₂ : F.obj a ⟶ F.obj b} (hg : F.map g₁ = g₂)
    (i₂ : (⟨q₁⟩ : (Paths.implicitDoubleCategory C).HorizontalGlobular (F.obj a) (F.obj b)) ⟶
      ⟨q₄⟩)
    (hi₂ : HEq ((Paths.horizontalEvaluation C (F.obj a) (F.obj b)).map i₂) (𝟙 g₂))
    (e₁ : (⟨F.toPrefunctor.mapPath p₁⟩ :
        (Paths.implicitDoubleCategory C).HorizontalGlobular (F.obj a) (F.obj b)) = ⟨q₁⟩)
    (e₂ : (⟨q₄⟩ :
        (Paths.implicitDoubleCategory C).HorizontalGlobular (F.obj a) (F.obj b)) =
      ⟨F.toPrefunctor.mapPath p₂⟩) :
    (⟨(Paths.pathCellEquiv _ _).symm
        (F.mapPaths.map₂ (a := { as := a }) (b := { as := b }) (f := p₁) (g := p₂)
          (Paths.pathCellEquiv p₁ p₂ i₁.cell))⟩ :
        (⟨F.toPrefunctor.mapPath p₁⟩ :
          (Paths.implicitDoubleCategory C).HorizontalGlobular (F.obj a) (F.obj b)) ⟶
          ⟨F.toPrefunctor.mapPath p₂⟩) =
      eqToHom e₁ ≫ i₂ ≫ eqToHom e₂ := by
  subst hq₁ hq₂ hq₃
  apply (Paths.fullyFaithfulHorizontalEvaluation C (F.obj a) (F.obj b)).map_injective
  refine ((Paths.pathCellEquiv _ _).apply_symm_apply _).trans ?_
  rw [F.mapPaths_map₂, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  refine eq_of_heq ?_
  have hl : HEq (eqToHom (F.map_pathEval p₁).symm ≫
        F.map₂ ((Paths.horizontalEvaluation B a b).map i₁) ≫ eqToHom (F.map_pathEval p₂))
      (𝟙 g₂) :=
    (eqToHom_comp_comp_eqToHom_heq' ..).trans (map₂_heq_id_of_heq F hp₁ hp₂ hi₁ hg)
  exact hl.trans ((eqToHom_comp_comp_eqToHom_heq' ..).trans hi₂).symm

private theorem pathEvaluation_whiskerLeft (B : Type u₁) [Bicategory.{w₁, v₁} B]
    {a b c : (Paths.implicitDoubleCategory B).HorizontalBicategory}
    (p : a ⟶ b) {q q' : b ⟶ c} (α : q ⟶ q') :
    Paths.pathCellEquiv (p ≫ q).edge (p ≫ q').edge (p ◁ α).cell =
      Path.whiskerLeftEval p.edge (Paths.pathCellEquiv q.edge q'.edge α.cell) := by
  have h := (Paths.pathEvaluation B).map₂_whisker_left p α
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Paths.pathEvaluation_map₂] at h
  exact eq_of_heq ((heq_of_eq h).trans (eqToHom_comp_comp_eqToHom_heq' ..))

private theorem pathEvaluation_whiskerRight (B : Type u₁) [Bicategory.{w₁, v₁} B]
    {a b c : (Paths.implicitDoubleCategory B).HorizontalBicategory}
    {p p' : a ⟶ b} (α : p ⟶ p') (q : b ⟶ c) :
    Paths.pathCellEquiv (p ≫ q).edge (p' ≫ q).edge (α ▷ q).cell =
      Path.whiskerRightEval (Paths.pathCellEquiv p.edge p'.edge α.cell) q.edge := by
  have h := (Paths.pathEvaluation B).map₂_whisker_right α q
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Paths.pathEvaluation_map₂] at h
  exact eq_of_heq ((heq_of_eq h).trans (eqToHom_comp_comp_eqToHom_heq' ..))

private theorem mapPaths_map₂_whiskerLeftEval (F : StrictPseudofunctor B C) {a b c : B}
    (p : Path a b) {q q' : Path b c} (θ : q.eval ⟶ q'.eval) :
    F.mapPaths.map₂ (a := { as := a }) (b := { as := c })
        (f := p.comp q) (g := p.comp q') (Path.whiskerLeftEval p θ) =
      eqToHom (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)) ≫
        Path.whiskerLeftEval (F.toPrefunctor.mapPath p)
          (F.mapPaths.map₂ (a := { as := b }) (b := { as := c }) (f := q) (g := q') θ) ≫
        eqToHom (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q')).symm := by
  refine eq_of_heq ?_
  have h := F.mapPaths.map₂_whisker_left (a := { as := a }) (b := { as := b })
    (c := { as := c }) p θ
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
  have h₁ : HEq (F.mapPaths.map₂ (a := { as := a }) (b := { as := c })
        (f := p.comp q) (g := p.comp q') (Path.whiskerLeftEval p θ))
      (Path.whiskerLeftEval (F.toPrefunctor.mapPath p)
        (F.mapPaths.map₂ (a := { as := b }) (b := { as := c }) (f := q) (g := q') θ)) :=
    ((heq_of_eq h).trans (eqToHom_comp_comp_eqToHom_heq'
      (F.mapPaths.map_comp (a := { as := a }) (b := { as := b }) (c := { as := c }) p q) _
      (F.mapPaths.map_comp (a := { as := a }) (b := { as := b }) (c := { as := c })
        p q').symm)).trans HEq.rfl
  exact h₁.trans (eqToHom_comp_comp_eqToHom_heq'
    (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)) _
    (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q').symm)).symm

private theorem mapPaths_map₂_whiskerRightEval (F : StrictPseudofunctor B C) {a b c : B}
    {p p' : Path a b} (θ : p.eval ⟶ p'.eval) (q : Path b c) :
    F.mapPaths.map₂ (a := { as := a }) (b := { as := c })
        (f := p.comp q) (g := p'.comp q) (Path.whiskerRightEval θ q) =
      eqToHom (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)) ≫
        Path.whiskerRightEval
          (F.mapPaths.map₂ (a := { as := a }) (b := { as := b }) (f := p) (g := p') θ)
          (F.toPrefunctor.mapPath q) ≫
        eqToHom (congrArg Path.eval (F.toPrefunctor.mapPath_comp p' q)).symm := by
  refine eq_of_heq ?_
  have h := F.mapPaths.map₂_whisker_right (a := { as := a }) (b := { as := b })
    (c := { as := c }) θ q
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
  have h₁ : HEq (F.mapPaths.map₂ (a := { as := a }) (b := { as := c })
        (f := p.comp q) (g := p'.comp q) (Path.whiskerRightEval θ q))
      (Path.whiskerRightEval
        (F.mapPaths.map₂ (a := { as := a }) (b := { as := b }) (f := p) (g := p') θ)
        (F.toPrefunctor.mapPath q)) :=
    ((heq_of_eq h).trans (eqToHom_comp_comp_eqToHom_heq'
      (F.mapPaths.map_comp (a := { as := a }) (b := { as := b }) (c := { as := c }) p q) _
      (F.mapPaths.map_comp (a := { as := a }) (b := { as := b }) (c := { as := c })
        p' q).symm)).trans HEq.rfl
  exact h₁.trans (eqToHom_comp_comp_eqToHom_heq'
    (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)) _
    (congrArg Path.eval (F.toPrefunctor.mapPath_comp p' q).symm)).symm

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
      conv_lhs => arg 2; rw [pathEvaluation_whiskerLeft]
      conv_rhs =>
        rw [pathEvaluation_map₂_eqToHom_conj, pathEvaluation_whiskerLeft,
          pathCellEquiv_symm_mapPaths]
      exact mapPaths_map₂_whiskerLeftEval F p.edge (Paths.pathCellEquiv q.edge q'.edge α.cell)
    map₂_whisker_right {a b c} {p p'} α q := by
      apply HorizontalGlobular.hom_ext
      apply (Paths.pathCellEquiv _ _).injective
      rw [pathCellEquiv_symm_mapPaths]
      conv_lhs => arg 2; rw [pathEvaluation_whiskerRight]
      conv_rhs =>
        rw [pathEvaluation_map₂_eqToHom_conj, pathEvaluation_whiskerRight,
          pathCellEquiv_symm_mapPaths]
      exact mapPaths_map₂_whiskerRightEval F (Paths.pathCellEquiv p.edge p'.edge α.cell) q.edge }
  generator f := F.map f
  map_singleton _ := rfl
  preserves := {
    map_unit a := F.map_id a
    map_mul f g := F.map_comp f g
    map_unitIso_hom a := by
      exact map_repIso_hom_aux F ((Paths.horizontalRepresentation B).unitIso a).hom
        (Prefunctor.mapPath_nil F.toPrefunctor a) rfl
        (congrArg (@Quiver.Hom.toPath C _ (F.obj a) (F.obj a)) (F.map_id a))
        rfl rfl (heq_of_eq (Paths.horizontalRepresentation_unitIso_hom a)) (F.map_id a)
        ((Paths.horizontalRepresentation C).unitIso (F.obj a)).hom
        (heq_of_eq (Paths.horizontalRepresentation_unitIso_hom (F.obj a))) _ _
    map_mulIso_hom {a b c} f g := by
      exact map_repIso_hom_aux F ((Paths.horizontalRepresentation B).mulIso f g).hom
        rfl rfl
        (congrArg (@Quiver.Hom.toPath C _ (F.obj a) (F.obj c)) (F.map_comp f g))
        rfl rfl (heq_of_eq (Paths.horizontalRepresentation_mulIso_hom f g)) (F.map_comp f g)
        ((Paths.horizontalRepresentation C).mulIso (F.map f) (F.map g)).hom
        (heq_of_eq (Paths.horizontalRepresentation_mulIso_hom (F.map f) (F.map g))) _ _ }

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

private theorem horizontalGlobular_heq_of_pathCellEquiv (B : Type u₁) [Bicategory.{w₁, v₁} B]
    {a b : (Paths.implicitDoubleCategory B).HorizontalBicategory}
    {p₁ p₂ q₁ q₂ : a ⟶ b} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {α : p₁ ⟶ q₁} {β : p₂ ⟶ q₂}
    (h : HEq (Paths.pathCellEquiv p₁.edge q₁.edge α.cell)
      (Paths.pathCellEquiv p₂.edge q₂.edge β.cell)) :
    HEq α β := by
  subst hp hq
  exact heq_of_eq (HorizontalGlobular.hom_ext ((Paths.pathCellEquiv _ _).injective (eq_of_heq h)))

private theorem strictPseudofunctor_map₂_heq_of_eq
    {B C : Type*} [Bicategory B] [Bicategory C]
    {F₁ F₂ : StrictPseudofunctor B C} (hF : F₁ = F₂) {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) :
    HEq (F₁.map₂ θ) (F₂.map₂ θ) := by
  subst hF
  rfl

private theorem pathCellEquiv_heq_of_heq (C : Type u₂) [Bicategory.{w₂, v₂} C] {a b : C}
    {p₁ p₂ q₁ q₂ : Path a b} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {α : (Paths.implicitDoubleCategory C).Cell p₁ q₁
      (@Quiver.Path.nil C (GlobularDouble.emptyQuiver C) a)
      (@Quiver.Path.nil C (GlobularDouble.emptyQuiver C) b)}
    {β : (Paths.implicitDoubleCategory C).Cell p₂ q₂
      (@Quiver.Path.nil C (GlobularDouble.emptyQuiver C) a)
      (@Quiver.Path.nil C (GlobularDouble.emptyQuiver C) b)}
    (h : HEq α β) :
    HEq (Paths.pathCellEquiv p₁ q₁ α) (Paths.pathCellEquiv p₂ q₂ β) := by
  subst hp hq
  cases h
  rfl

private theorem horizontalGlobular_cell_heq {O : Type*} {H V : Category O}
    {D : StrictDoubleCategory O H V} {a b : O}
    {p₁ p₂ q₁ q₂ : D.HorizontalGlobular a b} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {α : p₁ ⟶ q₁} {β : p₂ ⟶ q₂} (h : HEq α β) :
    HEq α.cell β.cell := by
  subst hp hq
  cases h
  rfl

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
      refine horizontalGlobular_heq_of_pathCellEquiv B
        ((HorizontalGlobular.ext (Prefunctor.mapPath_id p.edge)) :
          (StrictPseudofunctor.id B).representedImplicitTwoFunctor.map p =
            (RepresentedImplicitTwoFunctor.id (Paths.horizontalRepresentation B)).map p)
        ((HorizontalGlobular.ext (Prefunctor.mapPath_id q.edge)) :
          (StrictPseudofunctor.id B).representedImplicitTwoFunctor.map q =
            (RepresentedImplicitTwoFunctor.id (Paths.horizontalRepresentation B)).map q) ?_
      rw [pathCellEquiv_representedImplicitTwoFunctor_map₂]
      exact strictPseudofunctor_map₂_heq_of_eq (id_mapPaths (B := B))
        (a := { as := a.obj }) (b := { as := b.obj }) (f := p.edge) (g := q.edge)
        (Paths.pathCellEquiv p.edge q.edge α.cell)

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
      refine horizontalGlobular_heq_of_pathCellEquiv E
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
      exact (heq_of_eq hl).trans ((strictPseudofunctor_map₂_heq_of_eq (comp_mapPaths F G)
        (a := { as := a.obj }) (b := { as := b.obj }) (f := p.edge) (g := q.edge)
        (Paths.pathCellEquiv p.edge q.edge α.cell)).trans (heq_of_eq hr.symm))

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
        (F.representedImplicitTwoFunctor.map₂ α.hom) := by
      rw [ImplicitTwoFunctor.PreservesRepresentation.generatorPseudofunctor_map₂]
      exact eqToHom_comp_comp_eqToHom_heq' ..
    have hcell := pathCellEquiv_heq_of_heq C
      (congrArg HorizontalGlobular.edge
        (HorizontalGlobular.ext (F.representedImplicitTwoFunctor.map_singleton f)).symm)
      (congrArg HorizontalGlobular.edge
        (HorizontalGlobular.ext (F.representedImplicitTwoFunctor.map_singleton g)).symm)
      (horizontalGlobular_cell_heq
        (HorizontalGlobular.ext (F.representedImplicitTwoFunctor.map_singleton f)).symm
        (HorizontalGlobular.ext (F.representedImplicitTwoFunctor.map_singleton g)).symm hgp)
    refine hcell.trans (heq_of_eq ?_)
    exact (pathCellEquiv_representedImplicitTwoFunctor_map₂ F α.hom).trans
      (F.mapPaths_map₂_toPath _)

/-- Strict two-sided inverse strict `2`-functors induce a represented implicit `2`-isomorphism
between the canonical globular path presentations. -/
@[expose]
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
