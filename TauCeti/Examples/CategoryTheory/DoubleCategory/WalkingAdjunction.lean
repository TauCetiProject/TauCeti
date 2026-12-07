/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Implicit
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Top
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Interval
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path
public import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# Worked example of the Schanuel–Street walking adjunction

This file evaluates the universal property and all four simplicial hom-category models of
`TauCeti.WalkingAdjunction` on the concrete adjunction `X ⊕ X ⊣ Y × Y` on `Type u`. The
universal strict 2-functor `extension` into `Cat.{u, u + 1}` recovers the full unit and
counit, exhibits the distinct unit insertions `(f ≫ g) ⟶ (f ≫ g) ≫ (f ≫ g)` from `Δ₊`,
verifies the negative endo-hom evaluations from `Δ₊ᵒᵖ` and `Δ_∂`, and confirms that the
simplex triangle composites `[0] → [1] → [0]` in `Δ_bot` and `Δ_top` realize to identity
natural transformations.

Because the generating quiver of `TauCeti.WalkingAdjunction` has no endomorphisms at `+`
or `-`, it admits no horizontal representation (`not_horizontallyRepresentable`). Using the
empty-vertical implicit presentation `TauCeti.WalkingAdjunction.implicitTwoCategory`,
`implicitExt` nevertheless extends the singleton-path adjunction to a unique
generator-preserving implicit 2-functor into `Paths.implicitDoubleCategory Cat.{u, u + 1}`.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definitions 2.1 and 3.1.

Reuse Joël Riou's conversion of ordinary adjunctions to `Cat` in Mathlib.
-/

public section

namespace TauCeti.Examples.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Opposite Simplicial
open TauCeti.WalkingAdjunction TauCeti.SimplexCategory
open _root_.AugmentedSimplexCategory

universe u

/-! ### Concrete target adjunction `X ⊕ X ⊣ Y × Y` -/

/-- The doubling coproduct endofunctor `X ↦ X ⊕ X` on `Type u`. Its object map is exposed
so unit and counit components compute on concrete types. -/
@[expose]
def doubleSum : Type u ⥤ Type u where
  obj X := X ⊕ X
  map f := ↾(Sum.map f f)
  map_id X := by
    ext x
    cases x <;> rfl
  map_comp f g := by
    ext x
    cases x <;> rfl

@[simp]
theorem doubleSum_obj (X : Type u) : doubleSum.obj X = (X ⊕ X) := (rfl)

@[simp]
theorem doubleSum_map_inl {X Y : Type u} (f : X ⟶ Y) (x : X) :
    doubleSum.map f (Sum.inl x) = Sum.inl (f x) := (rfl)

@[simp]
theorem doubleSum_map_inr {X Y : Type u} (f : X ⟶ Y) (x : X) :
    doubleSum.map f (Sum.inr x) = Sum.inr (f x) := (rfl)

/-- The diagonal product endofunctor `Y ↦ Y × Y` on `Type u`. Its object map is exposed
so unit and counit components compute on concrete types. -/
@[expose]
def diagProd : Type u ⥤ Type u where
  obj Y := Y × Y
  map f := ↾(Prod.map f f)

@[simp]
theorem diagProd_obj (Y : Type u) : diagProd.obj Y = (Y × Y) := (rfl)

@[simp]
theorem diagProd_map_apply {X Y : Type u} (f : X ⟶ Y) (p : X × X) :
    diagProd.map f p = (f p.1, f p.2) := (rfl)

/-- The adjunction `(· ⊕ ·) ⊣ (· × ·)` on `Type u`, with unit `x ↦ (inl x, inr x)` and
counit `Sum.elim fst snd`. -/
def doubleSumAdj : doubleSum.{u} ⊣ diagProd.{u} :=
  Adjunction.mkOfUnitCounit {
    unit := { app X := ↾fun x ↦ (Sum.inl x, Sum.inr x) }
    counit :=
      { app Y := ↾Sum.elim Prod.fst Prod.snd
        naturality _ _ _ := by
          ext p
          cases p <;> rfl }
    left_triangle := by
      ext X x
      cases x <;> rfl
    right_triangle := by
      ext Y p
      rfl }

theorem doubleSumAdj_unit_app_apply (X : Type u) (x : X) :
    doubleSumAdj.unit.app X x = (Sum.inl x, Sum.inr x) := (rfl)

theorem doubleSumAdj_counit_app_inl (Y : Type u) (p : Y × Y) :
    doubleSumAdj.counit.app Y (Sum.inl p) = p.1 := (rfl)

theorem doubleSumAdj_counit_app_inr (Y : Type u) (p : Y × Y) :
    doubleSumAdj.counit.app Y (Sum.inr p) = p.2 := (rfl)

/-! ### Universal strict 2-functor extension into `Cat` -/

/-- The unique strict 2-functor from the walking adjunction sending `f ⊣ g` to
`doubleSum ⊣ diagProd` in `Cat`. Its object map is exposed so interpreted hom-categories
compute directly to `Type u`. -/
@[expose]
noncomputable def extension : StrictPseudofunctor TauCeti.WalkingAdjunction Cat.{u, u + 1} :=
  doubleSumAdj.{u}.toCat.walkingExtension

@[simp]
theorem extension_obj_plus : extension.{u}.obj plus = Cat.of (Type u) := (rfl)

@[simp]
theorem extension_obj_minus : extension.{u}.obj minus = Cat.of (Type u) := (rfl)

@[simp]
theorem extension_map_f : extension.{u}.map f = doubleSum.{u}.toCatHom :=
  doubleSumAdj.{u}.toCat.walkingExtension_map_f

@[simp]
theorem extension_map_g : extension.{u}.map g = diagProd.{u}.toCatHom :=
  doubleSumAdj.{u}.toCat.walkingExtension_map_g

/-- The universal extension sends the generating unit to `x ↦ (Sum.inl x, Sum.inr x)`. -/
@[simp]
theorem extension_map₂_unit_app (X : Type u) :
    (extension.{u}.map₂ unit).toNatTrans.app X =
      (↾fun x : X ↦ (Sum.inl x, Sum.inr x) : X ⟶ (X ⊕ X) × (X ⊕ X)) := by
  dsimp only [extension]
  rw [Bicategory.Adjunction.walkingExtension_map₂_unit]
  -- Evaluate the Cat boundary transports at the concrete `Type u` endpoint categories.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.eqToHom_app]
  apply eq_of_heq
  -- Strip the Cat boundary transports on the left to match `doubleSumAdj.unit.app X`.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

/-- The universal extension sends the generating counit to `Sum.elim Prod.fst Prod.snd`. -/
@[simp]
theorem extension_map₂_counit_app (Y : Type u) :
    (extension.{u}.map₂ counit).toNatTrans.app Y =
      (↾Sum.elim Prod.fst Prod.snd : (Y × Y) ⊕ (Y × Y) ⟶ Y) := by
  dsimp only [extension]
  rw [Bicategory.Adjunction.walkingExtension_map₂_counit]
  -- Evaluate the Cat boundary transports at the concrete `Type u` endpoint categories.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.eqToHom_app]
  apply eq_of_heq
  -- Strip the Cat boundary transports on the left to match `doubleSumAdj.counit.app Y`.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

/-! ### Computing the four simplicial hom-category models on `extension` -/

/-- In the positive endo-hom `Δ₊`, the empty ordinal realizes to the identity functor. -/
theorem extension_map_plusSimplex_star :
    extension.{u}.map (plusSimplex.obj .star) = 𝟙 (Cat.of (Type u)) := by
  rw [plusSimplex_obj_star, extension.map_id]
  rfl

private theorem extension_map₂_app_heq {a b : TauCeti.WalkingAdjunction}
    {p p' q q' : a ⟶ b} (hp : p = p') (hq : q = q') {α : p ⟶ q} {β : p' ⟶ q'}
    (hα : α ≍ β) (X : ↑(extension.{u}.obj a)) :
    (extension.{u}.map₂ α).toNatTrans.app X ≍
      (extension.{u}.map₂ β).toNatTrans.app X := by
  subst hp hq
  cases eq_of_heq hα
  rfl

/-- In `Δ₊`, the augmentation `∅ → [0]` realizes to the unit of `doubleSumAdj`. -/
theorem extension_map₂_plusSimplex_unit_app (X : Type u) :
    (extension.{u}.map₂ (plusSimplex.map
      (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌)))).toNatTrans.app X =
      eqToHom (by rw [plusSimplex_obj_star, extension.map_id]; rfl) ≫
        (↾fun x : X ↦ (Sum.inl x, Sum.inr x) : X ⟶ (X ⊕ X) × (X ⊕ X)) ≫
        eqToHom (by
          erw [plusSimplex_obj_of, Quiver.Path.loopPow_one, extension.map_comp,
            extension_map_f, extension_map_g]; rfl) := by
  have hSimp : plusSimplex.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌)) ≍
      unit := by
    rw [plusSimplex_map_unit]
    simp only [id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have hp : plusSimplex.obj .star = 𝟙 plus := plusSimplex_obj_star
  have hq : plusSimplex.obj (WithInitial.incl.obj ⦋0⦌) = f ≫ g := by
    erw [plusSimplex_obj_of, Quiver.Path.loopPow_one]
  apply eq_of_heq
  refine (extension_map₂_app_heq hp hq hSimp X).trans ?_
  rw [extension_map₂_unit_app]
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

/-- In `Δ₊`, `unit ▷ (f ≫ g)` acts on `(X ⊕ X) × (X ⊕ X)` by applying the unit on each
summand of both coordinates. -/
theorem extension_map₂_unit_whiskerRight_app (X : Type u) :
    (extension.{u}.map₂ (unit ▷ (f ≫ g))).toNatTrans.app X =
      (↾fun p : (X ⊕ X) × (X ⊕ X) ↦
        (Sum.map (fun x ↦ (Sum.inl x, Sum.inr x)) (fun x ↦ (Sum.inl x, Sum.inr x)) p.1,
          Sum.map (fun x ↦ (Sum.inl x, Sum.inr x)) (fun x ↦ (Sum.inl x, Sum.inr x)) p.2) :
        (X ⊕ X) × (X ⊕ X) ⟶
          ((X ⊕ X) × (X ⊕ X) ⊕ (X ⊕ X) × (X ⊕ X)) ×
            ((X ⊕ X) × (X ⊕ X) ⊕ (X ⊕ X) × (X ⊕ X))) := by
  simp only [Pseudofunctor.map₂_whisker_right, StrictPseudofunctor.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv]
  -- Evaluate Cat transports and right whiskering at `X`.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.eqToHom_app,
    Cat.whiskerRight_app, extension_map₂_unit_app]
  apply eq_of_heq
  -- Strip outer Cat boundary transports before computing `diagProd ∘ doubleSum` on the unit.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have map_heq {F₁ F₂ : Cat.of (Type u) ⟶ Cat.of (Type u)} (hF : F₁ = F₂)
      {α : X ⟶ F₁.toFunctor.obj X} {β : X ⟶ F₂.toFunctor.obj X} (hα : α ≍ β) :
      F₁.toFunctor.map α ≍ F₂.toFunctor.map β := by
    subst hF
    cases eq_of_heq hα
    rfl
  have hfg : extension.{u}.map (f ≫ g) = (doubleSum.{u} ⋙ diagProd.{u}).toCatHom := by
    rw [extension.map_comp, extension_map_f, extension_map_g]
    rfl
  refine (map_heq hfg HEq.rfl).trans (heq_of_eq ?_)
  -- Unfold `(doubleSum ⋙ diagProd).toCatHom` to a `TypeCat.Hom` equality.
  change (↾fun p : (X ⊕ X) × (X ⊕ X) ↦
    (Sum.map (fun x ↦ (Sum.inl x, Sum.inr x)) (fun x ↦ (Sum.inl x, Sum.inr x)) p.1,
      Sum.map (fun x ↦ (Sum.inl x, Sum.inr x)) (fun x ↦ (Sum.inl x, Sum.inr x)) p.2) :
      (X ⊕ X) × (X ⊕ X) ⟶ _) = _
  apply TypeCat.Hom.ext
  apply TypeCat.Fun.ext
  funext p
  cases p.1 <;> cases p.2 <;> rfl

/-- In `Δ₊`, `(f ≫ g) ◁ unit` acts on `p : (X ⊕ X) × (X ⊕ X)` as `(Sum.inl p, Sum.inr p)`. -/
theorem extension_map₂_whiskerLeft_unit_app (X : Type u) :
    (extension.{u}.map₂ ((f ≫ g) ◁ unit)).toNatTrans.app X =
      (↾fun p : (X ⊕ X) × (X ⊕ X) ↦ (Sum.inl p, Sum.inr p) :
        (X ⊕ X) × (X ⊕ X) ⟶
          ((X ⊕ X) × (X ⊕ X) ⊕ (X ⊕ X) × (X ⊕ X)) ×
            ((X ⊕ X) × (X ⊕ X) ⊕ (X ⊕ X) × (X ⊕ X))) := by
  simp only [Pseudofunctor.map₂_whisker_left, StrictPseudofunctor.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv]
  -- Evaluate Cat transports and left whiskering at `X`.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.eqToHom_app,
    Cat.whiskerLeft_app, extension_map₂_unit_app]
  apply eq_of_heq
  -- Strip the Cat path-coherence transports around the `unit` component.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

/-- The two unit insertions `[0] → [1]` in `Δ₊` remain distinct under `extension`. -/
theorem extension_map₂_unit_whiskerRight_ne_whiskerLeft_unit :
    extension.{u}.map₂ (unit ▷ (f ≫ g)) ≠
      eqToHom (by rw [Strict.id_comp, Strict.comp_id]) ≫
        extension.{u}.map₂ ((f ≫ g) ◁ unit) := by
  intro h
  have hApp := congrArg (fun α ↦ α.toNatTrans.app PUnit.{u + 1}) h
  rw [extension_map₂_unit_whiskerRight_app] at hApp
  erw [Cat.Hom₂.comp_app, Cat.eqToHom_app, extension_map₂_whiskerLeft_unit_app] at hApp
  have hEq : (↾fun p : (PUnit.{u + 1} ⊕ PUnit.{u + 1}) × (PUnit.{u + 1} ⊕ PUnit.{u + 1}) ↦
        (Sum.map (fun x ↦ (Sum.inl x, Sum.inr x)) (fun x ↦ (Sum.inl x, Sum.inr x)) p.1,
          Sum.map (fun x ↦ (Sum.inl x, Sum.inr x)) (fun x ↦ (Sum.inl x, Sum.inr x)) p.2)) =
      (↾fun p : (PUnit.{u + 1} ⊕ PUnit.{u + 1}) × (PUnit.{u + 1} ⊕ PUnit.{u + 1}) ↦
        (Sum.inl p, Sum.inr p)) :=
    eq_of_heq ((heq_of_eq hApp).trans (eqToHom_comp_heq _ _))
  have h2 := congrArg
    (fun (φ : ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) × (PUnit.{u + 1} ⊕ PUnit.{u + 1})) ⟶
      ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) × (PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕
        (PUnit.{u + 1} ⊕ PUnit.{u + 1}) × (PUnit.{u + 1} ⊕ PUnit.{u + 1})) ×
      ((PUnit.{u + 1} ⊕ PUnit.{u + 1}) × (PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕
        (PUnit.{u + 1} ⊕ PUnit.{u + 1}) × (PUnit.{u + 1} ⊕ PUnit.{u + 1}))) ↦
      (φ (Sum.inl PUnit.unit, Sum.inl PUnit.unit)).2) hEq
  simp at h2

/-- In the negative endo-hom `Δ₊ᵒᵖ`, the opposite empty ordinal realizes to `𝟙`. -/
theorem extension_map_minusSimplex_star :
    extension.{u}.map (minusSimplex.obj (op .star)) = 𝟙 (Cat.of (Type u)) := by
  rw [minusSimplex_obj_star, extension.map_id]
  rfl

/-- In the interval model `Δ_∂`, the one-vertex ordinal `[0]` realizes to `𝟙`. -/
theorem extension_map_intervalSimplex_zero :
    extension.{u}.map (intervalSimplex.obj (EndpointPreserving.mk 0)) = 𝟙 (Cat.of (Type u)) := by
  rw [intervalSimplex_obj_zero, extension.map_id]
  rfl

/-- In `Δ₊ᵒᵖ`, the opposite augmentation `([0] → ∅)ᵒᵖ` realizes to `doubleSumAdj.counit`. -/
theorem extension_map₂_minusSimplex_counit_app (Y : Type u) :
    (extension.{u}.map₂ (minusSimplex.map
      (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌)).op)).toNatTrans.app Y =
      eqToHom (by
        erw [minusSimplex_obj_of, Quiver.Path.loopPow_one, extension.map_comp,
          extension_map_g, extension_map_f]; rfl) ≫
        (↾Sum.elim Prod.fst Prod.snd : (Y × Y) ⊕ (Y × Y) ⟶ Y) ≫
        eqToHom (by rw [minusSimplex_obj_star, extension.map_id]; rfl) := by
  rw [minusSimplex_map_counit]
  simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom]
  -- Evaluate Cat transports at `Y`.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.eqToHom_app,
    extension_map₂_counit_app]
  apply eq_of_heq
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

/-- In `Δ_∂`, the unique map `[1] → [0]` realizes to `doubleSumAdj.counit`. -/
theorem extension_map₂_intervalSimplex_toZero_app (Y : Type u) :
    (extension.{u}.map₂ (intervalSimplex.map
      (EndpointPreserving.toZero (EndpointPreserving.mk 1)))).toNatTrans.app Y =
      eqToHom (by
        rw [intervalSimplex_obj_mk, Quiver.Path.loopPow_one, extension.map_comp,
          extension_map_g, extension_map_f]; rfl) ≫
        (↾Sum.elim Prod.fst Prod.snd : (Y × Y) ⊕ (Y × Y) ⟶ Y) ≫
        eqToHom (by rw [intervalSimplex_obj_zero, extension.map_id]; rfl) := by
  rw [intervalSimplex_map_counit]
  simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom]
  -- Evaluate Cat transports at `Y`.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.eqToHom_app,
    extension_map₂_counit_app]
  apply eq_of_heq
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

/-- In `Δ_bot`, the one-vertex ordinal `[0]` realizes to `doubleSum`. -/
theorem extension_map_botSimplex_zero :
    extension.{u}.map (botSimplex.obj (BotPreserving.mk 0)) = doubleSum.{u}.toCatHom := by
  rw [botSimplex_obj_zero, extension_map_f]

/-- In `Δ_bot`, the simplicial triangle composite `[0] → [1] → [0]` realizes under `extension`
to the identity natural transformation on `doubleSum`. -/
theorem extension_map₂_botSimplex_δ_comp_σ :
    extension.{u}.map₂ (botSimplex.map (BotPreserving.δ (0 : Fin 1))) ≫
        extension.{u}.map₂ (botSimplex.map (BotPreserving.σ (0 : Fin 1))) =
      𝟙 (extension.{u}.map (botSimplex.obj (BotPreserving.mk 0))) := by
  rw [← extension.map₂_comp, ← botSimplex.map_comp, BotPreserving.δ_comp_σ 0, botSimplex.map_id,
    extension.map₂_id]

/-- In `Δ_top`, the one-vertex ordinal `[0]` realizes to `diagProd`. -/
theorem extension_map_topSimplex_zero :
    extension.{u}.map (topSimplex.obj (TopPreserving.mk 0)) = diagProd.{u}.toCatHom := by
  rw [topSimplex_obj_zero, extension_map_g]

/-- In `Δ_top`, the simplicial triangle composite `[0] → [1] → [0]` realizes under `extension`
to the identity natural transformation on `diagProd`. -/
theorem extension_map₂_topSimplex_δ_comp_σ :
    extension.{u}.map₂ (topSimplex.map (TopPreserving.δ (0 : Fin 1))) ≫
        extension.{u}.map₂ (topSimplex.map (TopPreserving.σ (0 : Fin 1))) =
      𝟙 (extension.{u}.map (topSimplex.obj (TopPreserving.mk 0))) := by
  rw [← extension.map₂_comp, ← topSimplex.map_comp, TopPreserving.δ_comp_σ 0, topSimplex.map_id,
    extension.map₂_id]

/-! ### One-directional implicit 2-category extension without a representation -/

/-- The singleton-path adjunction `doubleSum ⊣ diagProd` inside the empty-vertical implicit
double presentation of `Cat.{u, u + 1}`. -/
@[expose]
noncomputable def pathAdjunction :
    CategoryTheory.Bicategory.Adjunction
      (B := (TauCeti.Bicategory.Paths.implicitDoubleCategory Cat.{u, u + 1}).HorizontalBicategory)
      (a := ⟨Cat.of (Type u)⟩) (b := ⟨Cat.of (Type u)⟩)
      (StrictDoubleCategory.HorizontalGlobular.mk doubleSum.{u}.toCatHom.toPath)
      (StrictDoubleCategory.HorizontalGlobular.mk diagProd.{u}.toCatHom.toPath) :=
  (TauCeti.Bicategory.Paths.pathEvaluation Cat.{u, u + 1}).toPseudofunctor.liftAdjunction
    (fun a b ↦
      { preimage := fun {X Y} α ↦
          ⟨(TauCeti.Bicategory.Paths.pathCellEquiv X.edge Y.edge).symm α⟩
        map_preimage := fun {X Y} α ↦ by
          dsimp only [PrelaxFunctor.mapFunctor]
          rw [TauCeti.Bicategory.Paths.pathEvaluation_map₂]
          erw [Equiv.apply_symm_apply]
        preimage_map := fun α ↦ StrictDoubleCategory.HorizontalGlobular.hom_ext
          ((TauCeti.Bicategory.Paths.pathCellEquiv _ _).symm_apply_apply α.cell) })
    doubleSumAdj.{u}.toCat.toPaths

/-- Although `TauCeti.WalkingAdjunction.implicitTwoCategory` admits no horizontal
representation (`WalkingAdjunctionQuiver.not_horizontallyRepresentable`), the universal
generator-preserving implicit 2-functor `implicitExt` still extends `pathAdjunction`. -/
@[expose]
noncomputable def implicitExt :
    ImplicitTwoFunctor TauCeti.WalkingAdjunction.implicitTwoCategory
      (TauCeti.Bicategory.Paths.implicitDoubleCategory Cat.{u, u + 1}) :=
  TauCeti.WalkingAdjunction.implicitExtension
    (TauCeti.Bicategory.Paths.implicitDoubleCategory Cat.{u, u + 1})
    doubleSum.{u}.toCatHom diagProd.{u}.toCatHom pathAdjunction.{u}

@[simp]
theorem implicitExt_generator_f :
    implicitExt.{u}.generator WalkingAdjunctionQuiver.Arrow.f = doubleSum.{u}.toCatHom := (rfl)

@[simp]
theorem implicitExt_generator_g :
    implicitExt.{u}.generator WalkingAdjunctionQuiver.Arrow.g = diagProd.{u}.toCatHom := (rfl)

private theorem pathCellEquiv_map₂_app_heq
    {F G : StrictPseudofunctor TauCeti.WalkingAdjunction
      (TauCeti.Bicategory.Paths.implicitDoubleCategory Cat.{u, u + 1}).HorizontalBicategory}
    (h : F = G) {a b : TauCeti.WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q)
    (X : ↑(F.obj a).obj) (Y : ↑(G.obj a).obj) (hXY : X ≍ Y) :
    (TauCeti.Bicategory.Paths.pathCellEquiv _ _ (F.map₂ α).cell).toNatTrans.app X ≍
      (TauCeti.Bicategory.Paths.pathCellEquiv _ _ (G.map₂ α).cell).toNatTrans.app Y := by
  subst h
  cases eq_of_heq hXY
  rfl

/-- Evaluating the implicit extension on the generating unit recovers
`x ↦ (Sum.inl x, Sum.inr x)`. -/
theorem implicitExt_map₂_unit_app (X : Type u) :
    (TauCeti.Bicategory.Paths.pathCellEquiv _ _
      (((StrictDoubleCategory.GlobularDouble.inclusion TauCeti.WalkingAdjunction).comp
        implicitExt.{u}.toStrictPseudofunctor).map₂ unit).cell).toNatTrans.app X ≍
      (↾fun x : X ↦ (Sum.inl x, Sum.inr x) : X ⟶ (X ⊕ X) × (X ⊕ X)) := by
  have hExt : ((StrictDoubleCategory.GlobularDouble.inclusion TauCeti.WalkingAdjunction).comp
        implicitExt.{u}.toStrictPseudofunctor) = pathAdjunction.{u}.walkingExtension :=
    inclusion_comp_implicitExtension _ _ _ _
  have hWalk : (TauCeti.Bicategory.Paths.pathEvaluation Cat.{u, u + 1}).map₂
      (pathAdjunction.{u}.walkingExtension.map₂ unit) ≍ doubleSumAdj.{u}.toCat.unit := by
    rw [Bicategory.Adjunction.walkingExtension_map₂_unit]
    -- Unfold the unexposed `GlobularDouble.doubleCategory` instance to distribute `map₂`.
    erw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom,
      PrelaxFunctor.map₂_eqToHom]
    dsimp only [pathAdjunction]
    erw [Pseudofunctor.map₂_liftAdjunction_unit]
    simp only [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom,
      CategoryTheory.Bicategory.Adjunction.toPaths_unit]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  refine (pathCellEquiv_map₂_app_heq hExt unit X X HEq.rfl).trans ?_
  have hCell : (TauCeti.Bicategory.Paths.pathCellEquiv _ _
      (pathAdjunction.{u}.walkingExtension.map₂ unit).cell).toNatTrans.app X ≍
      doubleSumAdj.{u}.toCat.unit.toNatTrans.app X := by
    have hP : TauCeti.Bicategory.Paths.pathCellEquiv _ _
        (pathAdjunction.{u}.walkingExtension.map₂ unit).cell =
        (TauCeti.Bicategory.Paths.pathEvaluation Cat.{u, u + 1}).map₂
          (pathAdjunction.{u}.walkingExtension.map₂ unit) := rfl
    rw [hP]
    clear hP hExt
    generalize ((TauCeti.Bicategory.Paths.pathEvaluation Cat.{u, u + 1}).map₂
      (pathAdjunction.{u}.walkingExtension.map₂ unit)) = u at hWalk ⊢
    cases eq_of_heq hWalk
    rfl
  exact hCell

/-- Evaluating the implicit extension on the generating counit recovers
`Sum.elim Prod.fst Prod.snd`. -/
theorem implicitExt_map₂_counit_app (Y : Type u) :
    (TauCeti.Bicategory.Paths.pathCellEquiv _ _
      (((StrictDoubleCategory.GlobularDouble.inclusion TauCeti.WalkingAdjunction).comp
        implicitExt.{u}.toStrictPseudofunctor).map₂ counit).cell).toNatTrans.app Y ≍
      (↾Sum.elim Prod.fst Prod.snd : (Y × Y) ⊕ (Y × Y) ⟶ Y) := by
  have hExt : ((StrictDoubleCategory.GlobularDouble.inclusion TauCeti.WalkingAdjunction).comp
        implicitExt.{u}.toStrictPseudofunctor) = pathAdjunction.{u}.walkingExtension :=
    inclusion_comp_implicitExtension _ _ _ _
  have hWalk : (TauCeti.Bicategory.Paths.pathEvaluation Cat.{u, u + 1}).map₂
      (pathAdjunction.{u}.walkingExtension.map₂ counit) ≍ doubleSumAdj.{u}.toCat.counit := by
    rw [Bicategory.Adjunction.walkingExtension_map₂_counit]
    -- Unfold the unexposed `GlobularDouble.doubleCategory` instance to distribute `map₂`.
    erw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom,
      PrelaxFunctor.map₂_eqToHom]
    dsimp only [pathAdjunction]
    erw [Pseudofunctor.map₂_liftAdjunction_counit]
    simp only [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.inv,
      CategoryTheory.Bicategory.Adjunction.toPaths_counit]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  refine (pathCellEquiv_map₂_app_heq hExt counit Y Y HEq.rfl).trans ?_
  have hCell : (TauCeti.Bicategory.Paths.pathCellEquiv _ _
      (pathAdjunction.{u}.walkingExtension.map₂ counit).cell).toNatTrans.app Y ≍
      doubleSumAdj.{u}.toCat.counit.toNatTrans.app Y := by
    have hP : TauCeti.Bicategory.Paths.pathCellEquiv _ _
        (pathAdjunction.{u}.walkingExtension.map₂ counit).cell =
        (TauCeti.Bicategory.Paths.pathEvaluation Cat.{u, u + 1}).map₂
          (pathAdjunction.{u}.walkingExtension.map₂ counit) := rfl
    rw [hP]
    clear hP hExt
    generalize ((TauCeti.Bicategory.Paths.pathEvaluation Cat.{u, u + 1}).map₂
      (pathAdjunction.{u}.walkingExtension.map₂ counit)) = v at hWalk ⊢
    cases eq_of_heq hWalk
    rfl
  exact hCell

/-- Any generator-preserving implicit 2-functor from `implicitTwoCategory` sending `f, g` and
the generating adjunction to `pathAdjunction` equals `implicitExt`. -/
theorem implicitExt_unique
    (K : ImplicitTwoFunctor TauCeti.WalkingAdjunction.implicitTwoCategory
      (TauCeti.Bicategory.Paths.implicitDoubleCategory Cat.{u, u + 1}))
    (hplus : K.obj ⟨plus⟩ = ⟨Cat.of (Type u)⟩)
    (hminus : K.obj ⟨minus⟩ = ⟨Cat.of (Type u)⟩)
    (hf : HEq (K.map (⟨f⟩ : (⟨plus⟩ :
        TauCeti.WalkingAdjunction.implicitTwoCategory.HorizontalBicategory) ⟶ ⟨minus⟩))
      (⟨doubleSum.{u}.toCatHom.toPath⟩ :
        (⟨Cat.of (Type u)⟩ : (TauCeti.Bicategory.Paths.implicitDoubleCategory
          Cat.{u, u + 1}).HorizontalBicategory) ⟶ ⟨Cat.of (Type u)⟩))
    (hg : HEq (K.map (⟨g⟩ : (⟨minus⟩ :
        TauCeti.WalkingAdjunction.implicitTwoCategory.HorizontalBicategory) ⟶ ⟨plus⟩))
      (⟨diagProd.{u}.toCatHom.toPath⟩ :
        (⟨Cat.of (Type u)⟩ : (TauCeti.Bicategory.Paths.implicitDoubleCategory
          Cat.{u, u + 1}).HorizontalBicategory) ⟶ ⟨Cat.of (Type u)⟩))
    (hA : HEq (((StrictDoubleCategory.GlobularDouble.inclusion
        TauCeti.WalkingAdjunction).comp K.toStrictPseudofunctor).mapAdjunction
        adjunction) pathAdjunction.{u}) :
    K = implicitExt.{u} :=
  TauCeti.WalkingAdjunction.implicitExtension_unique
    (TauCeti.Bicategory.Paths.implicitDoubleCategory Cat.{u, u + 1})
    doubleSum.{u}.toCatHom diagProd.{u}.toCatHom pathAdjunction.{u}
    K hplus hminus hf hg hA

end TauCeti.Examples.WalkingAdjunction
