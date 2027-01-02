/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Bimodule.Functor
import TauCeti.CategoryTheory.Monoidal.Action.Coherence

/-!
# Unit evaluation for the centre of a bimodule category

Let a monoidal category `C` act on a category `M` on both sides, with a bimodule action
`TauCeti.BimoduleAction C C M`. The centre of `M` (`TauCeti.BimoduleCenter C M`) has central
structures in the ENO orientation: the comparison at `c` goes from `c ⊙ₗ m` to `m ⊙ᵣ c`
(`TauCeti.BimoduleHalfBraiding`). It is natural in `c` and compatible with the tensor product
through the middle associativity constraint; compatibility with the unit follows
(`TauCeti.BimoduleHalfBraiding.unitality`).

`TauCeti.BimoduleCenter.unitEvaluationEquivalence` identifies these central objects with the
bimodule functors from the regular bimodule (`TauCeti.BimoduleFunctor C M`):

* a central object `Z` gives the functor `c ↦ c ⊙ₗ Z`, whose left lineators are the action
  associators and whose right lineators move `Z` past the new actor with the central structure
  (`TauCeti.BimoduleCenter.toBimoduleFunctor`);
* a bimodule functor `F` gives its value at the unit, with central structure built from the left
  and right lineators at the unit (`TauCeti.BimoduleFunctor.unitEvaluation`).

No rigidity, finiteness or semisimplicity is assumed.

This generalizes the regular-bimodule development `TauCeti.BimoduleFunctor.centerEquivalence`,
which identifies the Drinfeld centre with the bimodule endofunctors of the regular bimodule. Here
the target is an arbitrary bimodule category, and the half-braidings have the reversed
orientation `c ⊙ₗ m ≅ m ⊙ᵣ c`, rather than Mathlib's `X ⊗ U ≅ U ⊗ X`.

## References

* P. Etingof, D. Nikshych and V. Ostrik, *Fusion categories and homotopy theory*,
  Quantum Topology 1 (2010), Definition 2.13, printed p.219.

The cited discussion assumes a fusion category. The constructions here use only
the monoidal category and the coherent actions; they do not assert the
semisimplicity conclusion of Remark 2.14.

AI assistance: aided by Muse Spark and Codex; Claude also assisted.
-/

public section

universe v₁ v₂ u₁ u₂

namespace TauCeti

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleAction C C M]

/-- A central structure on an object of a bimodule category, in the ENO orientation. -/
structure BimoduleHalfBraiding (m : M) where
  /-- The comparison moving an actor from the left of `m` to its right. -/
  β (c : C) : c ⊙ₗ m ≅ m ⊙ᵣ c
  /-- Naturality in the actor. -/
  naturality {c c' : C} (f : c ⟶ c') :
    f ⊵ₗ m ≫ (β c').hom = (β c).hom ≫ m ⊴ᵣ f
  /-- The multiplication diagram, moving the second actor first. -/
  multiplication (c d : C) :
    (β (c ⊗ d)).hom = (αₗ c d m).hom ≫ c ⊴ₗ (β d).hom ≫
      (BimoduleAction.χ c m d).inv ≫ (β c).hom ⊵ᵣ d ≫ (αᵣ m c d).inv

attribute [reassoc] BimoduleHalfBraiding.naturality BimoduleHalfBraiding.multiplication

/-- A central structure at the unit is the composite of the unitors. This follows from the
multiplication diagram at `(𝟙_ C, 𝟙_ C)` and naturality at the unitor `𝟙_ C ⊗ 𝟙_ C ≅ 𝟙_ C`. -/
@[reassoc]
theorem BimoduleHalfBraiding.unitality {m : M} (b : BimoduleHalfBraiding (C := C) m) :
    (b.β (𝟙_ C)).hom ≫ (ρᵣ m).hom = (λₗ m).hom := by
  have h := b.naturality (λ_ (𝟙_ C)).hom
  rw [b.multiplication, MonoidalLeftAction.leftUnitor_actionHom,
    MonoidalRightAction.actionHom_leftUnitor] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi,
    MonoidalLeftAction.actionUnitIso_hom_naturality] at h
  rw [← BimoduleAction.inv_comp_unitLeft, ← MonoidalRightAction.comp_actionHomLeft] at h
  rw [← cancel_epi (ρᵣ[C] (𝟙_ C ⊙ₗ m)).hom, MonoidalRightAction.actionUnitIso_hom_naturality,
    MonoidalRightAction.actionUnitIso_hom_naturality, ← (cancel_epi _).1 h]

variable (C M) in
/-- The central objects of a bimodule category. -/
structure BimoduleCenter where
  /-- The underlying object of the module category. -/
  obj : M
  /-- Its central structure. -/
  halfBraiding : BimoduleHalfBraiding (C := C) obj

namespace BimoduleCenter

/-- A morphism of central objects is a module morphism commuting with the comparisons. -/
@[ext]
structure Hom (X Y : BimoduleCenter C M) where
  /-- The underlying module morphism. -/
  hom : X.obj ⟶ Y.obj
  /-- Compatibility with the central structures. -/
  comm (c : C) :
    c ⊴ₗ hom ≫ (Y.halfBraiding.β c).hom =
      (X.halfBraiding.β c).hom ≫ hom ⊵ᵣ c

attribute [reassoc] Hom.comm

/-- Central objects form a category with the module category's composition. -/
instance category : Category (BimoduleCenter C M) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun c ↦ by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun c ↦ by
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [g.comm, f.comm_assoc]
    simp only [MonoidalRightAction.comp_actionHomLeft]⟩

/-- Central morphisms are determined by their underlying module morphisms. -/
@[ext]
theorem hom_ext {X Y : BimoduleCenter C M} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] theorem id_hom (X : BimoduleCenter C M) : Hom.hom (𝟙 X) = 𝟙 X.obj := rfl

@[simp] theorem comp_hom {X Y Z : BimoduleCenter C M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- An underlying isomorphism respecting the central comparisons is a central isomorphism. -/
def isoMk {X Y : BimoduleCenter C M} (e : X.obj ≅ Y.obj)
    (h : ∀ c : C, c ⊴ₗ e.hom ≫ (Y.halfBraiding.β c).hom =
      (X.halfBraiding.β c).hom ≫ e.hom ⊵ᵣ c) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun c ↦ by
    rw [← cancel_epi (c ⊴ₗ e.hom)]
    simp only [MonoidalLeftAction.actionHomRight_hom_inv_assoc]
    rw [reassoc_of% (h c)]
    simp only [MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]⟩
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

/-- The forward map of `BimoduleCenter.isoMk e h` is `e.hom`. -/
@[simp]
theorem isoMk_hom_hom {X Y : BimoduleCenter C M} (e : X.obj ≅ Y.obj)
    (h : ∀ c : C, c ⊴ₗ e.hom ≫ (Y.halfBraiding.β c).hom =
      (X.halfBraiding.β c).hom ≫ e.hom ⊵ᵣ c) :
    (isoMk e h).hom.hom = e.hom := (rfl)

/-- The inverse map of `BimoduleCenter.isoMk e h` is `e.inv`. -/
@[simp]
theorem isoMk_inv_hom {X Y : BimoduleCenter C M} (e : X.obj ≅ Y.obj)
    (h : ∀ c : C, c ⊴ₗ e.hom ≫ (Y.halfBraiding.β c).hom =
      (X.halfBraiding.β c).hom ≫ e.hom ⊵ᵣ c) :
    (isoMk e h).inv.hom = e.inv := (rfl)

variable (Z : BimoduleCenter C M)

/-- The right oplax comparison for the functor sending `c` to `c ⊙ₗ Z.obj`. -/
def actionRightComparison (c d : C) :
    (c ⊗ d) ⊙ₗ Z.obj ≅ (c ⊙ₗ Z.obj) ⊙ᵣ d :=
  αₗ c d Z.obj ≪≫ (MonoidalLeftAction.actionLeft M c).mapIso (Z.halfBraiding.β d) ≪≫
    (BimoduleAction.χ c Z.obj d).symm

/-- The right oplax comparison has the prescribed associator, central and mixed components. -/
theorem actionRightComparison_hom (c d : C) :
    (Z.actionRightComparison c d).hom = (αₗ c d Z.obj).hom ≫
      c ⊴ₗ (Z.halfBraiding.β d).hom ≫ (BimoduleAction.χ c Z.obj d).inv := (rfl)

/-- The inverse comparison first commutes the native actions, then moves the actor back. -/
theorem actionRightComparison_inv (c d : C) :
    (Z.actionRightComparison c d).inv = (BimoduleAction.χ c Z.obj d).hom ≫
      c ⊴ₗ (Z.halfBraiding.β d).inv ≫ (αₗ c d Z.obj).inv := by
  refine Iso.inv_ext ?_
  rw [actionRightComparison_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.actionHomRight_hom_inv_assoc, Iso.hom_inv_id]

/-- The right oplax comparison is natural in the right actor. -/
@[reassoc]
theorem actionRightComparison_naturality_right (c : C) {d d' : C} (g : d ⟶ d') :
    (c ◁ g) ⊵ₗ Z.obj ≫ (Z.actionRightComparison c d').hom =
      (Z.actionRightComparison c d).hom ≫ (c ⊙ₗ Z.obj) ⊴ᵣ g := by
  rw [actionRightComparison_hom, actionRightComparison_hom,
    MonoidalLeftAction.whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc]
  rw [Z.halfBraiding.naturality]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [BimoduleAction.naturalityRight_inv]

/-- The right oplax comparison is natural in the left actor. -/
@[reassoc]
theorem actionRightComparison_naturality_left {c c' : C} (f : c ⟶ c') (d : C) :
    (f ▷ d) ⊵ₗ Z.obj ≫ (Z.actionRightComparison c' d).hom =
      (Z.actionRightComparison c d).hom ≫ (f ⊵ₗ Z.obj) ⊵ᵣ d := by
  rw [actionRightComparison_hom, actionRightComparison_hom,
    MonoidalLeftAction.whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalLeftAction.action_exchange_assoc, BimoduleAction.naturalityLeft_inv]

/-- The right oplax comparison satisfies tensor coherence for the two native actions. -/
@[reassoc]
theorem actionRightComparison_associativity (c d e : C) :
    (Z.actionRightComparison c (d ⊗ e)).hom ≫ (αᵣ (c ⊙ₗ Z.obj) d e).hom =
      (α_ c d e).inv ⊵ₗ Z.obj ≫ (Z.actionRightComparison (c ⊗ d) e).hom ≫
        (Z.actionRightComparison c d).hom ⊵ᵣ e := by
  have hA : (αₗ c (d ⊗ e) Z.obj).hom ≫ c ⊴ₗ (αₗ d e Z.obj).hom =
      (α_ c d e).inv ⊵ₗ Z.obj ≫ (αₗ (c ⊗ d) e Z.obj).hom ≫
        (αₗ c d (e ⊙ₗ Z.obj)).hom := by
    rw [← cancel_epi (αₗ c (d ⊗ e) Z.obj).inv]
    simp only [Iso.inv_hom_id_assoc]
    rw [MonoidalLeftAction.associator_actionHom_inv_hom_assoc]
    simp only [Iso.inv_hom_id, Category.comp_id]
  have hN : (αₗ c d (e ⊙ₗ Z.obj)).hom ≫ c ⊴ₗ d ⊴ₗ (Z.halfBraiding.β e).hom =
      (c ⊗ d) ⊴ₗ (Z.halfBraiding.β e).hom ≫ (αₗ c d (Z.obj ⊙ᵣ e)).hom := by
    simp
  rw [actionRightComparison_hom, actionRightComparison_hom, actionRightComparison_hom,
    Z.halfBraiding.multiplication]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [BimoduleAction.pentagonRight_inv]
  simp only [MonoidalLeftAction.actionHomRight_inv_hom_assoc]
  rw [BimoduleAction.naturalityModule_inv_assoc]
  rw [reassoc_of% hA, reassoc_of% hN, BimoduleAction.pentagonLeft_inv_assoc]
  simp only [MonoidalRightAction.comp_actionHomLeft]

/-- The right oplax comparison intertwines the two unitors. -/
@[reassoc]
theorem actionRightComparison_unitality (c : C) :
    (Z.actionRightComparison c (𝟙_ C)).hom ≫ (ρᵣ (c ⊙ₗ Z.obj)).hom =
      (ρ_ c).hom ⊵ₗ Z.obj := by
  rw [actionRightComparison_hom, Category.assoc, Category.assoc,
    BimoduleAction.inv_comp_unitRight, ← MonoidalLeftAction.actionHomRight_comp,
    Z.halfBraiding.unitality, ← MonoidalLeftAction.rightUnitor_actionHom]

/-- The functor `c ↦ c ⊙ₗ Z.obj` is right oplax-linear, with oplax lineators the comparisons
`actionRightComparison`. -/
@[instance_reducible]
def actionRightOplax : (MonoidalLeftAction.actionRight C Z.obj).OplaxRightLinear C where
  δᵣ c d := (Z.actionRightComparison c d).hom
  δᵣ_naturality_right c _ _ g := Z.actionRightComparison_naturality_right c g
  δᵣ_naturality_left f d := Z.actionRightComparison_naturality_left f d
  δᵣ_associativity c d e := Z.actionRightComparison_associativity c d e
  δᵣ_unitality_inv c := by
    -- The functor `actionRight C Z.obj` sends `c` to `c ⊙ₗ Z.obj` and `f` to `f ⊵ₗ Z.obj`.
    -- Rewriting the map alone leaves a goal that is not type-correct at instance transparency,
    -- so the goal is restated in terms of the action.
    change (ρᵣ (c ⊙ₗ Z.obj)).inv = (ρ_ c).inv ⊵ₗ Z.obj ≫
      (Z.actionRightComparison c (𝟙_ C)).hom
    rw [← cancel_mono (ρᵣ (c ⊙ₗ Z.obj)).hom, Iso.inv_hom_id, Category.assoc,
      actionRightComparison_unitality, MonoidalLeftAction.inv_hom_actionHomLeft]

/-- The oplax lineators of `actionRightOplax` are the comparisons `actionRightComparison`. -/
theorem actionRightOplax_δᵣ (c d : C) :
    letI := Z.actionRightOplax
    δᵣ (MonoidalLeftAction.actionRight C Z.obj) c d =
      (Z.actionRightComparison c d).hom := (rfl)

/-- The functor `c ↦ c ⊙ₗ Z.obj` is right-linear, by `Functor.RightLinear.ofOplaxRightLinear`
applied to `actionRightOplax`, whose oplax lineators are invertible. -/
@[instance_reducible]
noncomputable def actionRightLinear :
    (MonoidalLeftAction.actionRight C Z.obj).RightLinear C :=
  letI := Z.actionRightOplax
  haveI (c d : C) : IsIso (δᵣ (MonoidalLeftAction.actionRight C Z.obj) c d) :=
    Iso.isIso_hom (Z.actionRightComparison c d)
  Functor.RightLinear.ofOplaxRightLinear _

/-- The oplax lineators of `actionRightLinear` are the comparisons `actionRightComparison`. -/
theorem actionRightLinear_δᵣ (c d : C) :
    letI := Z.actionRightLinear
    δᵣ (MonoidalLeftAction.actionRight C Z.obj) c d =
      (Z.actionRightComparison c d).hom := by
  let := Z.actionRightOplax
  have (c d : C) : IsIso (δᵣ (MonoidalLeftAction.actionRight C Z.obj) c d) :=
    Iso.isIso_hom (Z.actionRightComparison c d)
  exact (Functor.RightLinear.ofOplaxRightLinear_δᵣ _ c d).trans (Z.actionRightOplax_δᵣ c d)

/-- The lax lineators of `actionRightLinear` are the inverse comparisons. -/
theorem actionRightLinear_μᵣ (c d : C) :
    letI := Z.actionRightLinear
    μᵣ (MonoidalLeftAction.actionRight C Z.obj) c d =
      (Z.actionRightComparison c d).inv := by
  let := Z.actionRightOplax
  have (c d : C) : IsIso (δᵣ (MonoidalLeftAction.actionRight C Z.obj) c d) :=
    Iso.isIso_hom (Z.actionRightComparison c d)
  exact (Functor.RightLinear.ofOplaxRightLinear_μᵣ _ c d).trans (IsIso.Iso.inv_hom _)

/-- The left and right oplax comparisons commute through the middle associativity constraint. -/
@[reassoc]
theorem actionRightComparison_mixed (c m d : C) :
    (α_ c m d).hom ⊵ₗ Z.obj ≫ (αₗ c (m ⊗ d) Z.obj).hom ≫
        c ⊴ₗ (Z.actionRightComparison m d).hom =
      (Z.actionRightComparison (c ⊗ m) d).hom ≫ (αₗ c m Z.obj).hom ⊵ᵣ d ≫
        (BimoduleAction.χ c (m ⊙ₗ Z.obj) d).hom := by
  have hn : (αₗ c m (d ⊙ₗ Z.obj)).hom ≫ c ⊴ₗ m ⊴ₗ (Z.halfBraiding.β d).hom =
      (c ⊗ m) ⊴ₗ (Z.halfBraiding.β d).hom ≫ (αₗ c m (Z.obj ⊙ᵣ d)).hom := by
    simp
  rw [actionRightComparison_hom, actionRightComparison_hom]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [MonoidalLeftAction.associator_actionHom_assoc]
  rw [reassoc_of% hn]
  rw [← BimoduleAction.pentagonLeft_inv_assoc]
  simp only [Iso.inv_hom_id, Category.comp_id]

/-- The lineators of `c ↦ c ⊙ₗ Z.obj` commute through the middle associativity constraints. -/
theorem actionRightLinear_mixed (c m d : C) :
    letI := MonoidalLeftAction.actionRightLeftLinear (C := C) Z.obj
    letI := Z.actionRightLinear
    μₗ (MonoidalLeftAction.actionRight C Z.obj) c m ⊵ᵣ d ≫
        μᵣ (MonoidalLeftAction.actionRight C Z.obj) (c ⊗ m) d ≫
        (MonoidalLeftAction.actionRight C Z.obj).map (α_ c m d).hom =
      (BimoduleAction.χ c (m ⊙ₗ Z.obj) d).hom ≫
        c ⊴ₗ μᵣ (MonoidalLeftAction.actionRight C Z.obj) m d ≫
        μₗ (MonoidalLeftAction.actionRight C Z.obj) c (m ⊗ d) := by
  let := MonoidalLeftAction.actionRightLeftLinear (C := C) Z.obj
  let := Z.actionRightLinear
  rw [MonoidalLeftAction.actionRightLeftLinear_μₗ,
    MonoidalLeftAction.actionRightLeftLinear_μₗ, actionRightLinear_μᵣ, actionRightLinear_μᵣ]
  -- As in `actionRightOplax`, the goal is restated with `c ⊙ₗ Z.obj` and `f ⊵ₗ Z.obj` in place
  -- of the object and morphism images of `actionRight C Z.obj`.
  change (αₗ c m Z.obj).inv ⊵ᵣ d ≫ (Z.actionRightComparison (c ⊗ m) d).inv ≫
      (α_ c m d).hom ⊵ₗ Z.obj =
    (BimoduleAction.χ c (m ⊙ₗ Z.obj) d).hom ≫
      c ⊴ₗ (Z.actionRightComparison m d).inv ≫ (αₗ c (m ⊗ d) Z.obj).inv
  rw [← cancel_mono ((αₗ c (m ⊗ d) Z.obj).hom ≫ c ⊴ₗ (Z.actionRightComparison m d).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.actionHomRight_inv_hom, Category.comp_id]
  rw [actionRightComparison_mixed]
  simp only [Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc]

/-- Central morphisms intertwine the right oplax comparisons. -/
@[reassoc]
theorem actionRightComparison_map {Y : BimoduleCenter C M} (f : Z ⟶ Y) (c d : C) :
    (Z.actionRightComparison c d).hom ≫ (c ⊴ₗ f.hom) ⊵ᵣ d =
      (c ⊗ d) ⊴ₗ f.hom ≫ (Y.actionRightComparison c d).hom := by
  have hn : (αₗ c d Z.obj).hom ≫ c ⊴ₗ d ⊴ₗ f.hom =
      (c ⊗ d) ⊴ₗ f.hom ≫ (αₗ c d Y.obj).hom := by simp
  rw [actionRightComparison_hom, actionRightComparison_hom, Category.assoc,
    Category.assoc, ← BimoduleAction.naturalityModule_inv]
  simp only [← MonoidalLeftAction.actionHomRight_comp_assoc]
  rw [← f.comm]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% hn]

/-- Central morphisms intertwine the inverse comparisons. -/
@[reassoc]
theorem actionRightComparison_inv_map {Y : BimoduleCenter C M} (f : Z ⟶ Y) (c d : C) :
    (Z.actionRightComparison c d).inv ≫ (c ⊗ d) ⊴ₗ f.hom =
      (c ⊴ₗ f.hom) ⊵ᵣ d ≫ (Y.actionRightComparison c d).inv := by
  rw [← cancel_epi (Z.actionRightComparison c d).hom, Iso.hom_inv_id_assoc,
    actionRightComparison_map_assoc, Iso.hom_inv_id, Category.comp_id]

end BimoduleCenter

namespace BimoduleFunctor

section UnitEvaluation

variable (F : BimoduleFunctor C M)

/-- The ENO-oriented comparison on `F(𝟙)`: the left lineator at the unit followed by the inverse
right lineator at the unit. -/
def evaluationComparison (c : C) :
    c ⊙ₗ F.toFunctor.obj (𝟙_ C) ≅ F.toFunctor.obj (𝟙_ C) ⊙ᵣ c :=
  μₗUnitIso F.toFunctor c ≪≫ (μᵣUnitIso F.toFunctor c).symm

/-- The forward map of `evaluationComparison`. -/
@[simp]
theorem evaluationComparison_hom (c : C) :
    (F.evaluationComparison c).hom =
      (μₗUnitIso F.toFunctor c).hom ≫ (μᵣUnitIso F.toFunctor c).inv := (rfl)

/-- The inverse map of `evaluationComparison`. -/
@[simp]
theorem evaluationComparison_inv (c : C) :
    (F.evaluationComparison c).inv =
      (μᵣUnitIso F.toFunctor c).hom ≫ (μₗUnitIso F.toFunctor c).inv := (rfl)

/-- Naturality of the comparison on the value at the unit. -/
@[reassoc]
theorem evaluationComparison_naturality {c c' : C} (f : c ⟶ c') :
    f ⊵ₗ F.toFunctor.obj (𝟙_ C) ≫ (F.evaluationComparison c').hom =
      (F.evaluationComparison c).hom ≫ F.toFunctor.obj (𝟙_ C) ⊴ᵣ f := by
  rw [evaluationComparison_hom, evaluationComparison_hom, μₗUnitIso_hom_naturality_assoc,
    Category.assoc, μᵣUnitIso_inv_naturality]

/-- Multiplication coherence for the ENO comparison obtained by unit evaluation. -/
@[reassoc]
theorem evaluationComparison_multiplication (c d : C) :
    (F.evaluationComparison (c ⊗ d)).hom =
      (αₗ c d (F.toFunctor.obj (𝟙_ C))).hom ≫
        c ⊴ₗ (F.evaluationComparison d).hom ≫
        (BimoduleAction.χ c (F.toFunctor.obj (𝟙_ C)) d).inv ≫
        (F.evaluationComparison c).hom ⊵ᵣ d ≫
        (αᵣ (F.toFunctor.obj (𝟙_ C)) c d).inv := by
  rw [← cancel_mono (μᵣUnitIso F.toFunctor (c ⊗ d)).hom]
  simp only [evaluationComparison_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [μᵣUnitIso_tensor_hom, μₗUnitIso_tensor_hom]
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc]
  rw [F.μₗUnitIso_hom_actionHomLeft_μᵣ]
  simp only [Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom_assoc]

/-- The central structure on the value at the unit of a bimodule functor. -/
def evaluationHalfBraiding : BimoduleHalfBraiding (C := C) (F.toFunctor.obj (𝟙_ C)) where
  β := F.evaluationComparison
  naturality := F.evaluationComparison_naturality
  multiplication := F.evaluationComparison_multiplication

/-- The comparisons of `evaluationHalfBraiding` are `evaluationComparison`. -/
@[simp]
theorem evaluationHalfBraiding_β (c : C) :
    F.evaluationHalfBraiding.β c = F.evaluationComparison c := (rfl)

variable {F} in
/-- Unit evaluation of a bimodule transformation commutes with the central comparisons. -/
@[reassoc]
theorem evaluationComparison_map {G : BimoduleFunctor C M} (τ : F ⟶ G) (c : C) :
    c ⊴ₗ τ.hom.app (𝟙_ C) ≫ (G.evaluationComparison c).hom =
      (F.evaluationComparison c).hom ≫ τ.hom.app (𝟙_ C) ⊵ᵣ c := by
  rw [evaluationComparison_hom, evaluationComparison_hom,
    actionHomRight_app_comp_μₗUnitIso_hom_assoc, Category.assoc, cancel_epi, Iso.comp_inv_eq,
    Category.assoc, BimoduleFunctor.actionHomLeft_app_comp_μᵣUnitIso_hom, Iso.inv_hom_id_assoc]

end UnitEvaluation

variable (C M) in
/-- Evaluation at the tensor unit sends bimodule functors to central objects. -/
@[expose]
def unitEvaluation : BimoduleFunctor C M ⥤ BimoduleCenter C M where
  obj F := ⟨F.toFunctor.obj (𝟙_ C), F.evaluationHalfBraiding⟩
  map {F G} τ := ⟨τ.hom.app (𝟙_ C), fun c ↦ by
    rw [G.evaluationHalfBraiding_β, F.evaluationHalfBraiding_β]
    exact evaluationComparison_map τ c⟩
  map_id F := by ext; rfl
  map_comp τ σ := by ext; rfl

/-- Unit evaluation sends a transformation to its component at the unit. -/
@[simp]
theorem unitEvaluation_map_hom {F G : BimoduleFunctor C M} (τ : F ⟶ G) :
    ((unitEvaluation C M).map τ).hom = τ.hom.app (𝟙_ C) := (rfl)

/-- Unit evaluation sends a bimodule functor to its value at the unit. -/
@[simp]
theorem unitEvaluation_obj_obj (F : BimoduleFunctor C M) :
    ((unitEvaluation C M).obj F).obj = F.toFunctor.obj (𝟙_ C) := rfl

/-- The central structure of a unit evaluation is `evaluationComparison`. -/
@[simp]
theorem unitEvaluation_obj_β (F : BimoduleFunctor C M) (d : C) :
    ((unitEvaluation C M).obj F).halfBraiding.β d = F.evaluationComparison d :=
  F.evaluationHalfBraiding_β d

end BimoduleFunctor

namespace BimoduleCenter

variable (C M) in
/-- A central object `Z` gives the bimodule functor `c ↦ c ⊙ₗ Z.obj`, with the action
associators as left lineators and the inverse comparisons `actionRightComparison` as right
lineators. -/
@[expose]
noncomputable def toBimoduleFunctor : BimoduleCenter C M ⥤ BimoduleFunctor C M where
  obj Z :=
    { toFunctor := MonoidalLeftAction.actionRight C Z.obj
      leftLinear := MonoidalLeftAction.actionRightLeftLinear (C := C) Z.obj
      rightLinear := Z.actionRightLinear
      mixed := Z.actionRightLinear_mixed }
  map {X Y} f :=
    letI := MonoidalLeftAction.actionRightLeftLinear (C := C) X.obj
    letI := MonoidalLeftAction.actionRightLeftLinear (C := C) Y.obj
    letI := X.actionRightLinear
    letI := Y.actionRightLinear
    { hom := (MonoidalLeftAction.curriedAction C M).flip.map f.hom
      isLeftLinear := isLeftLinear_curriedAction_flip_map f.hom
      μᵣ_comp_app c d := by
        rw [actionRightLinear_μᵣ, actionRightLinear_μᵣ, Functor.flip_map_app,
          Functor.flip_map_app, MonoidalLeftAction.curriedAction_obj_map,
          MonoidalLeftAction.curriedAction_obj_map]
        exact X.actionRightComparison_inv_map f c d }
  map_id Z := by ext c; simp
  map_comp f g := by ext c; simp

/-- The functor `toBimoduleFunctor` sends `Z` to the functor `c ↦ c ⊙ₗ Z.obj`. -/
@[simp]
theorem toBimoduleFunctor_obj_toFunctor_obj (Z : BimoduleCenter C M) (c : C) :
    ((toBimoduleFunctor C M).obj Z).toFunctor.obj c = c ⊙ₗ Z.obj := rfl

/-- The functor `toBimoduleFunctor` sends `Z` to the functor acting on morphisms by
`f ↦ f ⊵ₗ Z.obj`. -/
@[simp]
theorem toBimoduleFunctor_obj_toFunctor_map (Z : BimoduleCenter C M) {c c' : C} (f : c ⟶ c') :
    ((toBimoduleFunctor C M).obj Z).toFunctor.map f = f ⊵ₗ Z.obj := rfl

/-- The left lineators of `toBimoduleFunctor` are the inverse action associators. -/
@[simp]
theorem toBimoduleFunctor_obj_μₗ (Z : BimoduleCenter C M) (c m : C) :
    μₗ ((toBimoduleFunctor C M).obj Z).toFunctor c m = (αₗ c m Z.obj).inv :=
  MonoidalLeftAction.actionRightLeftLinear_μₗ Z.obj c m

/-- The left oplax lineators of `toBimoduleFunctor` are the action associators. -/
@[simp]
theorem toBimoduleFunctor_obj_δₗ (Z : BimoduleCenter C M) (c m : C) :
    δₗ ((toBimoduleFunctor C M).obj Z).toFunctor c m = (αₗ c m Z.obj).hom :=
  MonoidalLeftAction.actionRightLeftLinear_δₗ Z.obj c m

/-- The right lineators of `toBimoduleFunctor` are the inverse comparisons. -/
@[simp]
theorem toBimoduleFunctor_obj_μᵣ (Z : BimoduleCenter C M) (m d : C) :
    μᵣ ((toBimoduleFunctor C M).obj Z).toFunctor m d =
      (Z.actionRightComparison m d).inv := Z.actionRightLinear_μᵣ m d

/-- The right oplax lineators of `toBimoduleFunctor` are the comparisons
`actionRightComparison`. -/
@[simp]
theorem toBimoduleFunctor_obj_δᵣ (Z : BimoduleCenter C M) (m d : C) :
    δᵣ ((toBimoduleFunctor C M).obj Z).toFunctor m d =
      (Z.actionRightComparison m d).hom := Z.actionRightLinear_δᵣ m d

/-- The functor `toBimoduleFunctor` sends a central morphism `f` to the transformation with
components `c ⊴ₗ f.hom`. -/
@[simp]
theorem toBimoduleFunctor_map_hom_app {X Y : BimoduleCenter C M} (f : X ⟶ Y) (c : C) :
    ((toBimoduleFunctor C M).map f).hom.app c = c ⊴ₗ f.hom := (rfl)

end BimoduleCenter

namespace BimoduleFunctor

variable (F : BimoduleFunctor C M)

/-- The central structure recovered from `F` reconstructs its right lineators. -/
theorem evaluationRightComparison_comp_μₗUnitIso (m d : C) :
    (((unitEvaluation C M).obj F).actionRightComparison m d).inv ≫
        (μₗUnitIso F.toFunctor (m ⊗ d)).hom =
      (μₗUnitIso F.toFunctor m).hom ⊵ᵣ d ≫ μᵣ F.toFunctor m d := by
  rw [BimoduleCenter.actionRightComparison_inv, μₗUnitIso_tensor_hom,
    μₗUnitIso_hom_actionHomLeft_μᵣ, unitEvaluation_obj_β, evaluationComparison_inv]
  simp only [unitEvaluation_obj_obj, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom_assoc]

/-- The component at `F` of the counit of `BimoduleCenter.unitEvaluationEquivalence`. -/
private noncomputable def unitEvaluationCounitApp :
    (BimoduleCenter.toBimoduleFunctor C M).obj ((unitEvaluation C M).obj F) ≅ F :=
  isoMk (μₗUnitNatIso F.toFunctor) (he := isLeftLinear_μₗUnitNatIso_hom F.toFunctor) fun m d ↦ by
    rw [BimoduleCenter.toBimoduleFunctor_obj_μᵣ, μₗUnitNatIso_hom_app, μₗUnitNatIso_hom_app]
    exact F.evaluationRightComparison_comp_μₗUnitIso m d

private theorem unitEvaluationCounitApp_hom_hom :
    F.unitEvaluationCounitApp.hom.hom = (μₗUnitNatIso F.toFunctor).hom :=
  @isoMk_hom_hom _ _ _ _ _ _ _ _ _ _ _ (isLeftLinear_μₗUnitNatIso_hom F.toFunctor) _

private theorem unitEvaluationCounitApp_inv_hom :
    F.unitEvaluationCounitApp.inv.hom = (μₗUnitNatIso F.toFunctor).inv :=
  @isoMk_inv_hom _ _ _ _ _ _ _ _ _ _ _ (isLeftLinear_μₗUnitNatIso_hom F.toFunctor) _

variable (C M) in
/-- The counit is the existing left-linear unit comparison, with its right compatibility. -/
noncomputable def unitEvaluationCounitIso :
    unitEvaluation C M ⋙ BimoduleCenter.toBimoduleFunctor C M ≅ 𝟭 (BimoduleFunctor C M) :=
  NatIso.ofComponents unitEvaluationCounitApp fun τ ↦ hom_ext <| by
    rw [comp_hom, comp_hom, unitEvaluationCounitApp_hom_hom, unitEvaluationCounitApp_hom_hom]
    exact μₗUnitNatIso_hom_naturality τ.hom

private theorem unitEvaluationCounitIso_app :
    (unitEvaluationCounitIso C M).app F = F.unitEvaluationCounitApp := (rfl)

/-- The components of the counit are the left lineators at the unit. -/
@[simp]
theorem unitEvaluationCounitIso_hom_app_hom_app (c : C) :
    ((unitEvaluationCounitIso C M).hom.app F).hom.app c = (μₗUnitIso F.toFunctor c).hom := by
  rw [← Iso.app_hom, unitEvaluationCounitIso_app, unitEvaluationCounitApp_hom_hom,
    μₗUnitNatIso_hom_app]

/-- The inverse components of the counit are the inverse left lineators at the unit. -/
@[simp]
theorem unitEvaluationCounitIso_inv_app_hom_app (c : C) :
    ((unitEvaluationCounitIso C M).inv.app F).hom.app c = (μₗUnitIso F.toFunctor c).inv := by
  rw [← Iso.app_inv, unitEvaluationCounitIso_app, unitEvaluationCounitApp_inv_hom,
    μₗUnitNatIso_inv_app]

end BimoduleFunctor

namespace BimoduleCenter

/-- The native unitor is equivariant for the recovered central comparison. -/
theorem unitEvaluationUnit_comm (Z : BimoduleCenter C M) (c : C) :
    c ⊴ₗ (λₗ Z.obj).inv ≫
        (((BimoduleFunctor.unitEvaluation C M).obj
          ((toBimoduleFunctor C M).obj Z)).halfBraiding.β c).hom =
      (Z.halfBraiding.β c).hom ≫ (λₗ Z.obj).inv ⊵ᵣ c := by
  have hu : (μₗUnitIso ((toBimoduleFunctor C M).obj Z).toFunctor c).hom =
      c ⊴ₗ (λₗ Z.obj).hom := μₗUnitIso_actionRight_hom Z.obj c
  rw [BimoduleFunctor.unitEvaluation_obj_β, BimoduleFunctor.evaluationComparison_hom, hu,
    μᵣUnitIso_inv, toBimoduleFunctor_obj_δᵣ]
  -- The functor `((toBimoduleFunctor C M).obj Z).toFunctor` sends `c` to `c ⊙ₗ Z.obj` and `f` to
  -- `f ⊵ₗ Z.obj`. Rewriting with `toBimoduleFunctor_obj_toFunctor_map` alone leaves a goal that
  -- is not type-correct at instance transparency, so the goal is restated in terms of the action.
  change c ⊴ₗ (λₗ Z.obj).inv ≫
      (c ⊴ₗ (λₗ Z.obj).hom ≫ (λ_ c).inv ⊵ₗ Z.obj ≫
        (Z.actionRightComparison (𝟙_ C) c).hom) =
    (Z.halfBraiding.β c).hom ≫ (λₗ Z.obj).inv ⊵ᵣ c
  rw [← cancel_mono ((λₗ Z.obj).hom ⊵ᵣ c), actionRightComparison_hom]
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_inv_hom_assoc,
    MonoidalRightAction.inv_hom_actionHomLeft, Category.comp_id]
  rw [← BimoduleAction.unitLeft]
  simp only [Iso.inv_hom_id_assoc]
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality,
    ← MonoidalLeftAction.leftUnitor_actionHom_assoc]
  simp only [MonoidalLeftAction.inv_hom_actionHomLeft_assoc]

variable (C M) in
/-- The unit is the inverse native unitor, with its central equivariance and naturality. -/
noncomputable def unitEvaluationUnitIso :
    𝟭 (BimoduleCenter C M) ≅ toBimoduleFunctor C M ⋙ BimoduleFunctor.unitEvaluation C M :=
  NatIso.ofComponents
    (fun Z ↦ isoMk
      (Y := (BimoduleFunctor.unitEvaluation C M).obj ((toBimoduleFunctor C M).obj Z))
      (λₗ Z.obj).symm (unitEvaluationUnit_comm Z))
    fun f ↦ hom_ext (MonoidalLeftAction.actionUnitIso_inv_naturality f.hom).symm

/-- The components of the unit are the inverse unitors of the left action. -/
@[simp]
theorem unitEvaluationUnitIso_hom_app_hom (Z : BimoduleCenter C M) :
    ((unitEvaluationUnitIso C M).hom.app Z).hom = (λₗ Z.obj).inv := (rfl)

/-- The inverse components of the unit are the unitors of the left action. -/
@[simp]
theorem unitEvaluationUnitIso_inv_app_hom (Z : BimoduleCenter C M) :
    ((unitEvaluationUnitIso C M).inv.app Z).hom = (λₗ Z.obj).hom := (rfl)

variable (C M) in
/-- Central objects of a bimodule category are the bimodule functors out of the regular bimodule:
the functor is `toBimoduleFunctor`, and its inverse is evaluation at the tensor unit. No rigidity
is required. -/
@[expose, simps! functor inverse counitIso]
noncomputable def unitEvaluationEquivalence : BimoduleCenter C M ≌ BimoduleFunctor C M :=
  .mk (toBimoduleFunctor C M) (BimoduleFunctor.unitEvaluation C M)
    (unitEvaluationUnitIso C M) (BimoduleFunctor.unitEvaluationCounitIso C M)

end BimoduleCenter

end TauCeti
