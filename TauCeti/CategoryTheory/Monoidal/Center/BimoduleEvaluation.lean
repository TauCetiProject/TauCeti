/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.UnitEvaluation
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Restrictions

/-!
# Unit evaluation for the centre of a bimodule category

The centre of a bimodule category has central structures in the ENO orientation:
the comparison at `c` goes from `c ⊙ₗ m` to `m ⊙ᵣ c`. Both actions are native
Mathlib actions. Their mixed comparison goes from `(c ⊙ₗ m) ⊙ᵣ d` to
`c ⊙ₗ (m ⊙ᵣ d)` and satisfies the two mixed pentagons and unit triangles.

`BimoduleCenter.unitEvaluationEquivalence` identifies these central objects with
bimodule functors from the regular bimodule, using evaluation at the tensor unit.

## References

* P. Etingof, D. Nikshych and V. Ostrik, *Fusion categories and homotopy theory*,
  Quantum Topology 1 (2010), Definition 2.13, printed p.219.

The cited discussion assumes a fusion category. The constructions here use only
the monoidal category and the coherent actions; they do not assert the
semisimplicity conclusion of Remark 2.14.

AI assistance: aided by Muse Spark and Codex.
-/

public section

universe v₁ v₂ u₁ u₂

namespace TauCeti

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction C M] [MonoidalRightAction C M]

/-- The mixed comparison and its coherence for two native actions of `C` on `M`. -/
class BimoduleAction where
  /-- Moving the right action through the left action. -/
  χ (c : C) (m : M) (d : C) : (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)
  /-- Joint naturality in the two actors and the module object. -/
  naturality {c c' d d' : C} {m m' : M}
      (f : c ⟶ c') (h : m ⟶ m') (g : d ⟶ d') :
    ((f ⊙ₗₘ h) ⊙ᵣₘ g) ≫ (χ c' m' d').hom =
      (χ c m d).hom ≫ (f ⊙ₗₘ (h ⊙ᵣₘ g))
  /-- Compatibility with the left action associator. -/
  pentagonLeft (c c' d : C) (m : M) :
    (χ (c ⊗ c') m d).hom ≫ (αₗ c c' (m ⊙ᵣ d)).hom =
      (αₗ c c' m).hom ⊵ᵣ d ≫ (χ c (c' ⊙ₗ m) d).hom ≫
        c ⊴ₗ (χ c' m d).hom
  /-- Compatibility with the right action associator. -/
  pentagonRight (c d d' : C) (m : M) :
    (χ c m (d ⊗ d')).hom ≫ c ⊴ₗ (αᵣ m d d').hom =
      (αᵣ (c ⊙ₗ m) d d').hom ≫ (χ c m d).hom ⊵ᵣ d' ≫
        (χ c (m ⊙ᵣ d) d').hom
  /-- Compatibility with the right action unit. -/
  unitRight (c : C) (m : M) :
    (χ c m (𝟙_ C)).hom ≫ c ⊴ₗ (ρᵣ m).hom = (ρᵣ (c ⊙ₗ m)).hom
  /-- Compatibility with the left action unit. -/
  unitLeft (m : M) (d : C) :
    (χ (𝟙_ C) m d).hom ≫ (λₗ (m ⊙ᵣ d)).hom = (λₗ m).hom ⊵ᵣ d

attribute [reassoc] BimoduleAction.naturality BimoduleAction.pentagonLeft
  BimoduleAction.pentagonRight BimoduleAction.unitRight BimoduleAction.unitLeft

variable {C M}

section Product

open MonoidalLeftAction

variable (C M) [MonoidalLeftAction (C × Cᴹᵒᵖ) M]

omit [MonoidalLeftAction C M] [MonoidalRightAction C M] in
/-- The landed product coherence yields the native bimodule pentagonLeft diagram. -/
private theorem productBimodule_pentagonLeft (c c' d : C) (m : M) :
    letI := productFirstLeftAction C Cᴹᵒᵖ M
    letI := productSecondRightAction C C M
    (productActionCommute M (c ⊗ c') (MonoidalOpposite.mop d)).hom.app m ≫
      (αₗ c c' (m ⊙ᵣ d)).hom =
    (αₗ c c' m).hom ⊵ᵣ d ≫
      (productActionCommute M c (MonoidalOpposite.mop d)).hom.app (c' ⊙ₗ m) ≫
      c ⊴ₗ (productActionCommute M c' (MonoidalOpposite.mop d)).hom.app m := by
  let := productFirstLeftAction C Cᴹᵒᵖ M
  let := productSecondRightAction C C M
  rw [productFirstLeft_actionAssocIso_hom, productFirstLeft_actionAssocIso_hom]
  change (productActionCommute M (c ⊗ c') (MonoidalOpposite.mop d)).hom.app m ≫
      (productRestrictedCActionTensor C Cᴹᵒᵖ M c c').hom.app
        ((actionLeft M (𝟙_ C, MonoidalOpposite.mop d)).obj m) =
    (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)).map
        ((productRestrictedCActionTensor C Cᴹᵒᵖ M c c').hom.app m) ≫
      (productActionCommute M c (MonoidalOpposite.mop d)).hom.app
        ((actionLeft M (c', 𝟙_ Cᴹᵒᵖ)).obj m) ≫
      (actionLeft M (c, 𝟙_ Cᴹᵒᵖ)).map
        ((productActionCommute M c' (MonoidalOpposite.mop d)).hom.app m)
  have h := congrArg (fun e ↦ e.hom.app m)
    (productRestricted_mixedPentagonC C C M c c' d)
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id] using h

omit [MonoidalLeftAction C M] [MonoidalRightAction C M] in
/-- The landed product coherence yields the native bimodule pentagonRight diagram. -/
private theorem productBimodule_pentagonRight (c d d' : C) (m : M) :
    letI := productFirstLeftAction C Cᴹᵒᵖ M
    letI := productSecondRightAction C C M
    (productActionCommute M c (MonoidalOpposite.mop (d ⊗ d'))).hom.app m ≫
      c ⊴ₗ (αᵣ m d d').hom =
    (αᵣ (c ⊙ₗ m) d d').hom ≫
      (productActionCommute M c (MonoidalOpposite.mop d)).hom.app m ⊵ᵣ d' ≫
      (productActionCommute M c (MonoidalOpposite.mop d')).hom.app (m ⊙ᵣ d) := by
  let := productFirstLeftAction C Cᴹᵒᵖ M
  let := productSecondRightAction C C M
  rw [productSecondRight_actionAssocIso_hom, productSecondRight_actionAssocIso_hom]
  change (productActionCommute M c (MonoidalOpposite.mop (d ⊗ d'))).hom.app m ≫
      (actionLeft M (c, 𝟙_ Cᴹᵒᵖ)).map
        ((productRestrictedDActionTensor C C M d d').hom.app m) =
    (productRestrictedDActionTensor C C M d d').hom.app
        ((actionLeft M (c, 𝟙_ Cᴹᵒᵖ)).obj m) ≫
      (actionLeft M (𝟙_ C, MonoidalOpposite.mop d')).map
        ((productActionCommute M c (MonoidalOpposite.mop d)).hom.app m) ≫
      (productActionCommute M c (MonoidalOpposite.mop d')).hom.app
        ((actionLeft M (𝟙_ C, MonoidalOpposite.mop d)).obj m)
  have h := congrArg (fun e ↦ e.hom.app m)
    (productRestricted_mixedPentagonD C C M c d d')
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id] using h

omit [MonoidalLeftAction C M] [MonoidalRightAction C M] in
/-- The landed product coherence yields the native bimodule unitRight diagram. -/
private theorem productBimodule_unitRight (c : C) (m : M) :
    letI := productFirstLeftAction C Cᴹᵒᵖ M
    letI := productSecondRightAction C C M
    (productActionCommute M c (𝟙_ Cᴹᵒᵖ)).hom.app m ≫
      c ⊴ₗ (ρᵣ[C] m).hom = (ρᵣ[C] (c ⊙ₗ m)).hom := by
  let := productFirstLeftAction C Cᴹᵒᵖ M
  let := productSecondRightAction C C M
  rw [productSecondRight_actionUnitIso_hom, productSecondRight_actionUnitIso_hom]
  change (productActionCommute M c (𝟙_ Cᴹᵒᵖ)).hom.app m ≫
      (actionLeft M (c, 𝟙_ Cᴹᵒᵖ)).map ((productRestrictedDUnit C C M).hom.app m) =
    (productRestrictedDUnit C C M).hom.app ((actionLeft M (c, 𝟙_ Cᴹᵒᵖ)).obj m)
  have h := congrArg (fun e ↦ e.hom.app m) (productRestricted_unitRight C C M c)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app] at h
  erw [Category.comp_id, Category.comp_id] at h
  exact h

omit [MonoidalLeftAction C M] [MonoidalRightAction C M] in
/-- The landed product coherence yields the native bimodule unitLeft diagram. -/
private theorem productBimodule_unitLeft (m : M) (d : C) :
    letI := productFirstLeftAction C Cᴹᵒᵖ M
    letI := productSecondRightAction C C M
    (productActionCommute M (𝟙_ C) (MonoidalOpposite.mop d)).hom.app m ≫
      (λₗ[C] (m ⊙ᵣ d)).hom = (λₗ[C] m).hom ⊵ᵣ d := by
  let := productFirstLeftAction C Cᴹᵒᵖ M
  let := productSecondRightAction C C M
  rw [productFirstLeft_actionUnitIso_hom, productFirstLeft_actionUnitIso_hom]
  change (productActionCommute M (𝟙_ C) (MonoidalOpposite.mop d)).hom.app m ≫
      (productRestrictedCUnit C Cᴹᵒᵖ M).hom.app
        ((actionLeft M (𝟙_ C, MonoidalOpposite.mop d)).obj m) =
    (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)).map
      ((productRestrictedCUnit C Cᴹᵒᵖ M).hom.app m)
  have h := congrArg (fun e ↦ e.hom.app m) (productRestricted_unitLeft C C M d)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app] at h
  erw [Category.comp_id, Category.comp_id] at h
  exact h

omit [MonoidalLeftAction C M] [MonoidalRightAction C M] in
/-- An ordinary product action supplies the exact landed native restrictions and coherence. -/
@[instance_reducible]
def productBimoduleAction :
    letI := productFirstLeftAction C Cᴹᵒᵖ M
    letI := productSecondRightAction C C M
    BimoduleAction C M := by
  letI := productFirstLeftAction C Cᴹᵒᵖ M
  letI := productSecondRightAction C C M
  refine
    { χ := fun c m d ↦ (productActionCommute M c (MonoidalOpposite.mop d)).app m
      naturality := ?_
      pentagonLeft := productBimodule_pentagonLeft C M
      pentagonRight := fun c d d' m ↦ productBimodule_pentagonRight C M c d d' m
      unitRight := productBimodule_unitRight C M
      unitLeft := productBimodule_unitLeft C M }
  intro c c' d d' m m' f h g
  rw [productSecondRight_actionHom_eq, productFirstLeft_actionHom_eq,
    productFirstLeft_actionHom_eq, productSecondRight_actionHom_eq]
  exact productActionCommute_naturality M f g.mop h

end Product

/-- The regular bimodule has the usual monoidal associator as mixed comparison. -/
instance regularBimoduleAction : BimoduleAction C C where
  χ c m d := α_ c m d
  naturality f h g := by simp
  pentagonLeft c c' d m := by
    change (α_ (c ⊗ c') m d).hom ≫ (α_ c c' (m ⊗ d)).hom =
      (α_ c c' m).hom ▷ d ≫ (α_ c (c' ⊗ m) d).hom ≫ c ◁ (α_ c' m d).hom
    monoidal
  pentagonRight c d d' m := by
    change (α_ c m (d ⊗ d')).hom ≫ c ◁ (α_ m d d').inv =
      (α_ (c ⊗ m) d d').inv ≫ (α_ c m d).hom ▷ d' ≫ (α_ c (m ⊗ d) d').hom
    monoidal
  unitRight c m := by
    change (α_ c m (𝟙_ C)).hom ≫ c ◁ (ρ_ m).hom = (ρ_ (c ⊗ m)).hom
    monoidal
  unitLeft m d := by
    change (α_ (𝟙_ C) m d).hom ≫ (λ_ (m ⊗ d)).hom = (λ_ m).hom ▷ d
    monoidal

variable [BimoduleAction C M]

namespace BimoduleAction

/-- Naturality of the mixed comparison in the right actor. -/
@[reassoc]
theorem naturalityRight (c : C) (m : M) {d d' : C} (g : d ⟶ d') :
    (c ⊙ₗ m) ⊴ᵣ g ≫ (χ c m d').hom = (χ c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ g) := by
  simpa using naturality (𝟙 c) (𝟙 m) g

/-- Naturality of the inverse mixed comparison in the right actor. -/
@[reassoc]
theorem naturalityRight_inv (c : C) (m : M) {d d' : C} (g : d ⟶ d') :
    c ⊴ₗ (m ⊴ᵣ g) ≫ (χ c m d').inv = (χ c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ g := by
  rw [Iso.comp_inv_eq, Category.assoc, naturalityRight, Iso.inv_hom_id_assoc]

/-- Naturality of the mixed comparison in the left actor. -/
@[reassoc]
theorem naturalityLeft {c c' : C} (f : c ⟶ c') (m : M) (d : C) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (χ c' m d).hom = (χ c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  simpa using naturality f (𝟙 m) (𝟙 d)

/-- Naturality of the inverse mixed comparison in the left actor. -/
@[reassoc]
theorem naturalityLeft_inv {c c' : C} (f : c ⟶ c') (m : M) (d : C) :
    f ⊵ₗ (m ⊙ᵣ d) ≫ (χ c' m d).inv = (χ c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d := by
  rw [Iso.comp_inv_eq, Category.assoc, naturalityLeft, Iso.inv_hom_id_assoc]

/-- Naturality of the inverse mixed comparison in the module object. -/
@[reassoc]
theorem naturalityModule_inv (c : C) {m m' : M} (h : m ⟶ m') (d : C) :
    c ⊴ₗ (h ⊵ᵣ d) ≫ (χ c m' d).inv = (χ c m d).inv ≫ (c ⊴ₗ h) ⊵ᵣ d := by
  have hn : (c ⊴ₗ h) ⊵ᵣ d ≫ (χ c m' d).hom = (χ c m d).hom ≫ c ⊴ₗ (h ⊵ᵣ d) := by
    simpa using naturality (𝟙 c) h (𝟙 d)
  rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]

/-- The right mixed pentagon with the mixed comparisons inverted. -/
@[reassoc]
theorem pentagonRight_inv (c d e : C) (m : M) :
    (χ c m (d ⊗ e)).inv ≫ (αᵣ (c ⊙ₗ m) d e).hom =
      c ⊴ₗ (αᵣ m d e).hom ≫ (χ c (m ⊙ᵣ d) e).inv ≫ (χ c m d).inv ⊵ᵣ e := by
  rw [← cancel_epi (χ c m (d ⊗ e)).hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [pentagonRight_assoc]
  simp only [Iso.hom_inv_id_assoc, MonoidalRightAction.hom_inv_actionHomLeft,
    Category.comp_id]

/-- The left mixed pentagon transports the inverse comparisons through left associativity. -/
@[reassoc]
theorem pentagonLeft_inv (c d e : C) (m : M) :
    (αₗ c d (m ⊙ᵣ e)).hom ≫ c ⊴ₗ (χ d m e).inv ≫ (χ c (d ⊙ₗ m) e).inv =
      (χ (c ⊗ d) m e).inv ≫ (αₗ c d m).hom ⊵ᵣ e := by
  rw [← cancel_epi (χ (c ⊗ d) m e).hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [pentagonLeft_assoc]
  simp only [MonoidalLeftAction.actionHomRight_hom_inv_assoc, Iso.hom_inv_id,
    Category.comp_id]

end BimoduleAction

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
  /-- The unit diagram. -/
  unitality : (β (𝟙_ C)).hom ≫ (ρᵣ m).hom = (λₗ m).hom

attribute [reassoc] BimoduleHalfBraiding.naturality BimoduleHalfBraiding.multiplication
  BimoduleHalfBraiding.unitality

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
  have hu : (BimoduleAction.χ c Z.obj (𝟙_ C)).inv ≫ (ρᵣ (c ⊙ₗ Z.obj)).hom =
      c ⊴ₗ (ρᵣ Z.obj).hom := by
    rw [Iso.inv_comp_eq]
    exact (BimoduleAction.unitRight c Z.obj).symm
  rw [actionRightComparison_hom, Category.assoc, Category.assoc, hu,
    ← MonoidalLeftAction.actionHomRight_comp, Z.halfBraiding.unitality,
    ← MonoidalLeftAction.rightUnitor_actionHom]

/-- The central object's action functor is right oplax-linear. -/
@[instance_reducible]
def actionRightOplax : (MonoidalLeftAction.actionRight C Z.obj).OplaxRightLinear C where
  δᵣ := fun c d ↦ (Z.actionRightComparison c d).hom
  δᵣ_naturality_right c {d d'} g := by
    change (c ◁ g) ⊵ₗ Z.obj ≫ (Z.actionRightComparison c d').hom =
      (Z.actionRightComparison c d).hom ≫ (c ⊙ₗ Z.obj) ⊴ᵣ g
    exact Z.actionRightComparison_naturality_right c g
  δᵣ_naturality_left {c c'} f d := by
    change (f ▷ d) ⊵ₗ Z.obj ≫ (Z.actionRightComparison c' d).hom =
      (Z.actionRightComparison c d).hom ≫ (f ⊵ₗ Z.obj) ⊵ᵣ d
    exact Z.actionRightComparison_naturality_left f d
  δᵣ_associativity c d e := by
    change (Z.actionRightComparison c (d ⊗ e)).hom ≫ (αᵣ (c ⊙ₗ Z.obj) d e).hom =
      (α_ c d e).inv ⊵ₗ Z.obj ≫ (Z.actionRightComparison (c ⊗ d) e).hom ≫
        (Z.actionRightComparison c d).hom ⊵ᵣ e
    exact Z.actionRightComparison_associativity c d e
  δᵣ_unitality_inv c := by
    change (ρᵣ (c ⊙ₗ Z.obj)).inv = (ρ_ c).inv ⊵ₗ Z.obj ≫
      (Z.actionRightComparison c (𝟙_ C)).hom
    rw [← cancel_mono (ρᵣ (c ⊙ₗ Z.obj)).hom]
    rw [Iso.inv_hom_id, Category.assoc, actionRightComparison_unitality]
    simp only [MonoidalLeftAction.inv_hom_actionHomLeft]

/-- The oplax structure retains the prescribed mixed comparison. -/
theorem actionRightOplax_δᵣ (c d : C) :
    letI := Z.actionRightOplax
    δᵣ (MonoidalLeftAction.actionRight C Z.obj) c d =
      (Z.actionRightComparison c d).hom := (rfl)

/-- Invertible right oplax comparisons give the central object's right-linear action functor. -/
@[instance_reducible]
noncomputable def actionRightLinear :
    (MonoidalLeftAction.actionRight C Z.obj).RightLinear C := by
  let F := MonoidalLeftAction.actionRight C Z.obj
  letI : F.OplaxRightLinear C := Z.actionRightOplax
  letI (c d : C) : IsIso (δᵣ F c d) := by
    dsimp only [F]
    rw [actionRightOplax_δᵣ]
    exact Iso.isIso_hom (Z.actionRightComparison c d)
  exact
    { Z.actionRightOplax with
      μᵣ c d := CategoryTheory.inv (δᵣ F c d)
      μᵣ_naturality_right c {d d'} g :=
        (CommSq.vert_inv (g := asIso (δᵣ F c d)) (h := asIso (δᵣ F c d'))
          ⟨δᵣ_naturality_right F c g⟩).w
      μᵣ_naturality_left {c c'} f d :=
        (CommSq.vert_inv (g := asIso (δᵣ F c d)) (h := asIso (δᵣ F c' d))
          ⟨δᵣ_naturality_left F f d⟩).w
      μᵣ_associativity c d e := by
        rw [IsIso.inv_comp_eq, δᵣ_associativity_assoc]
        simp [F, MonoidalLeftAction.actionRight, MonoidalLeftAction.curriedAction]
      μᵣ_unitality c := by
        rw [IsIso.eq_inv_comp, δᵣ_unitality_hom]
      μᵣ_comp_δᵣ _ _ := IsIso.inv_hom_id _
      δᵣ_comp_μᵣ _ _ := IsIso.hom_inv_id _ }

/-- The right-linear structure retains the prescribed oplax component. -/
theorem actionRightLinear_δᵣ (c d : C) :
    letI := Z.actionRightLinear
    δᵣ (MonoidalLeftAction.actionRight C Z.obj) c d =
      (Z.actionRightComparison c d).hom := (rfl)

/-- The right-linear component is the inverse of the prescribed oplax comparison. -/
theorem actionRightLinear_μᵣ (c d : C) :
    letI := Z.actionRightLinear
    μᵣ (MonoidalLeftAction.actionRight C Z.obj) c d =
      (Z.actionRightComparison c d).inv := by
  let := Z.actionRightLinear
  symm
  refine Iso.inv_ext ?_
  have h := Functor.RightLinear.δᵣ_comp_μᵣ (MonoidalLeftAction.actionRight C Z.obj) c d
  rw [actionRightLinear_δᵣ] at h
  exact h

/-- The left and right oplax comparisons commute through the mixed action. -/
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

/-- Both native lineators of the central action satisfy the bimodule mixed law. -/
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
  change (αₗ c m Z.obj).inv ⊵ᵣ d ≫ (Z.actionRightComparison (c ⊗ m) d).inv ≫
      (α_ c m d).hom ⊵ₗ Z.obj =
    (BimoduleAction.χ c (m ⊙ₗ Z.obj) d).hom ≫
      c ⊴ₗ (Z.actionRightComparison m d).inv ≫ (αₗ c (m ⊗ d) Z.obj).inv
  rw [← cancel_mono ((αₗ c (m ⊗ d) Z.obj).hom ≫
    c ⊴ₗ (Z.actionRightComparison m d).hom)]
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

/-- Central morphisms intertwine the right linear comparisons. -/
theorem actionRightLinear_map {Y : BimoduleCenter C M} (f : Z ⟶ Y) (c d : C) :
    letI := Z.actionRightLinear
    letI := Y.actionRightLinear
    μᵣ (MonoidalLeftAction.actionRight C Z.obj) c d ≫ (c ⊗ d) ⊴ₗ f.hom =
      (c ⊴ₗ f.hom) ⊵ᵣ d ≫ μᵣ (MonoidalLeftAction.actionRight C Y.obj) c d := by
  let := Z.actionRightLinear
  let := Y.actionRightLinear
  rw [actionRightLinear_μᵣ, actionRightLinear_μᵣ]
  change (Z.actionRightComparison c d).inv ≫ (c ⊗ d) ⊴ₗ f.hom =
    (c ⊴ₗ f.hom) ⊵ᵣ d ≫ (Y.actionRightComparison c d).inv
  rw [← cancel_epi (Z.actionRightComparison c d).hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [actionRightComparison_map_assoc]
  simp only [Iso.hom_inv_id, Category.comp_id]

end BimoduleCenter

variable (C M) in
/-- A bimodule functor from the regular bimodule to `M`, with its mixed lineator law. -/
structure BimoduleFunctor where
  /-- The underlying functor. -/
  toFunctor : C ⥤ M
  /-- The coherent left lineators. -/
  [leftLinear : toFunctor.LeftLinear C]
  /-- The coherent right lineators. -/
  [rightLinear : toFunctor.RightLinear C]
  /-- The lineators commute through the mixed comparison. -/
  mixed (c m d : C) :
    μₗ toFunctor c m ⊵ᵣ d ≫ μᵣ toFunctor (c ⊗ m) d ≫
        toFunctor.map (α_ c m d).hom =
      (BimoduleAction.χ c (toFunctor.obj m) d).hom ≫
        c ⊴ₗ μᵣ toFunctor m d ≫ μₗ toFunctor c (m ⊗ d)

attribute [instance] BimoduleFunctor.leftLinear BimoduleFunctor.rightLinear
attribute [reassoc] BimoduleFunctor.mixed

namespace BimoduleFunctor

/-- A bimodule natural transformation uses the existing transformation and both lineator laws. -/
@[ext]
structure Hom (F G : BimoduleFunctor C M) where
  /-- The underlying natural transformation. -/
  hom : F.toFunctor ⟶ G.toFunctor
  /-- Compatibility with the left lineators. -/
  [isLeftLinear : NatTrans.IsLeftLinear hom C]
  /-- Compatibility with the right lineators. -/
  rightLinear (m d : C) :
    μᵣ F.toFunctor m d ≫ hom.app (m ⊗ d) =
      hom.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d

attribute [instance] Hom.isLeftLinear
attribute [reassoc (attr := simp)] Hom.rightLinear

/-- Bimodule functors form a category with natural transformation composition. -/
instance category : Category (BimoduleFunctor C M) where
  Hom := Hom
  id F := { hom := 𝟙 F.toFunctor, rightLinear := fun m d ↦ by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      rightLinear m d := by simp [f.rightLinear_assoc, g.rightLinear] }

/-- Bimodule transformations are determined by their underlying natural transformations. -/
@[ext]
theorem hom_ext {F G : BimoduleFunctor C M} {f g : F ⟶ G} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] theorem id_hom (F : BimoduleFunctor C M) : Hom.hom (𝟙 F) = 𝟙 F.toFunctor := rfl

@[simp] theorem comp_hom {F G H : BimoduleFunctor C M} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- An equivariant natural isomorphism lifts to an isomorphism of bimodule functors. -/
def isoMk {F G : BimoduleFunctor C M} (e : F.toFunctor ≅ G.toFunctor)
    [he : NatTrans.IsLeftLinear e.hom C]
    (h : ∀ m d : C, μᵣ F.toFunctor m d ≫ e.hom.app (m ⊗ d) =
      e.hom.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d) : F ≅ G where
  hom := { hom := e.hom, rightLinear := h }
  inv :=
    { hom := e.inv
      rightLinear m d := by
        rw [← cancel_epi (e.hom.app m ⊵ᵣ d), ← reassoc_of% (h m d),
          Iso.hom_inv_id_app]
        simp only [← MonoidalRightAction.comp_actionHomLeft_assoc,
          Iso.hom_inv_id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp]
        dsimp only [selfRightAction_actionObj]
        rw [Category.comp_id] }
  hom_inv_id := by ext1; exact e.hom_inv_id
  inv_hom_id := by ext1; exact e.inv_hom_id

/-- The forward map of a lifted bimodule isomorphism is the original transformation. -/
@[simp]
theorem isoMk_hom_hom {F G : BimoduleFunctor C M} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsLeftLinear e.hom C]
    (h : ∀ m d : C, μᵣ F.toFunctor m d ≫ e.hom.app (m ⊗ d) =
      e.hom.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d) :
    (isoMk e h).hom.hom = e.hom := (rfl)

section UnitEvaluation

variable (F : BimoduleFunctor C M)

/-- The right lineator at the unit, followed by the mapped left unitor. -/
def μᵣUnitIso (c : C) : F.toFunctor.obj (𝟙_ C) ⊙ᵣ c ≅ F.toFunctor.obj c :=
  Functor.RightLinear.μᵣIso F.toFunctor (𝟙_ C) c ≪≫ F.toFunctor.mapIso (λ_ c)

/-- The forward component of the right comparison at the unit. -/
theorem μᵣUnitIso_hom (c : C) :
    (F.μᵣUnitIso c).hom = μᵣ F.toFunctor (𝟙_ C) c ≫ F.toFunctor.map (λ_ c).hom := (rfl)

/-- The inverse component of the right comparison at the unit. -/
theorem μᵣUnitIso_inv (c : C) :
    (F.μᵣUnitIso c).inv = F.toFunctor.map (λ_ c).inv ≫ δᵣ F.toFunctor (𝟙_ C) c := (rfl)

/-- The right comparison at the unit is natural in the actor. -/
@[reassoc]
theorem μᵣUnitIso_hom_naturality {c c' : C} (f : c ⟶ c') :
    F.toFunctor.obj (𝟙_ C) ⊴ᵣ f ≫ (F.μᵣUnitIso c').hom =
      (F.μᵣUnitIso c).hom ≫ F.toFunctor.map f := by
  simp only [μᵣUnitIso_hom, μᵣ_naturality_right_assoc, ← Functor.map_comp,
    selfRightAction_actionHomRight, leftUnitor_naturality, Category.assoc]

/-- Tensor coherence computes the right comparison at a product. -/
@[reassoc]
theorem μᵣUnitIso_tensor_hom (c d : C) :
    (F.μᵣUnitIso (c ⊗ d)).hom =
      (αᵣ (F.toFunctor.obj (𝟙_ C)) c d).hom ≫
        (F.μᵣUnitIso c).hom ⊵ᵣ d ≫ μᵣ F.toFunctor c d := by
  rw [μᵣUnitIso_hom, μᵣUnitIso_hom]
  dsimp only [selfRightAction_actionObj]
  rw [leftUnitor_tensor_hom, Functor.map_comp,
    ← selfRightAction_actionAssocIso_hom, μᵣ_associativity_assoc,
    MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, μᵣ_naturality_left]
  simp only [selfRightAction_actionObj, selfRightAction_actionHomLeft]

/-- The two unit comparisons obey the mixed lineator equation. -/
@[reassoc]
theorem μₗUnitIso_hom_actionRight_μᵣ (c d : C) :
    (μₗUnitIso F.toFunctor c).hom ⊵ᵣ d ≫ μᵣ F.toFunctor c d =
      (BimoduleAction.χ c (F.toFunctor.obj (𝟙_ C)) d).hom ≫
        c ⊴ₗ (F.μᵣUnitIso d).hom ≫ μₗ F.toFunctor c d := by
  rw [μₗUnitIso_hom, μᵣUnitIso_hom]
  dsimp only [selfLeftAction_actionObj, selfRightAction_actionObj]
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    μᵣ_naturality_left]
  simp only [selfRightAction_actionHomLeft]
  rw [← triangle, Functor.map_comp, F.mixed_assoc,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    μₗ_naturality_right]
  simp only [selfLeftAction_actionHomRight]

/-- The ENO-oriented comparison on `F(𝟙)` uses the left comparison and inverse right comparison. -/
def evaluationComparison (c : C) :
    c ⊙ₗ F.toFunctor.obj (𝟙_ C) ≅ F.toFunctor.obj (𝟙_ C) ⊙ᵣ c :=
  μₗUnitIso F.toFunctor c ≪≫ (F.μᵣUnitIso c).symm

/-- Naturality of the comparison on the value at the unit. -/
@[reassoc]
theorem evaluationComparison_naturality {c c' : C} (f : c ⟶ c') :
    f ⊵ₗ F.toFunctor.obj (𝟙_ C) ≫ (F.evaluationComparison c').hom =
      (F.evaluationComparison c).hom ≫ F.toFunctor.obj (𝟙_ C) ⊴ᵣ f := by
  rw [← cancel_mono (F.μᵣUnitIso c').hom]
  simp only [evaluationComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [F.μᵣUnitIso_hom_naturality, Iso.inv_hom_id_assoc]
  exact μₗUnitIso_hom_naturality F.toFunctor f

/-- Multiplication coherence for the ENO comparison obtained by unit evaluation. -/
@[reassoc]
theorem evaluationComparison_multiplication (c d : C) :
    (F.evaluationComparison (c ⊗ d)).hom =
      (αₗ c d (F.toFunctor.obj (𝟙_ C))).hom ≫
        c ⊴ₗ (F.evaluationComparison d).hom ≫
        (BimoduleAction.χ c (F.toFunctor.obj (𝟙_ C)) d).inv ≫
        (F.evaluationComparison c).hom ⊵ᵣ d ≫
        (αᵣ (F.toFunctor.obj (𝟙_ C)) c d).inv := by
  rw [← cancel_mono (F.μᵣUnitIso (c ⊗ d)).hom]
  simp only [evaluationComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [μᵣUnitIso_tensor_hom, μₗUnitIso_tensor_hom]
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc]
  rw [F.μₗUnitIso_hom_actionRight_μᵣ]
  simp only [Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom_assoc]

/-- Unit coherence for the comparison obtained by unit evaluation. -/
theorem evaluationComparison_unitality :
    (F.evaluationComparison (𝟙_ C)).hom ≫ (ρᵣ (F.toFunctor.obj (𝟙_ C))).hom =
      (λₗ (F.toFunctor.obj (𝟙_ C))).hom := by
  have h : (F.μᵣUnitIso (𝟙_ C)).hom = (ρᵣ (F.toFunctor.obj (𝟙_ C))).hom := by
    rw [μᵣUnitIso_hom, unitors_equal]
    exact (μᵣ_unitality F.toFunctor (𝟙_ C)).symm
  simp only [evaluationComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← h, Iso.inv_hom_id, Category.comp_id, μₗUnitIso_unit_hom]

/-- The central structure on the value at the unit of a bimodule functor. -/
@[expose]
def evaluationHalfBraiding : BimoduleHalfBraiding (C := C) (F.toFunctor.obj (𝟙_ C)) where
  β := F.evaluationComparison
  naturality := F.evaluationComparison_naturality
  multiplication := F.evaluationComparison_multiplication
  unitality := F.evaluationComparison_unitality

variable {F} in
/-- The right unit comparisons are natural in bimodule natural transformations. -/
@[reassoc]
theorem app_actionRight_comp_μᵣUnitIso_hom {G : BimoduleFunctor C M} (τ : F ⟶ G) (c : C) :
    τ.hom.app (𝟙_ C) ⊵ᵣ c ≫ (G.μᵣUnitIso c).hom =
      (F.μᵣUnitIso c).hom ≫ τ.hom.app c := by
  rw [μᵣUnitIso_hom, μᵣUnitIso_hom, ← τ.rightLinear_assoc, Category.assoc,
    τ.hom.naturality]
  simp only [selfRightAction_actionObj]

variable {F} in
/-- Unit evaluation of a bimodule transformation commutes with the central comparisons. -/
theorem evaluationComparison_map {G : BimoduleFunctor C M} (τ : F ⟶ G) (c : C) :
    c ⊴ₗ τ.hom.app (𝟙_ C) ≫ (G.evaluationComparison c).hom =
      (F.evaluationComparison c).hom ≫ τ.hom.app (𝟙_ C) ⊵ᵣ c := by
  rw [← cancel_mono (G.μᵣUnitIso c).hom]
  simp only [evaluationComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [app_actionRight_comp_μᵣUnitIso_hom, Iso.inv_hom_id_assoc]
  exact actionHomRight_app_comp_μₗUnitIso_hom τ.hom c

end UnitEvaluation

variable (C M) in
/-- Evaluation at the tensor unit sends bimodule functors to central objects. -/
@[expose]
def unitEvaluation : BimoduleFunctor C M ⥤ BimoduleCenter C M where
  obj F := ⟨F.toFunctor.obj (𝟙_ C), F.evaluationHalfBraiding⟩
  map τ := ⟨τ.hom.app (𝟙_ C), fun c ↦ evaluationComparison_map τ c⟩
  map_id F := by ext; rfl
  map_comp τ σ := by ext; rfl

/-- Unit evaluation sends a transformation to its component at the unit. -/
@[simp]
theorem unitEvaluation_map_hom {F G : BimoduleFunctor C M} (τ : F ⟶ G) :
    ((unitEvaluation C M).map τ).hom = τ.hom.app (𝟙_ C) := (rfl)

/-- Unit evaluation retains the value of the original functor. -/
theorem unitEvaluation_obj_obj (F : BimoduleFunctor C M) :
    ((unitEvaluation C M).obj F).obj = F.toFunctor.obj (𝟙_ C) := rfl

/-- Unit evaluation retains the prescribed ENO comparison. -/
theorem unitEvaluation_obj_β (F : BimoduleFunctor C M) (d : C) :
    ((unitEvaluation C M).obj F).halfBraiding.β d = F.evaluationComparison d := rfl

end BimoduleFunctor

namespace BimoduleCenter

variable (C M) in
/-- A central object acts on the regular bimodule, with both native linear structures. -/
@[expose]
noncomputable def toBimoduleFunctor : BimoduleCenter C M ⥤ BimoduleFunctor C M where
  obj Z :=
    { toFunctor := MonoidalLeftAction.actionRight C Z.obj
      leftLinear := MonoidalLeftAction.actionRightLeftLinear (C := C) Z.obj
      rightLinear := Z.actionRightLinear
      mixed := Z.actionRightLinear_mixed }
  map {X Y} f := by
    letI := MonoidalLeftAction.actionRightLeftLinear (C := C) X.obj
    letI := MonoidalLeftAction.actionRightLeftLinear (C := C) Y.obj
    letI := X.actionRightLinear
    letI := Y.actionRightLinear
    refine
      { hom := (MonoidalLeftAction.curriedAction C M).flip.map f.hom
        isLeftLinear := isLeftLinear_curriedAction_flip_map f.hom
        rightLinear := ?_ }
    intro c d
    change μᵣ (MonoidalLeftAction.actionRight C X.obj) c d ≫ (c ⊗ d) ⊴ₗ f.hom =
      (c ⊴ₗ f.hom) ⊵ᵣ d ≫ μᵣ (MonoidalLeftAction.actionRight C Y.obj) c d
    exact X.actionRightLinear_map f c d
  map_id Z := by ext c; simp
  map_comp f g := by ext c; simp

/-- The inverse functor has the prescribed right lineator. -/
theorem toBimoduleFunctor_obj_μᵣ (Z : BimoduleCenter C M) (m d : C) :
    μᵣ ((toBimoduleFunctor C M).obj Z).toFunctor m d =
      (Z.actionRightComparison m d).inv := Z.actionRightLinear_μᵣ m d

/-- The inverse functor has the prescribed right oplax component. -/
theorem toBimoduleFunctor_obj_δᵣ (Z : BimoduleCenter C M) (m d : C) :
    δᵣ ((toBimoduleFunctor C M).obj Z).toFunctor m d =
      (Z.actionRightComparison m d).hom := Z.actionRightLinear_δᵣ m d

/-- A central morphism acts at every component of the inverse functor. -/
@[simp]
theorem toBimoduleFunctor_map_hom_app {X Y : BimoduleCenter C M} (f : X ⟶ Y) (c : C) :
    ((toBimoduleFunctor C M).map f).hom.app c = c ⊴ₗ f.hom := (rfl)

end BimoduleCenter

namespace BimoduleFunctor

variable (F : BimoduleFunctor C M)

/-- The central structure recovered from `F` reconstructs its essential right lineators. -/
theorem evaluationRightComparison_comp_μₗUnitIso (m d : C) :
    (((unitEvaluation C M).obj F).actionRightComparison m d).inv ≫
        (μₗUnitIso F.toFunctor (m ⊗ d)).hom =
      (μₗUnitIso F.toFunctor m).hom ⊵ᵣ d ≫ μᵣ F.toFunctor m d := by
  rw [BimoduleCenter.actionRightComparison_inv, μₗUnitIso_tensor_hom,
    μₗUnitIso_hom_actionRight_μᵣ]
  dsimp only [unitEvaluation, evaluationHalfBraiding]
  simp only [evaluationComparison, Iso.trans_inv, Iso.symm_inv,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.actionHomRight_inv_hom_assoc]

variable (C M) in
/-- The counit is the existing left-linear unit comparison, with its right compatibility. -/
noncomputable def unitEvaluationCounitIso :
    unitEvaluation C M ⋙ BimoduleCenter.toBimoduleFunctor C M ≅ 𝟭 (BimoduleFunctor C M) :=
  NatIso.ofComponents
    (fun F ↦ isoMk
      (F := (BimoduleCenter.toBimoduleFunctor C M).obj ((unitEvaluation C M).obj F))
      (G := F) (μₗUnitNatIso F.toFunctor)
      (he := isLeftLinear_μₗUnitNatIso_hom F.toFunctor) fun m d ↦ by
        rw [BimoduleCenter.toBimoduleFunctor_obj_μᵣ,
          μₗUnitNatIso_hom_app, μₗUnitNatIso_hom_app]
        exact F.evaluationRightComparison_comp_μₗUnitIso m d)
    fun {F G} τ ↦ by
      ext m
      dsimp only [Functor.comp_map, Functor.id_map]
      rw [comp_hom, comp_hom, NatTrans.comp_app, NatTrans.comp_app]
      dsimp only [isoMk]
      erw [BimoduleCenter.toBimoduleFunctor_map_hom_app,
        unitEvaluation_map_hom, μₗUnitNatIso_hom_app, μₗUnitNatIso_hom_app]
      exact actionHomRight_app_comp_μₗUnitIso_hom τ.hom m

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
  rw [BimoduleFunctor.unitEvaluation_obj_β, BimoduleFunctor.evaluationComparison,
    Iso.trans_hom, Iso.symm_hom, hu,
    BimoduleFunctor.μᵣUnitIso_inv, toBimoduleFunctor_obj_δᵣ]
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
    fun {X Y} f ↦ by
      ext
      dsimp only [Functor.id_map, Functor.comp_map]
      rw [comp_hom, comp_hom]
      dsimp only [isoMk]
      erw [BimoduleFunctor.unitEvaluation_map_hom, toBimoduleFunctor_map_hom_app]
      exact (MonoidalLeftAction.actionUnitIso_inv_naturality f.hom).symm

variable (C M) in
/-- Central objects of a native bimodule category are its bimodule functors out of the regular
bimodule. The inverse functor is evaluation at the tensor unit. No rigidity is required. -/
noncomputable def unitEvaluationEquivalence : BimoduleCenter C M ≌ BimoduleFunctor C M :=
  .mk (toBimoduleFunctor C M) (BimoduleFunctor.unitEvaluation C M)
    (unitEvaluationUnitIso C M) (BimoduleFunctor.unitEvaluationCounitIso C M)

end BimoduleCenter

end TauCeti
