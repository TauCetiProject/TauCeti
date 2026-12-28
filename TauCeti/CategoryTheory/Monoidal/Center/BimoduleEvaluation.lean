/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.UnitEvaluation
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Restrictions
public import TauCeti.CategoryTheory.Monoidal.Center.RegularBimodule

/-!
# Unit evaluation for the centre of a bimodule category

The centre of a bimodule category has central structures in the ENO orientation:
the comparison at `c` goes from `c ⊙ₗ m` to `m ⊙ᵣ c`. Both actions are native
Mathlib actions. Their mixed comparison goes from `(c ⊙ₗ m) ⊙ᵣ d` to
`c ⊙ₗ (m ⊙ᵣ d)` and satisfies the two mixed pentagons and unit triangles.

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

/-- An ordinary product action supplies a bimodule action through the native restrictions.
The comparison and every coherence law are the landed product-action data. -/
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
      pentagonLeft := ?_
      pentagonRight := ?_
      unitRight := ?_
      unitLeft := ?_ }
  · intro c c' d d' m m' f h g
    rw [productSecondRight_actionHom_eq, productFirstLeft_actionHom_eq,
      productFirstLeft_actionHom_eq, productSecondRight_actionHom_eq]
    exact productActionCommute_naturality M f g.mop h
  · intro c c' d m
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
  · intro c d d' m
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
  · intro c m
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
  · intro m d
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
def evaluationHalfBraiding : BimoduleHalfBraiding (C := C) (F.toFunctor.obj (𝟙_ C)) where
  β := F.evaluationComparison
  naturality := F.evaluationComparison_naturality
  multiplication := F.evaluationComparison_multiplication
  unitality := F.evaluationComparison_unitality

end UnitEvaluation

end BimoduleFunctor

end TauCeti
