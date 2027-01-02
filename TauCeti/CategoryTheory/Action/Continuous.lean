/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Limits of objects with a continuous action

Let `V` be a category with a forgetful functor to topological spaces, and let `G` be a topological
monoid. If `V` has limits of shape `J` and the forgetful functor preserves them, a limit in
`Action V G` of objects with a continuous action of `G` has a continuous action. So
`ContAction V G` has limits of shape `J`, and the inclusion into `Action V G` creates them. This
file also describes the points of pullbacks in `ContAction V G`.

## Main definitions

* `Quiver.Hom.carrierMap`: the continuous map underlying a morphism of `ContAction V G`. It is
  equivariant (`Quiver.Hom.carrierMap_smul`) and determines the morphism
  (`Quiver.Hom.carrierMap_injective`).

## Main results

* `TauCeti.Action.isClosedUnderLimitsOfShape_isContinuous`: if `V` has limits of shape `J` and
  `forget₂ V TopCat` preserves them, the objects of `Action V G` with a continuous action are
  closed under limits of shape `J`.
* `TauCeti.ContAction.hasLimitsOfSize`: if `V` has all limits of a given size and
  `forget₂ V TopCat` preserves them, `ContAction V G` has all limits of this size.
* `CategoryTheory.IsPullback.existsUnique_carrierMap`: if `V` has pullbacks and `forget₂ V TopCat`
  preserves them, the points of a pullback of `f : X ⟶ Z` and `g : Y ⟶ Z` in `ContAction V G` are
  the pairs of points of `X` and `Y` with the same image in `Z`.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w w'

variable {V : Type*} [Category* V] {FV : V → V → Type*} {CV : V → Type*}
  [∀ X Y, FunLike (FV X Y) (CV X) (CV Y)] [ConcreteCategory V FV] [HasForget₂ V TopCat]
  {G : Type*} [Monoid G] [TopologicalSpace G]

namespace TauCeti

variable (V G) in
/-- If `V` has limits of shape `J` and `forget₂ V TopCat` preserves them, then the objects of
`Action V G` with a continuous action are closed under limits of shape `J`. -/
instance Action.isClosedUnderLimitsOfShape_isContinuous (J : Type*) [Category* J]
    [HasLimitsOfShape J V] [PreservesLimitsOfShape J (forget₂ V TopCat)] :
    (Action.isContinuous V G).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    let F := forget₂ (Action V G) TopCat
    have ht : (F.obj X).str = ⨅ j, .induced (F.map (h.π.app j)) (F.obj (h.diag.obj j)).str :=
      TopCat.induced_of_isLimit _
        (isLimitOfPreserves (Action.forget V G ⋙ forget₂ V TopCat) h.isLimit)
    have hc : @ContinuousSMul G (F.obj X) _ _
        (⨅ j, .induced (F.map (h.π.app j)) (F.obj (h.diag.obj j)).str) :=
      continuousSMul_iInf fun j ↦ by
        let p : F.obj X → F.obj (h.diag.obj j) := F.map (h.π.app j)
        let : TopologicalSpace (F.obj X) := .induced p (F.obj (h.diag.obj j)).str
        have := h.prop_diag_obj j
        have hp (g : G) (x : F.obj X) : p (g • x) = g • p x :=
          ConcreteCategory.congr_hom ((((forget₂ V TopCat).mapAction G).map (h.π.app j)).comm g) x
        exact (Topology.IsInducing.induced p).continuousSMul continuous_id (hp _ _)
    rw [← ht] at hc
    exact hc

/-- If `V` has all limits of a given size and `forget₂ V TopCat` preserves them, then
`ContAction V G` has all limits of this size. -/
instance ContAction.hasLimitsOfSize [HasLimitsOfSize.{w, w'} V]
    [PreservesLimitsOfSize.{w, w'} (forget₂ V TopCat)] :
    HasLimitsOfSize.{w, w'} (ContAction V G) where
  has_limits_of_shape _ _ := inferInstance

end TauCeti

namespace Quiver.Hom

/-- The continuous map underlying a morphism of objects with a continuous action. -/
def carrierMap {X Y : ContAction V G} (f : X ⟶ Y) :
    C((forget₂ V TopCat).obj X.obj.V, (forget₂ V TopCat).obj Y.obj.V) :=
  ((forget₂ V TopCat).map f.hom.hom).hom

/-- The defining equation of `carrierMap`. -/
theorem carrierMap_def {X Y : ContAction V G} (f : X ⟶ Y) :
    f.carrierMap = ((forget₂ V TopCat).map f.hom.hom).hom :=
  (rfl)

/-- A morphism of objects with a continuous action is determined by its underlying continuous
map. -/
theorem carrierMap_injective {X Y : ContAction V G} :
    Function.Injective (carrierMap : (X ⟶ Y) → _) := fun f g h ↦ by
  rw [carrierMap_def, carrierMap_def] at h
  exact ObjectProperty.hom_ext _ (Action.Hom.ext ((forget₂ V TopCat).map_injective
    (TopCat.hom_ext h)))

/-- Two morphisms are equal if and only if their underlying continuous maps are equal. -/
@[simp]
theorem carrierMap_inj {X Y : ContAction V G} {f g : X ⟶ Y} :
    f.carrierMap = g.carrierMap ↔ f = g :=
  carrierMap_injective.eq_iff

/-- The continuous map underlying a composite is the composite of the underlying maps. -/
@[simp]
theorem carrierMap_comp {X Y Z : ContAction V G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).carrierMap = g.carrierMap.comp f.carrierMap := by
  simp [carrierMap_def]

/-- The continuous map underlying a morphism is equivariant for the actions of `G` on the
underlying topological spaces. -/
@[simp]
theorem carrierMap_smul {X Y : ContAction V G} (f : X ⟶ Y) (g : G)
    (x : (forget₂ (Action V G) TopCat).obj X.obj) :
    f.carrierMap (g • x) =
      HSMul.hSMul (β := (forget₂ (Action V G) TopCat).obj Y.obj) g (f.carrierMap x) :=
  ConcreteCategory.congr_hom ((((forget₂ V TopCat).mapAction G).map f.hom).comm g) x

end Quiver.Hom

/-- The continuous map underlying an identity morphism is the identity. -/
@[simp]
theorem ContAction.carrierMap_id (X : ContAction V G) :
    Quiver.Hom.carrierMap (𝟙 X) = ContinuousMap.id _ := by
  simp [Quiver.Hom.carrierMap_def]

/-- Pullbacks of objects with a continuous action are computed on underlying sets, if `V` has
pullbacks and `forget₂ V TopCat` preserves them: for a pullback `P` of `f : X ⟶ Z` and
`g : Y ⟶ Z`, each pair of points of `X` and `Y` with the same image in `Z` comes from exactly one
point of `P`. -/
theorem CategoryTheory.IsPullback.existsUnique_carrierMap [HasPullbacks V]
    [PreservesLimitsOfShape WalkingCospan (forget₂ V TopCat)] {P X Y Z : ContAction V G}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback p q f g)
    {x : (forget₂ V TopCat).obj X.obj.V} {y : (forget₂ V TopCat).obj Y.obj.V}
    (hxy : f.carrierMap x = g.carrierMap y) :
    ∃! z, p.carrierMap z = x ∧ q.carrierMap z = y := by
  simp only [Quiver.Hom.carrierMap_def] at hxy ⊢
  have h' := h.map
    (ObjectProperty.ι _ ⋙ Action.forget V G ⋙ forget₂ V TopCat ⋙ forget TopCat)
  obtain ⟨z, hz⟩ := Types.exists_of_isPullback h' x y hxy
  exact ⟨z, hz, fun z' hz' ↦ Types.ext_of_isPullback h' (hz'.1.trans hz.1.symm)
    (hz'.2.trans hz.2.symm)⟩
