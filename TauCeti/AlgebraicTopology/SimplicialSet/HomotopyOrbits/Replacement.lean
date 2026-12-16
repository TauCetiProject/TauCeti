/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Action
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Presentable.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Action.Colimits
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Projective cofibrant replacement for simplicial monoid actions

Apply the small object argument to the free actions on boundary inclusions.
These domains are small because the adjunction identifies maps out of a free
action with simplicial maps from its generators, and the forgetful functor
preserves the relevant colimits.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Chapter V, Section 2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace SSet.Projective

variable (G : SSet.{u}) [MonObj G]

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- The projective generating cofibrations are the free actions on boundary inclusions. -/
def freeBoundaries : MorphismProperty (Mod SSet G) :=
  .ofHoms (fun n ↦ (TauCeti.freeMod G).map ∂Δ[n].ι)

/-- The projective generating cofibrations form a small family. -/
instance isSmall_freeBoundaries : (freeBoundaries G).IsSmall.{u} :=
  isSmall_ofHoms _

/-- The free boundary inclusions allow the small object argument with countable stages. -/
instance isCardinalForSmallObjectArgument_freeBoundaries :
    (freeBoundaries G).IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    obtain ⟨n⟩ := hi
    have : IsFinitelyPresentable.{u} (∂Δ[n] : SSet.{u}) := by infer_instance
    have : (Mod.forget (D := SSet.{u}) G).IsCardinalAccessible Cardinal.aleph0.{u} :=
      { preservesColimitOfShape J _ _ := by infer_instance }
    have : IsFinitelyPresentable.{u} ((TauCeti.freeMod G).obj (∂Δ[n] : SSet)) :=
      (TauCeti.freeModAdjunction G).isCardinalPresentable_leftAdjoint_obj _ _
    infer_instance

/-- The free boundary inclusions admit the small object argument. -/
instance hasSmallObjectArgument_freeBoundaries :
    (freeBoundaries G).HasSmallObjectArgument.{u} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- Lifting against free boundary inclusions is exactly the underlying trivial
fibration condition. -/
theorem rlp_freeBoundaries :
    (freeBoundaries G).rlp = (monomorphisms SSet).rlp.inverseImage (Mod.forget G) := by
  rw [rlp_monomorphisms, ← (TauCeti.freeModAdjunction G).rlp_strictMap,
    modelCategoryQuillen.I, strictMap_ofHoms, freeBoundaries]

/-- Functorial projective factorization into a cofibration and a trivial fibration.
The left class is defined by lifting against all underlying trivial fibrations. -/
def factorization :
    ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp.FunctorialFactorizationData
      ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)) :=
  (SmallObject.functorialFactorizationData (freeBoundaries G) Cardinal.aleph0.{u}).ofLE
    (by rw [rlp_freeBoundaries]) (rlp_freeBoundaries G).le

/-- Send each action to the unique arrow into it from the initial action. -/
def initialArrow : Mod SSet G ⥤ CategoryTheory.Arrow (Mod SSet G) where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (initialIsInitial.hom_ext _ _)
  map_comp f g := by ext <;> simp

/-- Apply the small object argument to the initial map into each action. -/
def cofibrantReplacement : Mod SSet G ⥤ Mod SSet G :=
  initialArrow G ⋙ (factorization G).Z

/-- The natural augmentation from the projective cofibrant replacement. -/
def augmentation : cofibrantReplacement G ⟶ 𝟭 _ where
  app X := (factorization G).p.app (Arrow.mk (initial.to X))
  naturality _ _ f := (factorization G).p.naturality ((initialArrow G).map f)

/-- The replacement is projectively cofibrant. -/
theorem llp_initial_to_cofibrantReplacement (X : Mod SSet G) :
    ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp
      (initial.to ((cofibrantReplacement G).obj X)) := by
  have he : initial.to ((cofibrantReplacement G).obj X) =
      (factorization G).i.app (Arrow.mk (initial.to X)) := initialIsInitial.hom_ext _ _
  rw [he]
  exact (factorization G).hi _

/-- The augmentation is an underlying trivial fibration. -/
theorem rlp_monomorphisms_augmentation (X : Mod SSet G) :
    (monomorphisms SSet).rlp ((augmentation G).app X).hom :=
  (factorization G).hp (Arrow.mk (initial.to X))

end SSet.Projective
