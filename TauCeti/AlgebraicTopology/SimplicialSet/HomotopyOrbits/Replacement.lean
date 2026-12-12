/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Projective cofibrant replacement for simplicial monoid actions

Apply the small object argument to the free actions on boundary inclusions.
These domains are small because the adjunction identifies maps out of a free
action with simplicial maps from its generators, and the forgetful functor
preserves the relevant colimits.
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

/-- Acting on simplicial sets on the left preserves colimits, by cartesian closure. -/
scoped instance preservesColimits_actionLeft (G : SSet.{u}) :
    PreservesColimitsOfSize.{u,u} (actionLeft SSet G) :=
  inferInstanceAs (PreservesColimitsOfSize.{u,u} (tensorLeft G))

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
    let e : coyoneda.obj (Opposite.op ((TauCeti.freeMod G).obj (∂Δ[n] : SSet))) ≅
        Mod.forget G ⋙ coyoneda.obj (Opposite.op (∂Δ[n] : SSet)) :=
      (TauCeti.freeModAdjunction G).compCoyonedaIso.app _
    exact preservesColimit_of_natIso hf.F e.symm

/-- The free boundary inclusions admit the small object argument. -/
instance hasSmallObjectArgument_freeBoundaries :
    (freeBoundaries G).HasSmallObjectArgument.{u} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- Lifting against free boundary inclusions is exactly the underlying trivial
fibration condition. -/
theorem rlp_freeBoundaries :
    (freeBoundaries G).rlp = (monomorphisms SSet).rlp.inverseImage (Mod.forget G) := by
  rw [rlp_monomorphisms]
  ext X Y q
  constructor
  · intro h
    rintro _ _ _ ⟨n⟩
    exact ((TauCeti.freeModAdjunction G).hasLiftingProperty_iff ∂Δ[n].ι q).mp
      (h _ ⟨n⟩)
  · intro h
    rintro _ _ _ ⟨n⟩
    exact ((TauCeti.freeModAdjunction G).hasLiftingProperty_iff ∂Δ[n].ι q).mpr
      (h _ ⟨n⟩)

/-- Functorial projective factorization into a cofibration and a trivial fibration.
The left class is defined by lifting against all underlying trivial fibrations. -/
def factorization :
    ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp.FunctorialFactorizationData
      ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)) := by
  rw [← rlp_freeBoundaries]
  exact SmallObject.functorialFactorizationData (freeBoundaries G) Cardinal.aleph0.{u}

/-- Apply the small object argument to the initial map into each action. -/
def cofibrantReplacement : Mod SSet G ⥤ Mod SSet G where
  obj X := (factorization G).Z.obj (Arrow.mk (initial.to X))
  map {X Y} f := (factorization G).Z.map
    (Arrow.homMk (𝟙 _) f (initialIsInitial.hom_ext _ _))
  map_id X := (factorization G).Z.map_id (Arrow.mk (initial.to X))
  map_comp f g := by
    rw [← Functor.map_comp]
    congr 1

/-- The natural augmentation from the projective cofibrant replacement. -/
def augmentation : cofibrantReplacement G ⟶ 𝟭 _ where
  app X := (factorization G).p.app (Arrow.mk (initial.to X))
  naturality X Y f := (factorization G).p.naturality
    (Arrow.homMk (f := Arrow.mk (initial.to X)) (g := Arrow.mk (initial.to Y))
      (𝟙 _) f (initialIsInitial.hom_ext _ _))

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
