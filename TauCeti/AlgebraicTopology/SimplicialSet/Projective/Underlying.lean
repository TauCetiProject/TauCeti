/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import TauCeti.CategoryTheory.Monoidal.Mod.Cofree
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Underlying maps of projective simplicial actions

The free and cofree module adjunctions relate lifting in simplicial actions to
lifting in simplicial sets. Projective cofibrations have monic underlying maps,
and projective trivial cofibrations have anodyne underlying maps.
-/

public section

open CategoryTheory MonoidalCategory MonObj CartesianMonoidalCategory
open MorphismProperty HomotopicalAlgebra TauCeti
open scoped SSet.modelCategoryQuillen

universe u

namespace SSet.Projective

variable {G : SSet.{u}} [MonObj G] {Q X : Mod SSet G}

/-- Forgetting actions turns projective lifting against `T` into simplicial lifting
against maps whose coinduced maps lie in `T`. -/
theorem llp_hom (q : Q ⟶ X) (T : MorphismProperty SSet.{u})
    (hq : (T.inverseImage (Mod.forget G)).llp q) : (T.inverseImage (ihom G)).llp q.hom :=
  fun _ _ f hf ↦ ((cofreeModAdjunction G).hasLiftingProperty_iff q f).mpr
    (hq ((cofreeMod G).map f) hf)

/-- The underlying map of a projective cofibration is a monomorphism. -/
theorem mono_hom (q : Q ⟶ X)
    (hq : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp q) :
    Mono q.hom := by
  suffices (monomorphisms SSet).rlp.llp q.hom by
    rw [rlp_monomorphisms, modelCategoryQuillen.llp_rlp_I] at this
    exact this
  intro E B p hp
  apply llp_hom q _ hq p
  intro A B' i hi
  have : Mono i := hi
  exact ((ihom.adjunction G).hasLiftingProperty_iff i p).mp
    (hp ((tensorLeft G).map i) (monomorphisms.infer_property _))

/-- The underlying map of a projective trivial cofibration is an anodyne extension. -/
theorem anodyneExtensions_hom (q : Q ⟶ X)
    (hq : ((fibrations SSet).inverseImage (Mod.forget G)).llp q) :
    anodyneExtensions q.hom := by
  intro E B p hp
  apply llp_hom q _ hq p
  change fibrations SSet ((ihom G).map p)
  rw [← fibration_iff] at hp ⊢
  infer_instance

variable (G)

/-- Free actions preserve and reflect left lifting classes detected on underlying maps.
Reflection uses the trivial actions on a test map's source and target. -/
theorem llp_freeMod_map_iff (T : MorphismProperty SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B) :
    (T.inverseImage (Mod.forget G)).llp ((freeMod G).map i) ↔ T.llp i := by
  constructor
  · intro h E Y p hp
    let V : Mod SSet G := { X := E, mod := ModObj.trivialAction G E }
    let W : Mod SSet G := { X := Y, mod := ModObj.trivialAction G Y }
    let f : V ⟶ W := Mod.Hom.mk' p (whiskerLeft_snd G p).symm
    exact ((freeModAdjunction G).hasLiftingProperty_iff i f).mp (h f hp)
  · intro h E Y p hp
    exact ((freeModAdjunction G).hasLiftingProperty_iff i p).mpr (h p.hom hp)

/-- A free module map is a projective cofibration exactly when its generators are monic. -/
theorem llp_freeMod_map_iff_mono {A B : SSet.{u}} (i : A ⟶ B) :
    ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp ((freeMod G).map i) ↔ Mono i := by
  rw [llp_freeMod_map_iff, rlp_monomorphisms, modelCategoryQuillen.llp_rlp_I]

end SSet.Projective
