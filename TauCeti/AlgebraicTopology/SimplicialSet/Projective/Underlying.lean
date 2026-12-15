/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import TauCeti.CategoryTheory.Monoidal.Mod.Cofree
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Lifting
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Underlying maps of projective simplicial actions

A projective cofibration lifts on the left against every module map whose
underlying map is a trivial fibration, i.e. has the right lifting property
against all monomorphisms. A projective trivial cofibration lifts on the left
against every module map whose underlying map is a Kan fibration.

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

/-- The underlying map of a projective cofibration is a monomorphism. -/
theorem mono_hom (q : Q ⟶ X)
    (hq : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp q) :
    Mono q.hom := by
  suffices (monomorphisms SSet).rlp.llp q.hom by
    rw [rlp_monomorphisms, modelCategoryQuillen.llp_rlp_I] at this
    exact this
  intro E B p hp
  apply llp_inverseImage_ihom_hom_of_llp G q _ hq p
  rw [← (ihom.adjunction G).rlp_strictMap]
  rintro _ _ _ ⟨hi⟩
  rw [monomorphisms.iff] at hi
  exact hp _ (monomorphisms.infer_property _)

/-- The underlying map of a projective trivial cofibration is an anodyne extension. -/
theorem anodyneExtensions_hom (q : Q ⟶ X)
    (hq : ((fibrations SSet).inverseImage (Mod.forget G)).llp q) :
    anodyneExtensions q.hom := by
  intro E B p hp
  apply llp_inverseImage_ihom_hom_of_llp G q _ hq p
  rw [inverseImage_iff]
  rw [← fibration_iff] at hp ⊢
  infer_instance

variable (G)

/-- A free module map is a projective cofibration exactly when its generators are monic. -/
theorem llp_freeMod_map_iff_mono {A B : SSet.{u}} (i : A ⟶ B) :
    ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp ((freeMod G).map i) ↔ Mono i := by
  rw [llp_freeMod_map_iff, rlp_monomorphisms, modelCategoryQuillen.llp_rlp_I]

end SSet.Projective
