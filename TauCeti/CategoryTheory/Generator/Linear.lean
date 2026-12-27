/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness detected by a generator

A detector `G` in a linear category with pullbacks detects the order on subobjects of `X`
through the submodules of `G ⟶ X` consisting of maps factoring through each subobject.
Thus chain conditions on this single module imply the corresponding chain conditions
on `X`. In an abelian category every separator is a detector, so one can test finiteness
using a single projective generator.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {G : C}

/-- If the modules of maps from a separator to `X` and `Y` are finite over a Noetherian
base, then so is the module of maps from `X` to `Y`. -/
theorem IsSeparator.finite_hom (hG : IsSeparator G) (R : Type*) [CommRing R]
    [Linear R C] [IsNoetherianRing R] (X Y : C)
    [Module.Finite R (G ⟶ X)] [Module.Finite R (G ⟶ Y)] : Module.Finite R (X ⟶ Y) := by
  apply Module.Finite.of_injective (Linear.comp (S := R) G X Y).flip
  exact fun f g h ↦ hG.def f g fun u ↦ DFunLike.congr_fun h u

namespace IsDetector

variable [HasPullbacks C] (hG : IsDetector G) (R : Type*) [Semiring R] [Linear R C]

include hG

/-- The subobject order is detected by inclusion of the submodules of maps from a
detector factoring through each subobject. -/
theorem range_rightComp_le_iff {X : C} (S T : Subobject X) :
    LinearMap.range (Linear.rightComp R G S.arrow) ≤
      LinearMap.range (Linear.rightComp R G T.arrow) ↔ S ≤ T := by
  constructor
  · intro h
    apply inf_eq_left.mp
    apply Subobject.inf_eq_of_isDetecting hG
    rintro _ ⟨⟨⟩⟩ f hf
    exact (Subobject.factors_iff _ _).2 (h ((Subobject.factors_iff _ _).1 hf))
  · intro h f hf
    exact (Subobject.factors_iff _ _).1 (Subobject.factors_of_le _ h
      ((Subobject.factors_iff _ _).2 hf))

/-- An object is Artinian if the module of maps to it from a detector is Artinian. -/
theorem isArtinianObject (X : C) [IsArtinian R (G ⟶ X)] : IsArtinianObject X :=
  (CategoryTheory.isArtinianObject.is_iff X).2
    (OrderEmbedding.ofMapLEIff _ (hG.range_rightComp_le_iff R (X := X))).wellFoundedLT

/-- An object is Noetherian if the module of maps to it from a detector is Noetherian. -/
theorem isNoetherianObject (X : C) [IsNoetherian R (G ⟶ X)] : IsNoetherianObject X :=
  (CategoryTheory.isNoetherianObject.is_iff X).2
    (OrderEmbedding.ofMapLEIff _ (hG.range_rightComp_le_iff R (X := X))).strictMono.wellFoundedGT

end IsDetector

end CategoryTheory
