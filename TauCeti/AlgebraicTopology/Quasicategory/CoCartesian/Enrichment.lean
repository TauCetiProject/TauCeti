/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
public import TauCeti.AlgebraicTopology.SimplicialCategory.Core
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# The quasicategory of coCartesian fibrations

Over a simplicial set `B`, the relative functors preserving coCartesian edges form
mapping quasicategories. Restricting the enrichment to their cores gives a locally
Kan simplicial category and hence a quasicategory by the coherent nerve.

The mapping space out of the identity fibration is the core of the coCartesian
section quasicategory.

## References

* J. Lurie, *Higher Topos Theory*, §§3.1.3, 3.3.2 and 3.3.3.
-/

public section

open CategoryTheory EnrichedCategory SimplicialCategory Simplicial MonoidalCategory

universe u

namespace SSet

/-- A coCartesian fibration over `B`, with its total simplicial set. -/
structure CoCartesianFibration.Over (B : SSet.{u}) where
  /-- The total simplicial set. -/
  total : SSet.{u}
  /-- The projection to the given base. -/
  proj : total ⟶ B
  /-- The projection is a coCartesian fibration. -/
  [isCoCartesian : CoCartesianFibration proj]

namespace CoCartesianFibration.Over

attribute [instance] isCoCartesian

variable {B : SSet.{u}}

/-- Relative functors preserving coCartesian edges, with all relative natural
transformations, give an enrichment in quasicategories. -/
instance : EnrichedCategory SSet.{u} (Over B) where
  Hom X Y := coCartesianFunctors X.proj Y.proj
  id X := coCartesianFunctors.id X.proj
  comp X Y Z := coCartesianFunctors.comp X.proj Y.proj Z.proj
  id_comp X Y := coCartesianFunctors.id_comp X.proj Y.proj
  comp_id X Y := coCartesianFunctors.comp_id X.proj Y.proj
  assoc X Y Z W := coCartesianFunctors.assoc X.proj Y.proj Z.proj W.proj

instance quasicategory_eHom (X Y : Over B) : Quasicategory (X ⟶[SSet] Y) :=
  coCartesianFunctors.quasicategory

end CoCartesianFibration.Over

/-- The locally Kan simplicial category of coCartesian fibrations over `B`. -/
abbrev CoCartesianFibrationΔ (B : SSet.{u}) :=
  ForgetEnrichment SSet (TransportEnrichment coreFunctor.{u} (CoCartesianFibration.Over B))

/-- The coherent nerve of the simplicial category of coCartesian fibrations over `B`. -/
noncomputable abbrev coCartesianFibrations (B : SSet.{u}) : SSet.{u + 1} :=
  SimplicialNerve (CoCartesianFibrationΔ B)

namespace CoCartesianFibrationΔ

variable {B : SSet.{u}}

/-- Forget the core enrichment, leaving the fibration over `B`. -/
abbrev toOver (X : CoCartesianFibrationΔ B) : CoCartesianFibration.Over B := X

/-- Regard a coCartesian fibration as an object of the locally Kan simplicial category. -/
abbrev of (X : CoCartesianFibration.Over B) : CoCartesianFibrationΔ B := X

/-- Mapping spaces are cores of relative functor quasicategories. -/
lemma sHom_eq (X Y : CoCartesianFibrationΔ B) :
    sHom X Y = (coCartesianFunctors X.toOver.proj Y.toOver.proj : SSet).core :=
  rfl

instance (X Y : CoCartesianFibrationΔ B) : KanComplex (sHom X Y) := by
  rw [sHom_eq]
  infer_instance

/-- The enriched identity is the coCartesian identity functor. -/
@[simp, reassoc]
lemma eId_ι (X : CoCartesianFibrationΔ B) :
    eId SSet X ≫ (coCartesianFunctors X.toOver.proj X.toOver.proj : SSet).core.ι =
      coCartesianFunctors.id X.toOver.proj :=
  coreFunctor.eId_ι (CoCartesianFibration.Over B) X

/-- The enriched composition is composition of coCartesian functors restricted to cores. -/
@[simp, reassoc]
lemma eComp_ι (X Y Z : CoCartesianFibrationΔ B) :
    eComp SSet X Y Z ≫ (coCartesianFunctors X.toOver.proj Z.toOver.proj : SSet).core.ι =
      ((coCartesianFunctors X.toOver.proj Y.toOver.proj : SSet).core.ι ⊗ₘ
        (coCartesianFunctors Y.toOver.proj Z.toOver.proj : SSet).core.ι) ≫
          coCartesianFunctors.comp X.toOver.proj Y.toOver.proj Z.toOver.proj :=
  coreFunctor.eComp_ι (CoCartesianFibration.Over B) X Y Z

/-- The mapping space from the identity fibration is the core of the quasicategory
of coCartesian sections. -/
lemma sHom_id_left (Y : CoCartesianFibrationΔ B) :
    sHom (of (B := B) ⟨B, 𝟙 B⟩) Y = (coCartesianSections Y.toOver.proj : SSet).core := by
  rw [sHom_eq]
  -- The underlying projection of the identity fibration is definitionally 𝟙 B.
  change ((coCartesianFunctors (𝟙 B) Y.toOver.proj : SSet).core : SSet) = _
  rw [coCartesianFunctors_id_left]

end CoCartesianFibrationΔ

/-- The coherent nerve of coCartesian fibrations is a quasicategory. -/
theorem coCartesianFibrations.quasicategory (B : SSet.{u}) :
    Quasicategory (coCartesianFibrations B) :=
  inferInstance

/-- The vertices of the coherent nerve are coCartesian fibrations over `B`. -/
noncomputable abbrev coCartesianFibrations.vertexEquiv (B : SSet.{u}) :
    coCartesianFibrations B _⦋0⦌ ≃ CoCartesianFibration.Over B :=
  SimplicialNerve.vertexEquiv (CoCartesianFibrationΔ B)

/-- Edges of the coherent nerve are maps over the base preserving coCartesian edges. -/
noncomputable def coCartesianFibrations.edgeEquiv {B : SSet.{u}}
    (X Y : CoCartesianFibration.Over B) :
    (coCartesianFibrations B).Edge ((vertexEquiv B).symm X) ((vertexEquiv B).symm Y) ≃
      {f : {f : X.total ⟶ Y.total // f ≫ Y.proj = X.proj} //
        ∀ ⦃x y : X.total _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian X.proj →
          (e.map f.val).IsCoCartesian Y.proj} :=
  (SimplicialNerve.homEquiv (x := CoCartesianFibrationΔ.of X)
    (y := CoCartesianFibrationΔ.of Y)).trans <|
      (homEquiv' _ _).trans <| (Equiv.subtypeUnivEquiv (fun _ ↦ mem_core_obj_zero _)).trans
        coCartesianFunctors.obj₀Equiv

namespace coCartesianFibrations

variable {B : SSet.{u}} (X Y : CoCartesianFibration.Over B)

/-- An edge determines the relative functor given by the corresponding mapping vertex. -/
@[simp]
lemma edgeEquiv_apply (e : (coCartesianFibrations B).Edge
    ((vertexEquiv B).symm X) ((vertexEquiv B).symm Y)) :
    edgeEquiv X Y e = coCartesianFunctors.obj₀Equiv
      ((homEquiv' (CoCartesianFibrationΔ.of X) (CoCartesianFibrationΔ.of Y))
        (SimplicialNerve.homEquiv e)).val :=
  (rfl)

/-- The edge associated to a relative functor has that functor as mapping vertex. -/
@[simp]
lemma homEquiv_edgeEquiv_symm
    (f : {f : {f : X.total ⟶ Y.total // f ≫ Y.proj = X.proj} //
      ∀ ⦃x y : X.total _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian X.proj →
        (e.map f.val).IsCoCartesian Y.proj}) :
    ((homEquiv' (CoCartesianFibrationΔ.of X) (CoCartesianFibrationΔ.of Y))
      (SimplicialNerve.homEquiv ((edgeEquiv X Y).symm f))).val =
        coCartesianFunctors.obj₀Equiv.symm f := by
  apply coCartesianFunctors.obj₀Equiv.injective
  rw [← edgeEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end coCartesianFibrations

end SSet
