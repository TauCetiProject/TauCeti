/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Light.Monoidal
public import TauCeti.Condensed.Light.NullSequence.Basic

import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Condensed.Light.Monoidal
import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# Families of pointed maps acting on the null-sequence module

A continuous family `φ : S × ℕ∪{∞} → ℕ∪{∞}` of self-maps of the convergent sequence, each fixing
the limit point, reindexes null sequences: a null sequence `(b_n)` in a family over `S` becomes the
family of null sequences `(b_{φ(s, m)})_m`, with `b_∞ = 0`. On the null-sequence module this is a
map `nullSeqFamilyMap R φ : nullSeq R ⊗ R[S] ⟶ nullSeq R`, characterized by its composite with
the canonical quotient `nullSeqFamilyQuotient R S : R[S × ℕ∪{∞}] ⟶ nullSeq R ⊗ R[S]`
(`nullSeqFamilyMap_spec`).

The map `nullSeqHeadFamily R S : R[S] ⟶ nullSeq R ⊗ R[S]` is the family of first unit
vectors, induced by `s ↦ (s, 0)`. Precomposing a family of null sequences with it reads off the
first term of each sequence.

These operations serve computations with the null-sequence summability test of Rodríguez
Camargo, *Notes on Solid Geometry*, Definition 3.2.1, in families over light profinite sets.
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory LightCondensed

namespace TauCeti

variable (R : Type u) [CommRing R] {S : LightProfinite.{u}}

/-- Reindexing of null sequences along a family of self-maps `φ` of the convergent sequence
parametrized by a light profinite set `S`. It is meaningful when every `φ(s, -)` fixes the limit
point; see `nullSeqFamilyMap_spec`. -/
noncomputable def nullSeqFamilyMap (φ : S ⊗ liftedSequence.{u} ⟶ liftedSequence.{u}) :
    nullSeq R ⊗ (free R).obj S.toCondensed ⟶ nullSeq R :=
  (β_ _ _).hom ≫
    (free R).obj S.toCondensed ◁ (reducedLightFreeRetract R (Under.mk inftyPoint)).i ≫
    Functor.LaxMonoidal.μ (lightProfiniteToLightCondSet ⋙ free R) S liftedSequence ≫
    (lightProfiniteToLightCondSet ⋙ free R).map φ ≫ (toReducedLightFree R).app (Under.mk inftyPoint)

variable (S) in
/-- The canonical quotient `R[S × ℕ∪{∞}] ⟶ nullSeq R ⊗ R[S]`, collapsing the copy of `S` over the
limit point. -/
noncomputable def nullSeqFamilyQuotient :
    (lightProfiniteToLightCondSet ⋙ free R).obj (S ⊗ liftedSequence.{u}) ⟶
      nullSeq R ⊗ (free R).obj S.toCondensed :=
  (Functor.Monoidal.μIso (lightProfiniteToLightCondSet ⋙ free R) S liftedSequence.{u}).inv ≫
    (free R).obj S.toCondensed ◁ (toReducedLightFree R).app (Under.mk inftyPoint) ≫
    (β_ (nullSeq R) ((free R).obj S.toCondensed)).inv

variable (S) in
/-- The canonical quotient is the inverse of the monoidal structure map, followed by the quotient
onto the null-sequence module in the second factor and the braiding. -/
lemma nullSeqFamilyQuotient_def :
    nullSeqFamilyQuotient R S =
      (Functor.Monoidal.μIso (lightProfiniteToLightCondSet ⋙ free R) S liftedSequence.{u}).inv ≫
        (free R).obj S.toCondensed ◁ (toReducedLightFree R).app (Under.mk inftyPoint) ≫
        (β_ (nullSeq R) ((free R).obj S.toCondensed)).inv := (rfl)

/-- On the free module of `S × ℕ∪{∞}`, reindexing along a family of pointed self-maps is the free
map of the family followed by the canonical quotient. -/
@[reassoc]
lemma nullSeqFamilyMap_spec (φ : S ⊗ liftedSequence.{u} ⟶ liftedSequence.{u})
    (hφ : ∀ x, φ (x, sequenceInfty) = sequenceInfty) :
    nullSeqFamilyQuotient R S ≫ nullSeqFamilyMap R φ =
      (lightProfiniteToLightCondSet ⋙ free R).map φ ≫
        (toReducedLightFree R).app (Under.mk inftyPoint) := by
  let F := lightProfiniteToLightCondSet ⋙ free R
  let t := (CompHausLike.isTerminalPUnit (P := fun S ↦
    TotallyDisconnectedSpace S ∧ SecondCountableTopology S)).from liftedSequence.{u}
  -- The family sends the marked copy of `S` to the limit point, which the quotient kills.
  have h₀ : S ◁ (t ≫ inftyPoint) ≫ φ =
      (CompHausLike.isTerminalPUnit (P := fun S ↦
        TotallyDisconnectedSpace S ∧ SecondCountableTopology S)).from _ ≫ inftyPoint := by
    ext p
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, inftyPoint_apply]
    -- The carrier of `S ⊗ liftedSequence` is the product type only up to unfolding.
    erw [LightProfinite.whiskerLeft_apply S (t ≫ inftyPoint) p.1 p.2]
    rw [ConcreteCategory.comp_apply, inftyPoint_apply]
    exact hφ p.1
  have h₁ : F.obj S ◁ F.map (t ≫ inftyPoint) ≫ Functor.LaxMonoidal.μ F S liftedSequence ≫
      F.map φ ≫ (toReducedLightFree R).app (Under.mk inftyPoint) = 0 := by
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc, h₀, F.map_comp_assoc]
    -- `F.map` is the free map of the underlying condensed map up to unfolding the composite.
    erw [free_map_comp_toReducedLightFree R (Under.mk inftyPoint)]
    rw [comp_zero, comp_zero]
  rw [nullSeqFamilyQuotient, assoc, assoc, Functor.Monoidal.μIso_inv, nullSeqFamilyMap,
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
  -- The retraction formula is stated with the components of `Under.mk inftyPoint` unfolded.
  erw [toReducedLightFree_comp_reducedLightFreeRetract_i]
  rw [whiskerLeft_sub, Preadditive.sub_comp, Preadditive.comp_sub]
  -- The whiskering is by `(free R).obj S.toCondensed` and the maps live over
  -- `(Under.mk inftyPoint).right`, while `h₁` is stated with `F.obj S` and `liftedSequence`; these
  -- agree only up to unfolding the composite functor `F` and the `Under.mk` projection.
  erw [whiskerLeft_id, id_comp, ← Functor.map_comp, h₁]
  rw [comp_zero, sub_zero, Functor.Monoidal.δ_μ_assoc]

variable (S) in
/-- The family of first unit vectors of the null-sequence module, parametrized by `S`. -/
noncomputable def nullSeqHeadFamily :
    (free R).obj S.toCondensed ⟶ nullSeq R ⊗ (free R).obj S.toCondensed :=
  (lightProfiniteToLightCondSet ⋙ free R).map
      (CartesianMonoidalCategory.lift (𝟙 S) (CompHausLike.const S (sequencePoint 0))) ≫
    nullSeqFamilyQuotient R S

variable (S) in
/-- The family of first unit vectors is induced by `s ↦ (s, 0)`, followed by the canonical
quotient. -/
lemma nullSeqHeadFamily_def :
    nullSeqHeadFamily R S =
      (lightProfiniteToLightCondSet ⋙ free R).map
          (CartesianMonoidalCategory.lift (𝟙 S) (CompHausLike.const S (sequencePoint 0))) ≫
        nullSeqFamilyQuotient R S := (rfl)

end TauCeti
