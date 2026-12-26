/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Linear.Free.Monoidal

/-!
# Braiding on the free linear category

A crossing in a braided category gives a crossing in its linearization. Naturality
extends from individual morphisms to linear combinations in each variable by
`CategoryTheory.Free.naturality_of_embedding`. The two hexagons involve only
embedded morphisms.

As for monoidal quotients in `TauCeti.CategoryTheory.Quotient.Braided`, the canonical
functor is braided and a braided interpretation extends to a braided functor. Thus the
linear extension of a diagram evaluation respects crossings.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace CategoryTheory.Free

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C]

/-- The braiding of the linearization consists of the images of the original crossings. -/
instance instBraidedCategory : BraidedCategory (Free R C) where
  braiding := fun (X Y : C) => (embedding R C).mapIso (β_ X Y)
  -- Across the Free type synonym the braiding and associator are definitionally
  -- the embedded ones. Rewrite the mapped equations where the embedding is explicit.
  braiding_naturality_right := fun (X : C) {_ _} f => by
    refine naturality_of_embedding R (F := tensorLeft ((embedding R C).obj X))
      (G := tensorRight ((embedding R C).obj X))
      (fun Y => (embedding R C).map (β_ X Y).hom) ?_ f
    intro Y Z g
    have h := congrArg (embedding R C).map (braiding_naturality_right X g)
    simp only [Functor.map_comp, embedding_map_whiskerLeft, embedding_map_whiskerRight] at h
    exact h
  braiding_naturality_left := fun {_ _} f (Z : C) => by
    refine naturality_of_embedding R (F := tensorRight ((embedding R C).obj Z))
      (G := tensorLeft ((embedding R C).obj Z))
      (fun X => (embedding R C).map (β_ X Z).hom) ?_ f
    intro X Y g
    have h := congrArg (embedding R C).map (braiding_naturality_left g Z)
    simp only [Functor.map_comp, embedding_map_whiskerLeft, embedding_map_whiskerRight] at h
    exact h
  hexagon_forward := fun (X Y Z : C) => by
    have h := congrArg (embedding R C).map (BraidedCategory.hexagon_forward X Y Z)
    simp only [Functor.map_comp, embedding_map_whiskerLeft, embedding_map_whiskerRight] at h
    exact h
  hexagon_reverse := fun (X Y Z : C) => by
    have h := congrArg (embedding R C).map (BraidedCategory.hexagon_reverse X Y Z)
    simp only [Functor.map_comp, embedding_map_whiskerLeft, embedding_map_whiskerRight] at h
    exact h

-- As for the associator, these equations overlap with the simp normal form
-- `Finsupp.single f 1` of the image of a morphism.

/-- The embedding carries the braiding to the braiding. -/
theorem embedding_map_braiding_hom (X Y : C) :
    (embedding R C).map (β_ X Y).hom =
      (β_ ((embedding R C).obj X) ((embedding R C).obj Y)).hom := (rfl)

/-- The embedding carries the inverse braiding to the inverse braiding. -/
theorem embedding_map_braiding_inv (X Y : C) :
    (embedding R C).map (β_ X Y).inv =
      (β_ ((embedding R C).obj X) ((embedding R C).obj Y)).inv := (rfl)

/-- The monoidal embedding into the linearization is braided. -/
instance instBraidedEmbedding : (embedding R C).Braided where
  braided X Y := (Category.id_comp ((embedding R C).map (β_ X Y).hom)).trans
    (Category.comp_id _).symm

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear R D] [BraidedCategory D] (F : C ⥤ D)

/-- Linear extension preserves lax braided functors. -/
instance instLaxBraidedLift [F.LaxBraided] : (lift R F).LaxBraided where
  braided := fun (X Y : C) => by
    -- The lift has the object map and tensorator of F, and the crossing is the
    -- single term with coefficient one. Only its image under the lift needs computing.
    have h := (lift_map_single R F (β_ X Y).hom 1).trans (one_smul R _)
    exact (congrArg (Functor.LaxMonoidal.μ F X Y ≫ ·) h).trans
      (Functor.LaxBraided.braided (F := F) X Y)

/-- Linear extension preserves strong braided functors. -/
instance instBraidedLift [F.Braided] : (lift R F).Braided where
  __ := instMonoidalLift R F
  __ := instLaxBraidedLift F

end Braided

/-- A symmetric braiding remains symmetric under linearization. -/
instance instSymmetricCategory [SymmetricCategory C] : SymmetricCategory (Free R C) where
  symmetry := fun (X Y : C) => by
    have h := congrArg (embedding R C).map (SymmetricCategory.symmetry X Y)
    rw [Functor.map_comp, Functor.map_id] at h
    -- Each embedded crossing is definitionally the braiding of Free R C.
    exact h

end CategoryTheory.Free
