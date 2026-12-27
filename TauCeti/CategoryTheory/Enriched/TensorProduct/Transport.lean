/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Enriched.Basic
public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic

/-!
# Enrichment change of base and tensor products

The lax tensorator compares the tensor product after changing enrichment coefficients with
change of coefficients of the tensor product. For invertible chosen tensorators this comparison
has an inverse enriched functor.

The direction follows Eilenberg and Kelly, *Closed Categories* (1966), Chapter III §3,
pp. 519–520, equations (3.7)–(3.8). Their symmetric monoidal setting is generalized here to
braided categories using Mathlib's lax braided middle-four interchange law.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace TauCeti

universe w v w' v' u₁ u₂

@[reassoc]
private theorem unit_pair {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {W : Type v'} [Category.{w'} W] [MonoidalCategory W]
    (F : V ⥤ W) [F.LaxMonoidal] :
    (λ_ (𝟙_ W)).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ V) (𝟙_ V) =
      ε F ≫ F.map (λ_ (𝟙_ V)).inv := by
  rw [tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, left_unitality_inv]

section Lax

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {W : Type v'} [Category.{w'} W] [MonoidalCategory W]
  {C : Type u₁} {D : Type u₂} (F : V ⥤ W) [F.LaxMonoidal]

/-- The tensor comparison pairs the underlying objects. -/
def enrichedTensorComparisonObj (x : TransportEnrichment F C × TransportEnrichment F D) :
    TransportEnrichment F (C × D) :=
  (x.1, x.2)

/-- The inverse comparison pairs the underlying objects. -/
def enrichedTensorComparisonInverseObj (x : TransportEnrichment F (C × D)) :
    TransportEnrichment F C × TransportEnrichment F D :=
  (x.1, x.2)

variable [BraidedCategory V] [BraidedCategory W]
  [EnrichedCategory V C] [EnrichedCategory V D]

/-- The comparison hom map is the chosen lax tensorator of the original hom objects. -/
def enrichedTensorComparisonMap (x y : TransportEnrichment F C × TransportEnrichment F D) :
    (x ⟶[W] y) ⟶ (enrichedTensorComparisonObj F x ⟶[W] enrichedTensorComparisonObj F y) :=
  μ F (EnrichedCategory.Hom (V := V) (C := C) x.1 y.1)
    (EnrichedCategory.Hom (V := V) (C := D) x.2 y.2)

end Lax

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  {W : Type v'} [Category.{w'} W] [MonoidalCategory W] [BraidedCategory W]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
  (F : V ⥤ W) [F.LaxBraided]

/-- Compare the tensor of the changed enrichments with the change of the tensor enrichment.
The hom map is the chosen lax tensorator on the original hom objects. -/
def enrichedTensorComparison :
    EnrichedFunctor W (TransportEnrichment F C × TransportEnrichment F D)
      (TransportEnrichment F (C × D)) where
  obj := enrichedTensorComparisonObj F
  map := enrichedTensorComparisonMap F
  map_id x := by
    rw [eId_tensor_eq, TransportEnrichment.eId_eq, TransportEnrichment.eId_eq,
      TransportEnrichment.eId_eq, Category.assoc]
    change (λ_ (𝟙_ W)).inv ≫
        ((ε F ≫ F.map (eId V (C := C) x.1)) ⊗ₘ
          (ε F ≫ F.map (eId V (C := D) x.2))) ≫ _ =
      ε F ≫ F.map (eId V (C := C × D) (x.1, x.2))
    rw [eId_tensor_eq, F.map_comp, enrichedTensorComparisonMap, ← tensorHom_comp_tensorHom_assoc,
      μ_natural, unit_pair_assoc]
  map_comp x y z := by
    let A := EnrichedCategory.Hom (V := V) (C := C) x.1 y.1
    let B := EnrichedCategory.Hom (V := V) (C := D) x.2 y.2
    let A' := EnrichedCategory.Hom (V := V) (C := C) y.1 z.1
    let B' := EnrichedCategory.Hom (V := V) (C := D) y.2 z.2
    change (tensorμ (F.obj A) (F.obj B) (F.obj A') (F.obj B') ≫
        ((μ F A A' ≫ F.map (eComp V (C := C) x.1 y.1 z.1)) ⊗ₘ
          (μ F B B' ≫ F.map (eComp V (C := D) x.2 y.2 z.2)))) ≫
        μ F _ _ =
      (μ F A B ⊗ₘ μ F A' B') ≫ μ F (A ⊗ B) (A' ⊗ B') ≫
        F.map (tensorμ A B A' B' ≫
          (eComp V (C := C) x.1 y.1 z.1 ⊗ₘ eComp V (C := D) x.2 y.2 z.2))
    rw [F.map_comp]
    simp only [Category.assoc]
    rw [← tensorHom_comp_tensorHom_assoc, μ_natural,
      tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc]

/-- On hom objects the tensor comparison is exactly the chosen lax tensorator. -/
@[simp]
lemma enrichedTensorComparison_map
    (x y : TransportEnrichment F C × TransportEnrichment F D) :
    (enrichedTensorComparison F).map x y =
      μ F (EnrichedCategory.Hom (V := V) (C := C) x.1 y.1)
        (EnrichedCategory.Hom (V := V) (C := D) x.2 y.2) :=
  rfl

instance enrichedTensorComparison_map_isIso [hμ : ∀ A B : V, IsIso (μ F A B)]
    (x y : TransportEnrichment F C × TransportEnrichment F D) :
    IsIso ((enrichedTensorComparison F).map x y) := by
  rw [enrichedTensorComparison_map]
  exact hμ _ _

section Inverse

variable [hcomp : ∀ x y : TransportEnrichment F C × TransportEnrichment F D,
  IsIso ((enrichedTensorComparison F).map x y)]

/-- Inverse of the tensor comparison when the chosen lax tensorators are invertible. This uses
`EnrichedFunctor.lift`, so the inverse preserves enriched identities and composition. -/
noncomputable def enrichedTensorComparisonInverse :
    EnrichedFunctor W (TransportEnrichment F (C × D))
      (TransportEnrichment F C × TransportEnrichment F D) :=
  EnrichedFunctor.lift (enrichedTensorComparison F)
    (EnrichedFunctor.id W (TransportEnrichment F (C × D)))
    (enrichedTensorComparisonInverseObj F) (fun _ ↦ rfl)

/-- The inverse functor has the prescribed underlying object map. -/
@[simp]
lemma enrichedTensorComparisonInverse_obj (x : TransportEnrichment F (C × D)) :
    (enrichedTensorComparisonInverse F).obj x = enrichedTensorComparisonInverseObj F x :=
  EnrichedFunctor.lift_obj _ _ _ _ _

/-- The inverse hom map is the inverse chosen tensorator, with its object identification. -/
lemma enrichedTensorComparisonInverse_map (x y : TransportEnrichment F (C × D)) :
    (enrichedTensorComparisonInverse F).map x y =
      inv ((enrichedTensorComparison F).map (enrichedTensorComparisonInverseObj F x)
        (enrichedTensorComparisonInverseObj F y)) (I := hcomp _ _) ≫
        eqToHom (by rw [enrichedTensorComparisonInverse_obj,
          enrichedTensorComparisonInverse_obj]) := by
  have h := EnrichedFunctor.lift_map (enrichedTensorComparison F)
    (EnrichedFunctor.id W (TransportEnrichment F (C × D)))
    (enrichedTensorComparisonInverseObj F) (fun _ ↦ rfl) x y
  change (enrichedTensorComparisonInverse F).map x y =
    𝟙 _ ≫ eqToHom (X := x ⟶[W] y) (Y := x ⟶[W] y) rfl ≫
      inv ((enrichedTensorComparison F).map (enrichedTensorComparisonInverseObj F x)
        (enrichedTensorComparisonInverseObj F y)) (I := hcomp _ _) ≫ eqToHom _ at h
  simp only [eqToHom_refl, Category.id_comp] at h
  convert h using 1
  rfl

/-- Postcomposing the inverse with the tensor comparison is the identity enriched functor. -/
@[simp]
lemma enrichedTensorComparisonInverse_comp :
    (enrichedTensorComparisonInverse F).comp W (enrichedTensorComparison F) =
      EnrichedFunctor.id W (TransportEnrichment F (C × D)) :=
  EnrichedFunctor.lift_comp _ _ _ _

/-- Postcomposing the tensor comparison with its inverse is the identity enriched functor. -/
@[simp]
lemma enrichedTensorComparison_comp_inverse :
    (enrichedTensorComparison F).comp W (enrichedTensorComparisonInverse F) =
      EnrichedFunctor.id W (TransportEnrichment F C × TransportEnrichment F D) := by
  refine EnrichedFunctor.ext W (fun x ↦ ?_) fun x y ↦ ?_
  · exact (enrichedTensorComparisonInverse_obj F _).trans (by rfl)
  · change ((enrichedTensorComparison F).map x y ≫
        (enrichedTensorComparisonInverse F).map _ _) ≫ _ = 𝟙 _
    rw [enrichedTensorComparisonInverse_map]
    let f := (enrichedTensorComparison F).map x y
    change (f ≫ (inv f (I := hcomp x y) ≫ eqToHom _)) ≫ eqToHom _ = 𝟙 _
    exact (congrArg (fun k ↦ k ≫ eqToHom _)
      (IsIso.hom_inv_id_assoc (I := hcomp x y) f _)).trans
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

end Inverse

end TauCeti
