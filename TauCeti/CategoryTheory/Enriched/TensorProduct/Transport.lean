/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Enriched.Basic
public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu

/-!
# Enrichment change of base and tensor products

The lax tensorator compares the tensor product after changing enrichment coefficients with
change of coefficients of the tensor product. For invertible chosen tensorators this comparison
has an inverse enriched functor.

The direction follows Eilenberg and Kelly, *Closed Categories* (1966), Chapter III §3,
pp. 519–520, equations (3.7)–(3.8). Their symmetric monoidal setting is generalized here to
braided categories using Mathlib's lax braided middle-four interchange law.

## Main definitions

* `CategoryTheory.Functor.enrichedTensorComparison`: the comparison enriched functor from the
  tensor product of the changed enrichments to the change of the tensor product enrichment.
* `CategoryTheory.Functor.enrichedTensorComparisonInverse`: its inverse, when the comparison
  hom maps are invertible.
-/

public section

open CategoryTheory MonoidalCategory TauCeti CategoryTheory.Functor.LaxMonoidal

namespace CategoryTheory.Functor

universe w v w' v' u₁ u₂

section Lax

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {W : Type v'} [Category.{w'} W] [MonoidalCategory W]
  {C : Type u₁} {D : Type u₂} (F : V ⥤ W) [F.LaxMonoidal]

/-- The tensor comparison pairs the underlying objects. The body is exposed because the hom
objects of the target enrichment are indexed by it, so dependent hom types mention it. -/
@[expose]
def enrichedTensorComparisonObj (x : TransportEnrichment F C × TransportEnrichment F D) :
    TransportEnrichment F (C × D) :=
  (x.1, x.2)

/-- The inverse comparison pairs the underlying objects. The body is exposed for the same
reason as `CategoryTheory.Functor.enrichedTensorComparisonObj`. -/
@[expose]
def enrichedTensorComparisonInverseObj (x : TransportEnrichment F (C × D)) :
    TransportEnrichment F C × TransportEnrichment F D :=
  (x.1, x.2)

/-- The two comparison object maps are mutually inverse: this is the round trip starting from
the change of the tensor product enrichment. -/
@[simp]
lemma enrichedTensorComparisonObj_inverseObj (x : TransportEnrichment F (C × D)) :
    F.enrichedTensorComparisonObj (F.enrichedTensorComparisonInverseObj x) = x :=
  (rfl)

/-- The two comparison object maps are mutually inverse: this is the round trip starting from
the tensor product of the changed enrichments. -/
@[simp]
lemma enrichedTensorComparisonInverseObj_comparisonObj
    (x : TransportEnrichment F C × TransportEnrichment F D) :
    F.enrichedTensorComparisonInverseObj (F.enrichedTensorComparisonObj x) = x :=
  (rfl)

variable [BraidedCategory V] [BraidedCategory W]
  [EnrichedCategory V C] [EnrichedCategory V D]

/-- The comparison hom map is the chosen lax tensorator of the original hom objects. -/
def enrichedTensorComparisonMap (x y : TransportEnrichment F C × TransportEnrichment F D) :
    (x ⟶[W] y) ⟶ (F.enrichedTensorComparisonObj x ⟶[W] F.enrichedTensorComparisonObj y) :=
  μ F (EnrichedCategory.Hom (V := V) (C := C) x.1 y.1)
    (EnrichedCategory.Hom (V := V) (C := D) x.2 y.2)

/-- The comparison hom map computes as the chosen lax tensorator. -/
@[simp]
lemma enrichedTensorComparisonMap_eq
    (x y : TransportEnrichment F C × TransportEnrichment F D) :
    F.enrichedTensorComparisonMap x y =
      μ F (EnrichedCategory.Hom (V := V) (C := C) x.1 y.1)
        (EnrichedCategory.Hom (V := V) (C := D) x.2 y.2) :=
  (rfl)

end Lax

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  {W : Type v'} [Category.{w'} W] [MonoidalCategory W] [BraidedCategory W]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
  (F : V ⥤ W) [F.LaxBraided]

/-- Compare the tensor of the changed enrichments with the change of the tensor enrichment.
The hom map is the chosen lax tensorator on the original hom objects.

The body is exposed because the hom objects of the target enrichment are indexed by the object
map, so every statement about the hom maps needs that map to compute; the hom map itself is
characterized by `CategoryTheory.Functor.enrichedTensorComparison_map` and need not be
unfolded. -/
@[expose]
def enrichedTensorComparison :
    EnrichedFunctor W (TransportEnrichment F C × TransportEnrichment F D)
      (TransportEnrichment F (C × D)) where
  obj := F.enrichedTensorComparisonObj
  map := F.enrichedTensorComparisonMap
  map_id x := by
    rw [eId_tensor_eq, TransportEnrichment.eId_eq, TransportEnrichment.eId_eq,
      TransportEnrichment.eId_eq, Category.assoc]
    -- `TauCeti.tensorEnrichedCategory` and `CategoryTheory.TransportEnrichment` are
    -- semireducible, so after the rewrites the identity of the source is not syntactically the
    -- identity of the tensor product of the two transported enrichments.
    change (λ_ (𝟙_ W)).inv ≫
        ((ε F ≫ F.map (eId V (C := C) x.1)) ⊗ₘ
          (ε F ≫ F.map (eId V (C := D) x.2))) ≫ _ =
      ε F ≫ F.map (eId V (C := C × D) (x.1, x.2))
    rw [eId_tensor_eq, F.map_comp, enrichedTensorComparisonMap_eq,
      ← tensorHom_comp_tensorHom_assoc, μ_natural, leftUnitor_inv_comp_tensorHom_assoc,
      left_unitality_inv_assoc]
  map_comp x y z := by
    let A := EnrichedCategory.Hom (V := V) (C := C) x.1 y.1
    let B := EnrichedCategory.Hom (V := V) (C := D) x.2 y.2
    let A' := EnrichedCategory.Hom (V := V) (C := C) y.1 z.1
    let B' := EnrichedCategory.Hom (V := V) (C := D) y.2 z.2
    -- As in `map_id`, composition in the tensor product of the two transported enrichments and
    -- composition in the transport of the tensor product enrichment are the same morphism only
    -- after unfolding those two semireducible enrichments.
    change (tensorμ (F.obj A) (F.obj B) (F.obj A') (F.obj B') ≫
        ((μ F A A' ≫ F.map (eComp V (C := C) x.1 y.1 z.1)) ⊗ₘ
          (μ F B B' ≫ F.map (eComp V (C := D) x.2 y.2 z.2)))) ≫
        μ F _ _ =
      (μ F A B ⊗ₘ μ F A' B') ≫ μ F (A ⊗ B) (A' ⊗ B') ≫
        F.map (tensorμ A B A' B' ≫
          (eComp V (C := C) x.1 y.1 z.1 ⊗ₘ eComp V (C := D) x.2 y.2 z.2))
    rw [F.map_comp]
    simp only [Category.assoc]
    refine (whiskerRight_μ_comp_whiskerLeft_μ_comp_μ_comp_map_tensorμ F
      (eComp V (C := C) x.1 y.1 z.1) (eComp V (C := D) x.2 y.2 z.2)).symm.trans ?_
    rw [← tensorHom_def_assoc]

/-- On objects the tensor comparison is the comparison object map. -/
@[simp]
lemma enrichedTensorComparison_obj (x : TransportEnrichment F C × TransportEnrichment F D) :
    F.enrichedTensorComparison.obj x = F.enrichedTensorComparisonObj x :=
  (rfl)

/-- On hom objects the tensor comparison is the comparison hom map. -/
@[simp]
lemma enrichedTensorComparison_map
    (x y : TransportEnrichment F C × TransportEnrichment F D) :
    F.enrichedTensorComparison.map x y = F.enrichedTensorComparisonMap x y :=
  (rfl)

instance enrichedTensorComparison_map_isIso [hμ : ∀ A B : V, IsIso (μ F A B)]
    (x y : TransportEnrichment F C × TransportEnrichment F D) :
    IsIso (F.enrichedTensorComparison.map x y) := by
  rw [enrichedTensorComparison_map, enrichedTensorComparisonMap_eq]
  exact hμ _ _

section Inverse

variable [hcomp : ∀ x y : TransportEnrichment F C × TransportEnrichment F D,
  IsIso (F.enrichedTensorComparison.map x y)]

/-- Inverse of the tensor comparison when the chosen lax tensorators are invertible. This uses
`CategoryTheory.EnrichedFunctor.lift`, so the inverse preserves enriched identities and
composition. -/
noncomputable def enrichedTensorComparisonInverse :
    EnrichedFunctor W (TransportEnrichment F (C × D))
      (TransportEnrichment F C × TransportEnrichment F D) :=
  EnrichedFunctor.lift F.enrichedTensorComparison
    (EnrichedFunctor.id W (TransportEnrichment F (C × D)))
    F.enrichedTensorComparisonInverseObj fun _ ↦ by simp

/-- The inverse functor has the prescribed underlying object map. -/
@[simp]
lemma enrichedTensorComparisonInverse_obj (x : TransportEnrichment F (C × D)) :
    F.enrichedTensorComparisonInverse.obj x = F.enrichedTensorComparisonInverseObj x :=
  EnrichedFunctor.lift_obj _ _ _ _ _

/-- The inverse hom map is the inverse chosen tensorator, with its object identification. -/
@[simp, reassoc]
lemma enrichedTensorComparisonInverse_map (x y : TransportEnrichment F (C × D)) :
    F.enrichedTensorComparisonInverse.map x y =
      CategoryTheory.inv (F.enrichedTensorComparison.map
        (F.enrichedTensorComparisonInverseObj x)
        (F.enrichedTensorComparisonInverseObj y)) (I := hcomp _ _) ≫
        eqToHom (by rw [enrichedTensorComparisonInverse_obj,
          enrichedTensorComparisonInverse_obj]) := by
  -- `enrichedTensorComparisonInverse` is this lift by definition, but its body is not exposed,
  -- so the equation lemma is unavailable and the lift has to be named here.
  change (EnrichedFunctor.lift F.enrichedTensorComparison
    (EnrichedFunctor.id W (TransportEnrichment F (C × D)))
    F.enrichedTensorComparisonInverseObj (fun _ ↦ by simp)).map x y = _
  rw [EnrichedFunctor.lift_map, EnrichedFunctor.id_map]
  -- `EnrichedFunctor.lift` transports along `hobj`, which is the object round trip and holds by
  -- definition, so that transport is an identity morphism.
  refine (Category.id_comp _).trans ?_
  exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)

/-- Postcomposing the inverse with the tensor comparison is the identity enriched functor. -/
@[simp]
lemma enrichedTensorComparisonInverse_comp :
    F.enrichedTensorComparisonInverse.comp W F.enrichedTensorComparison =
      EnrichedFunctor.id W (TransportEnrichment F (C × D)) :=
  EnrichedFunctor.lift_comp _ _ _ _

/-- Postcomposing the tensor comparison with its inverse is the identity enriched functor. -/
@[simp]
lemma enrichedTensorComparison_comp_inverse :
    F.enrichedTensorComparison.comp W F.enrichedTensorComparisonInverse =
      EnrichedFunctor.id W (TransportEnrichment F C × TransportEnrichment F D) := by
  refine EnrichedFunctor.ext W (fun x ↦ ?_) fun x y ↦ ?_
  · simp
  · simp only [EnrichedFunctor.comp_map, enrichedTensorComparisonInverse_map,
      EnrichedFunctor.id_map]
    -- The inverse is taken at the object round trip of `x` and `y`, which holds by definition,
    -- so the comparison hom map cancels it and the two transports compose to an identity.
    exact (congrArg (fun k ↦ k ≫ eqToHom _)
      (IsIso.hom_inv_id_assoc (I := hcomp x y) (F.enrichedTensorComparison.map x y) _)).trans
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

end Inverse

end CategoryTheory.Functor
