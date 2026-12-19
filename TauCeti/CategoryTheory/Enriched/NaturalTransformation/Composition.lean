/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

/-!
# Composition laws for unit-graded natural transformations

Forgetting enrichment preserves the existing whole unit-graded transformations and their
composition. Component extensionality reflects equality, so ordinary composition laws imply
the corresponding graded laws. A left and a right inverse of the same whole transformation
therefore agree. No inverse constructor or category instance is required.
-/

public section

open CategoryTheory MonoidalCategory

universe v u₁ u₂ w

namespace TauCeti.UnitGradedNatTrans

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C' : Type u₁} {D' : Type u₂} [EnrichedCategory V C'] [EnrichedCategory V D']
variable {F G H K : EnrichedFunctor V C' D'}

/-- Forgetting enrichment preserves composition of whole unit-graded transformations. -/
@[simp]
theorem toOrdinary_comp (α : UnitGradedNatTrans F G) (β : UnitGradedNatTrans G H) :
    toOrdinary (comp α β) = toOrdinary α ≫ toOrdinary β := by
  ext X
  have hX : (toOrdinary (comp α β)).app
      (ForgetEnrichment.of V (ForgetEnrichment.to V X)) =
      (toOrdinary α ≫ toOrdinary β).app
        (ForgetEnrichment.of V (ForgetEnrichment.to V X)) := by
    simp only [NatTrans.comp_app, toOrdinary_app, comp_app_homOf]
  simpa only [ForgetEnrichment.of_to] using hX

end TauCeti.UnitGradedNatTrans

namespace CategoryTheory.EnrichedFunctor

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C' : Type u₁} {D' : Type u₂} [EnrichedCategory V C'] [EnrichedCategory V D']

/-- Forgetting enrichment preserves the identity whole unit-graded transformation. -/
@[simp]
theorem unitGradedToOrdinary_id (F : EnrichedFunctor V C' D') :
    TauCeti.UnitGradedNatTrans.toOrdinary (TauCeti.UnitGradedNatTrans.id F) = 𝟙 F.forget := by
  ext X
  have hX : (TauCeti.UnitGradedNatTrans.toOrdinary (TauCeti.UnitGradedNatTrans.id F)).app
      (ForgetEnrichment.of V (ForgetEnrichment.to V X)) =
      (𝟙 F.forget : F.forget ⟶ F.forget).app
        (ForgetEnrichment.of V (ForgetEnrichment.to V X)) := by
    simp only [TauCeti.UnitGradedNatTrans.toOrdinary_app,
      TauCeti.UnitGradedNatTrans.id_app, ForgetEnrichment.homOf_eId, NatTrans.id_app,
      forget_obj, ForgetEnrichment.to_of]
  simpa only [ForgetEnrichment.of_to] using hX

end CategoryTheory.EnrichedFunctor

namespace TauCeti.UnitGradedNatTrans

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C' : Type u₁} {D' : Type u₂} [EnrichedCategory V C'] [EnrichedCategory V D']
variable {F G H K : EnrichedFunctor V C' D'}

/-- Ordinary components determine a whole unit-graded natural transformation. -/
theorem toOrdinary_injective :
    Function.Injective (toOrdinary (V := V) (F := F) (G := G)) := by
  intro α β h
  ext X
  -- First identify the ordinary components in their explicit underlying D' hom type.
  have hOf :
      ForgetEnrichment.homOf (C := D') V (α.app X) =
        ForgetEnrichment.homOf (C := D') V (β.app X) := by
    simpa only [toOrdinary_app, EnrichedFunctor.forget_obj, ForgetEnrichment.to_of] using
      NatTrans.congr_app h (ForgetEnrichment.of V X)
  -- Only after the endpoints have normalized do we return to enriched components.
  have hTo := congrArg
    (fun f : ForgetEnrichment.of V (F.obj X) ⟶ ForgetEnrichment.of V (G.obj X) =>
      ForgetEnrichment.homTo (C := D') V f) hOf
  dsimp [Center.ofBraided, Center.ofBraidedObj] at hTo ⊢
  simpa only [ForgetEnrichment.to_of, ForgetEnrichment.homTo_homOf] using hTo

/-- Composition of whole unit-graded transformations is associative. -/
@[simp]
theorem comp_assoc (α : UnitGradedNatTrans F G) (β : UnitGradedNatTrans G H)
    (γ : UnitGradedNatTrans H K) : comp (comp α β) γ = comp α (comp β γ) := by
  apply toOrdinary_injective
  simp only [toOrdinary_comp, Category.assoc]

/-- The identity is a left identity for whole unit-graded composition. -/
@[simp]
theorem id_comp (α : UnitGradedNatTrans F G) : comp (id F) α = α := by
  apply toOrdinary_injective
  simp only [toOrdinary_comp, EnrichedFunctor.unitGradedToOrdinary_id, Category.id_comp]

/-- The identity is a right identity for whole unit-graded composition. -/
@[simp]
theorem comp_id (α : UnitGradedNatTrans F G) : comp α (id G) = α := by
  apply toOrdinary_injective
  simp only [toOrdinary_comp, EnrichedFunctor.unitGradedToOrdinary_id, Category.comp_id]

/-- A right and a left inverse of the same whole unit-graded transformation agree. -/
theorem right_inv_eq_left_inv (α : UnitGradedNatTrans F G) (β γ : UnitGradedNatTrans G F)
    (hαβ : comp α β = id F) (hγα : comp γ α = id G) : β = γ := by
  apply toOrdinary_injective
  have hαβ' : toOrdinary α ≫ toOrdinary β = 𝟙 F.forget := by
    simpa only [toOrdinary_comp, EnrichedFunctor.unitGradedToOrdinary_id] using
      congrArg toOrdinary hαβ
  have hγα' : toOrdinary γ ≫ toOrdinary α = 𝟙 G.forget := by
    simpa only [toOrdinary_comp, EnrichedFunctor.unitGradedToOrdinary_id] using
      congrArg toOrdinary hγα
  calc
    toOrdinary β = 𝟙 G.forget ≫ toOrdinary β := (Category.id_comp _).symm
    _ = (toOrdinary γ ≫ toOrdinary α) ≫ toOrdinary β := by rw [hγα']
    _ = toOrdinary γ ≫ (toOrdinary α ≫ toOrdinary β) := Category.assoc _ _ _
    _ = toOrdinary γ ≫ 𝟙 F.forget := by rw [hαβ']
    _ = toOrdinary γ := Category.comp_id _

end TauCeti.UnitGradedNatTrans
