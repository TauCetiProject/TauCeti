/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

/-!
# Composition laws for unit-graded natural transformations

`toOrdinary` preserves identity and composition and is injective. These bridges give
associativity, unit laws, and uniqueness of left and right inverses for unit-graded natural
transformations. The composition laws support restriction of right DG modules along enriched
functors and the category of DG functors.
-/

public section

open CategoryTheory MonoidalCategory

universe v u₁ u₂ w

namespace TauCeti.UnitGradedNatTrans

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C' : Type u₁} {D' : Type u₂} [EnrichedCategory V C'] [EnrichedCategory V D']
variable {F G H K : EnrichedFunctor V C' D'}

/-- The ordinary component at any object is the underlying unit-graded component. -/
theorem toOrdinary_app' (α : UnitGradedNatTrans F G) (X : ForgetEnrichment V C') :
    (toOrdinary α).app X = ForgetEnrichment.homOf V (α.app (ForgetEnrichment.to V X)) := by
  simpa only [ForgetEnrichment.of_to] using
    toOrdinary_app α (ForgetEnrichment.to V X)

/-- Forgetting enrichment preserves composition of whole unit-graded transformations. -/
@[simp]
theorem toOrdinary_comp (α : UnitGradedNatTrans F G) (β : UnitGradedNatTrans G H) :
    toOrdinary (comp α β) = toOrdinary α ≫ toOrdinary β := by
  ext X
  simp only [NatTrans.comp_app, toOrdinary_app', comp_app_homOf]

end TauCeti.UnitGradedNatTrans

namespace CategoryTheory.EnrichedFunctor

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C' : Type u₁} {D' : Type u₂} [EnrichedCategory V C'] [EnrichedCategory V D']

/-- Forgetting enrichment preserves the identity whole unit-graded transformation. -/
@[simp]
theorem unitGradedToOrdinary_id (F : EnrichedFunctor V C' D') :
    TauCeti.UnitGradedNatTrans.toOrdinary (TauCeti.UnitGradedNatTrans.id F) = 𝟙 F.forget := by
  ext X
  simp only [TauCeti.UnitGradedNatTrans.toOrdinary_app',
    TauCeti.UnitGradedNatTrans.id_app, ForgetEnrichment.homOf_eId, NatTrans.id_app,
    forget_obj]

end CategoryTheory.EnrichedFunctor

namespace TauCeti.UnitGradedNatTrans

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C' : Type u₁} {D' : Type u₂} [EnrichedCategory V C'] [EnrichedCategory V D']
variable {F G H K : EnrichedFunctor V C' D'}

/-- Ordinary components determine a whole unit-graded natural transformation. -/
theorem toOrdinary_injective :
    Function.Injective (toOrdinary (V := V) (F := F) (G := G)) := by
  intro α β h
  apply ext_homOf
  intro X
  simpa only [toOrdinary_app] using NatTrans.congr_app h (ForgetEnrichment.of V X)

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
  rw [← id_comp β, ← hγα, comp_assoc, hαβ, comp_id]

end TauCeti.UnitGradedNatTrans
