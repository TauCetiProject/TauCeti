/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Monomorphisms under monoidal whiskering

Whiskering on either side always preserves split monomorphisms. It also preserves the morphisms
which a given monoidal functor sends to split monomorphisms.
When a tensoring functor preserves monomorphisms, its whiskering notation also inherits the
corresponding `Mono` instance. These adapters let monomorphism preservation be used directly
on maps such as `X ◁ f` and `f ▷ X`, rather than only on functorial images.
Conversely, if tensor products of monomorphisms are monomorphisms, both tensoring
functors preserve monomorphisms.

Unit and associativity laws pass along monomorphisms: if a unit `u'` and a multiplication `c'`
lift `u` and `c` through monomorphisms `ι`, and `u`, `c` satisfy a unit or associativity law of
an enriched category, then so do `u'`, `c'`
(`TauCeti.leftUnitor_inv_whiskerRight_comp_eq_id_of_mono`,
`TauCeti.rightUnitor_inv_whiskerLeft_comp_eq_id_of_mono`,
`TauCeti.associator_inv_whiskerRight_comp_eq_whiskerLeft_comp_of_mono`).
-/

public section

universe v u

open CategoryTheory MonoidalCategory

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Y Z : C}

/-- Left whiskering preserves split monomorphisms. -/
instance isSplitMono_whiskerLeft (X : C) (f : Y ⟶ Z) [IsSplitMono f] :
    IsSplitMono (X ◁ f) :=
  -- The map of tensorLeft X is definitionally left whiskering by X.
  inferInstanceAs (IsSplitMono ((tensorLeft X).map f))

/-- Right whiskering preserves split monomorphisms. -/
instance isSplitMono_whiskerRight (f : Y ⟶ Z) (X : C) [IsSplitMono f] :
    IsSplitMono (f ▷ X) :=
  -- The map of tensorRight X is definitionally right whiskering by X.
  inferInstanceAs (IsSplitMono ((tensorRight X).map f))

section Functor

variable {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- Left whiskering preserves the morphisms which a monoidal functor sends to split
monomorphisms. -/
instance isSplitMono_map_whiskerLeft (X : C) (f : Y ⟶ Z) [IsSplitMono (F.map f)] :
    IsSplitMono (F.map (X ◁ f)) := by
  rw [Functor.Monoidal.map_whiskerLeft]
  infer_instance

/-- Right whiskering preserves the morphisms which a monoidal functor sends to split
monomorphisms. -/
instance isSplitMono_map_whiskerRight (f : Y ⟶ Z) (X : C) [IsSplitMono (F.map f)] :
    IsSplitMono (F.map (f ▷ X)) := by
  rw [Functor.Monoidal.map_whiskerRight]
  infer_instance

end Functor

/-- Left whiskering preserves monomorphisms when the left tensoring functor does. -/
instance mono_whiskerLeft (X : C) (f : Y ⟶ Z) [(tensorLeft X).PreservesMonomorphisms]
    [Mono f] : Mono (X ◁ f) :=
  (tensorLeft X).map_mono f

/-- Right whiskering preserves monomorphisms when the right tensoring functor does. -/
instance mono_whiskerRight (f : Y ⟶ Z) (X : C) [(tensorRight X).PreservesMonomorphisms]
    [Mono f] : Mono (f ▷ X) :=
  (tensorRight X).map_mono f

/-- Left tensoring preserves monomorphisms if tensor products of monomorphisms are mono. -/
theorem tensorLeft_preservesMonomorphisms
    (h : ∀ {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') [Mono f] [Mono g], Mono (f ⊗ₘ g))
    (X : C) : (tensorLeft X).PreservesMonomorphisms where
  preserves f _ := by
    rw [curriedTensor_obj_map, ← id_tensorHom]
    exact h _ _

/-- Right tensoring preserves monomorphisms if tensor products of monomorphisms are mono. -/
theorem tensorRight_preservesMonomorphisms
    (h : ∀ {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') [Mono f] [Mono g], Mono (f ⊗ₘ g))
    (X : C) : (tensorRight X).PreservesMonomorphisms where
  preserves f _ := by
    rw [Functor.flip_obj_map, curriedTensor_map_app, ← tensorHom_id]
    exact h _ _

/-- A left unit law `(λ_ T).inv ≫ u ▷ T ≫ c = 𝟙 T` passes to a unit `u'` and a composition `c'`
lifting `u` and `c` through monomorphisms. -/
lemma leftUnitor_inv_whiskerRight_comp_eq_id_of_mono {I I' S T : C} {u : 𝟙_ C ⟶ I}
    {u' : 𝟙_ C ⟶ I'} {c : I ⊗ T ⟶ T} {c' : I' ⊗ S ⟶ S} (ιI : I' ⟶ I) (ιS : S ⟶ T) [Mono ιS]
    (hu : u' ≫ ιI = u) (hc : c' ≫ ιS = (ιI ⊗ₘ ιS) ≫ c)
    (h : (λ_ T).inv ≫ u ▷ T ≫ c = 𝟙 T) :
    (λ_ S).inv ≫ u' ▷ S ≫ c' = 𝟙 S := by
  rw [← cancel_mono ιS]
  simp only [Category.assoc, hc, whiskerRight_comp_tensorHom_assoc, hu,
    leftUnitor_inv_comp_tensorHom_assoc, h, Category.comp_id, Category.id_comp]

/-- A right unit law `(ρ_ T).inv ≫ T ◁ u ≫ c = 𝟙 T` passes to a unit `u'` and a composition `c'`
lifting `u` and `c` through monomorphisms. -/
lemma rightUnitor_inv_whiskerLeft_comp_eq_id_of_mono {I I' S T : C} {u : 𝟙_ C ⟶ I}
    {u' : 𝟙_ C ⟶ I'} {c : T ⊗ I ⟶ T} {c' : S ⊗ I' ⟶ S} (ιS : S ⟶ T) (ιI : I' ⟶ I) [Mono ιS]
    (hu : u' ≫ ιI = u) (hc : c' ≫ ιS = (ιS ⊗ₘ ιI) ≫ c)
    (h : (ρ_ T).inv ≫ T ◁ u ≫ c = 𝟙 T) :
    (ρ_ S).inv ≫ S ◁ u' ≫ c' = 𝟙 S := by
  rw [← cancel_mono ιS]
  simp only [Category.assoc, hc, whiskerLeft_comp_tensorHom_assoc, hu,
    rightUnitor_inv_comp_tensorHom_assoc, h, Category.comp_id, Category.id_comp]

/-- An associativity law for compositions `c` passes to compositions `d` lifting them through
maps `ι`, provided the inclusion `ι₁₂₃` of the common target is a monomorphism. -/
lemma associator_inv_whiskerRight_comp_eq_whiskerLeft_comp_of_mono
    {S₁ S₂ S₃ S₁₂ S₂₃ S₁₂₃ T₁ T₂ T₃ T₁₂ T₂₃ T₁₂₃ : C}
    {c₁₂ : T₁ ⊗ T₂ ⟶ T₁₂} {c₂₃ : T₂ ⊗ T₃ ⟶ T₂₃} {c₁₂_₃ : T₁₂ ⊗ T₃ ⟶ T₁₂₃}
    {c₁_₂₃ : T₁ ⊗ T₂₃ ⟶ T₁₂₃}
    {d₁₂ : S₁ ⊗ S₂ ⟶ S₁₂} {d₂₃ : S₂ ⊗ S₃ ⟶ S₂₃} {d₁₂_₃ : S₁₂ ⊗ S₃ ⟶ S₁₂₃}
    {d₁_₂₃ : S₁ ⊗ S₂₃ ⟶ S₁₂₃}
    (ι₁ : S₁ ⟶ T₁) (ι₂ : S₂ ⟶ T₂) (ι₃ : S₃ ⟶ T₃) (ι₁₂ : S₁₂ ⟶ T₁₂) (ι₂₃ : S₂₃ ⟶ T₂₃)
    (ι₁₂₃ : S₁₂₃ ⟶ T₁₂₃) [Mono ι₁₂₃]
    (h₁₂ : d₁₂ ≫ ι₁₂ = (ι₁ ⊗ₘ ι₂) ≫ c₁₂) (h₂₃ : d₂₃ ≫ ι₂₃ = (ι₂ ⊗ₘ ι₃) ≫ c₂₃)
    (h₁₂_₃ : d₁₂_₃ ≫ ι₁₂₃ = (ι₁₂ ⊗ₘ ι₃) ≫ c₁₂_₃) (h₁_₂₃ : d₁_₂₃ ≫ ι₁₂₃ = (ι₁ ⊗ₘ ι₂₃) ≫ c₁_₂₃)
    (h : (α_ T₁ T₂ T₃).inv ≫ c₁₂ ▷ T₃ ≫ c₁₂_₃ = T₁ ◁ c₂₃ ≫ c₁_₂₃) :
    (α_ S₁ S₂ S₃).inv ≫ d₁₂ ▷ S₃ ≫ d₁₂_₃ = S₁ ◁ d₂₃ ≫ d₁_₂₃ := by
  rw [← cancel_mono ι₁₂₃]
  simp only [Category.assoc, h₁₂_₃, h₁_₂₃, whiskerRight_comp_tensorHom_assoc,
    whiskerLeft_comp_tensorHom_assoc, h₁₂, h₂₃]
  rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    ← associator_inv_naturality_assoc, h]

end TauCeti
