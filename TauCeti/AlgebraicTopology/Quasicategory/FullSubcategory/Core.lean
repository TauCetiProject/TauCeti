/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic

/-!
# Cores and full subcategories

Taking the maximal subgroupoid commutes with restricting a quasicategory to a chosen
collection of objects. In particular this computes the core of a full functor category
inside the space of all functors.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

/-- The full subcomplex of a Kan complex on any collection of vertices is Kan. -/
instance fullEnhancedSubcategory.kanComplex {X : SSet.{u}} [KanComplex X]
    (P : X _⦋0⦌ → Prop) : KanComplex (X.fullEnhancedSubcategory P : SSet) :=
  Quasicategory.kanComplex_of_forall_isEquivalence fun s ↦
    (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P (.mk' s)).1
      (Edge.isEquivalence_of_kanComplex _)

end SSet

namespace SSet.fullEnhancedSubcategory

variable {X : SSet.{u}} (P : X _⦋0⦌ → Prop)

/-- Restrict the maximal subgroupoid to the chosen vertices. -/
abbrev inCore : (X.core : SSet).Subcomplex :=
  fullEnhancedSubcategory _ fun x ↦ P x.val

lemma range_coreMap_le :
    Subcomplex.range (core.map (X.fullEnhancedSubcategory P).ι) ≤ inCore P := by
  rw [inCore, range_le_fullEnhancedSubcategory_iff]
  intro x
  change P (((core.map (X.fullEnhancedSubcategory P).ι ≫ X.core.ι).app _) x)
  rw [core.map_ι]
  exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 x.val.property

lemma range_inCore_le :
    Subcomplex.range ((inCore P).ι ≫ X.core.ι) ≤ X.fullEnhancedSubcategory P := by
  rw [range_le_fullEnhancedSubcategory_iff]
  exact fun x ↦ (mem_fullEnhancedSubcategory_obj_zero_iff (X := (X.core : SSet))
    (fun x ↦ P x.val) _).1 x.property

variable [Quasicategory X]

/-- The core of a full subcategory is the full subgroupoid of the core. -/
noncomputable def coreIso :
    ((X.fullEnhancedSubcategory P : SSet).core : SSet) ≅ (inCore P : SSet) where
  hom := Subcomplex.lift _ (range_coreMap_le P)
  inv := Subcomplex.lift _ (range_le_core_of_kanComplex
    (Subcomplex.lift _ (range_inCore_le P)))
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), ← cancel_mono (X.fullEnhancedSubcategory P).ι]
    simp
  inv_hom_id := by
    rw [← cancel_mono (inCore P).ι, ← cancel_mono X.core.ι]
    simp

@[reassoc (attr := simp)]
lemma coreIso_hom_ι :
    (coreIso P).hom ≫ (inCore P).ι = core.map (X.fullEnhancedSubcategory P).ι :=
  Subcomplex.lift_ι _ (range_coreMap_le P)

@[reassoc (attr := simp)]
lemma coreIso_inv_ι_ι :
    (coreIso P).inv ≫ (X.fullEnhancedSubcategory P : SSet).core.ι ≫
      (X.fullEnhancedSubcategory P).ι = (inCore P).ι ≫ X.core.ι := by
  rw [← cancel_epi (coreIso P).hom]
  simp

end SSet.fullEnhancedSubcategory
