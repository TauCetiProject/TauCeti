/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# Full functor categories cut out by a multiplicative property

For a class of functors containing the identities and closed under composition, the full
functor quasicategories on this class carry simplicial composition. This applies, for example,
to functors preserving colimits and to accessible right adjoints.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory Simplicial Opposite

universe u

namespace SSet.QCat

/-- A property of functors, using the ordinary category structure of quasicategories. -/
abbrev FunctorProperty :=
  @MorphismProperty QCat.{u} (inferInstance : Category.{u} QCat.{u}).toCategoryStruct

variable {C D E : QCat.{u}}

/-- The vertex representing a functor in the simplicial enrichment of quasicategories. -/
lemma homEquiv'_eq (F : C ⟶ D) :
    homEquiv' C D F = (ihomObj₀Equiv C.obj D.obj).symm F.hom :=
  (Equiv.eq_symm_apply _).2 (ihomObj₀Equiv_unitHomEquiv (eHomEquiv SSet F))

variable (P : FunctorProperty.{u}) [P.IsMultiplicative]

/-- The full quasicategory of functors satisfying a given property. -/
abbrev functorsOfProperty (C D : QCat.{u}) : ((ihom C.obj).obj D.obj).Subcomplex :=
  WideSubcategory.mappingSubcomplex (⟨C⟩ : WideSubcategory P) ⟨D⟩

lemma functorsOfProperty_eq (C D : QCat.{u}) :
    functorsOfProperty P C D = ((ihom C.obj).obj D.obj).fullEnhancedSubcategory
      fun x ↦ P ((homEquiv' C D).symm x) :=
  rfl

@[simp]
lemma mem_functorsOfProperty_iff (F : C ⟶ D) :
    (ihomObj₀Equiv C.obj D.obj).symm F.hom ∈ (functorsOfProperty P C D).obj (op ⦋0⦌) ↔
      P F := by
  rw [← homEquiv'_eq]
  exact WideSubcategory.mem_mappingSubcomplex_iff ⟨C⟩ ⟨D⟩ F

lemma range_le_functorsOfProperty_iff {K : SSet.{u}} (f : K ⟶ (ihom C.obj).obj D.obj) :
    Subcomplex.range f ≤ functorsOfProperty P C D ↔
      ∀ k : K _⦋0⦌, P ((homEquiv' C D).symm (f.app _ k)) := by
  rw [functorsOfProperty_eq, range_le_fullEnhancedSubcategory_iff]

instance (C D : QCat.{u}) : Quasicategory (functorsOfProperty P C D : SSet) := by
  rw [functorsOfProperty_eq]
  infer_instance

instance (C D : QCat.{u}) : IsFullyFaithful (functorsOfProperty P C D).ι := by
  rw [functorsOfProperty_eq]
  infer_instance

instance (C D : QCat.{u}) : InnerFibration (functorsOfProperty P C D).ι := by
  rw [functorsOfProperty_eq]
  infer_instance

/-- Composition of families of functors satisfying the property. -/
noncomputable abbrev functorsOfProperty.comp (C D E : QCat.{u}) :
    (functorsOfProperty P C D : SSet) ⊗ (functorsOfProperty P D E : SSet) ⟶
      functorsOfProperty P C E :=
  sHomComp (⟨C⟩ : WideSubcategory P) ⟨D⟩ ⟨E⟩

@[reassoc (attr := simp)]
lemma functorsOfProperty.comp_ι (C D E : QCat.{u}) :
    comp P C D E ≫ (functorsOfProperty P C E).ι =
      ((functorsOfProperty P C D).ι ⊗ₘ (functorsOfProperty P D E).ι) ≫
        sHomComp C.obj D.obj E.obj :=
  (WideSubcategory.simplicialInclusion P).map_comp ⟨C⟩ ⟨D⟩ ⟨E⟩

omit [P.IsMultiplicative] in
/-- Closure under invertible 2-morphisms implies closure under equivalences in the
functor quasicategory. -/
lemma isClosedUnderEquivalences_of_iso
    (h : ∀ {F G : C ⟶ D}, (F ≅ G) → P F → P G) :
    IsClosedUnderEquivalences (X := (ihom C.obj).obj D.obj) (fun x ↦
      P ((homEquiv' C D).symm x)) := by
  rw [isClosedUnderEquivalences_iff]
  intro x y e he
  obtain ⟨F, rfl⟩ := (homEquiv' C D).surjective x
  obtain ⟨G, rfl⟩ := (homEquiv' C D).surjective y
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply h
  apply Classical.choice
  apply nonempty_iso_of_isEquivalence
    (α := e.ofEq (homEquiv'_eq F) (homEquiv'_eq G))
  exact (Edge.isEquivalence_ofEq_iff _ _).2 he

end SSet.QCat
