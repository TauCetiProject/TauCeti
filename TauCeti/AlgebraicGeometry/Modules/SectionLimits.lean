/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# Limits of sections of module sheaves

Evaluating a module sheaf on an open and forgetting the module structure preserves limits.
In particular, sections of a product correspond to tuples, and sections of an equalizer
correspond to sections of the source on which the two morphisms agree.
-/

public section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

private noncomputable def productSectionsLimit {J : Type u} (M : J → X.Modules)
    (W : X.Opens) :
    IsLimit (Fan.mk ((sectionsFunctor W ⋙ CategoryTheory.forget _).obj (∏ᶜ M))
      (fun j ↦ (sectionsFunctor W ⋙ CategoryTheory.forget _).map (Pi.π M j))) :=
  isLimitOfHasProductOfPreservesLimit (sectionsFunctor W ⋙ CategoryTheory.forget _) M

/-- Sections of a product of module sheaves are determined by their components. -/
theorem productSections_ext {J : Type u} {M : J → X.Modules} {W : X.Opens}
    {s t : Γ(∏ᶜ M, W)} (h : ∀ j, (Pi.π M j).app W s = (Pi.π M j).app W t) : s = t :=
  Concrete.isLimit_ext _ (productSectionsLimit M W) s t fun j ↦ h j.as

/-- Any family of sections of the factors gives a section of the product. -/
theorem exists_productSections {J : Type u} {M : J → X.Modules} {W : X.Opens}
    (t : ∀ j, Γ(M j, W)) : ∃ s : Γ(∏ᶜ M, W), ∀ j, (Pi.π M j).app W s = t j := by
  let a (j : J) : PUnit ⟶ (sectionsFunctor W ⋙ CategoryTheory.forget _).obj (M j) := ↾fun _ ↦ t j
  let h := productSectionsLimit M W
  refine ⟨Fan.IsLimit.lift h a PUnit.unit, fun j ↦ ?_⟩
  exact ConcreteCategory.congr_hom (Fan.IsLimit.fac h a j) PUnit.unit

/-- Any section on which the two maps agree lifts to a section of the equalizer. -/
theorem exists_equalizerSections {M N : X.Modules} (f g : M ⟶ N) {W : X.Opens}
    (s : Γ(M, W)) (h : f.app W s = g.app W s) :
    ∃ t : Γ(equalizer f g, W), (equalizer.ι f g).app W t = s := by
  let hFork := isLimitOfHasEqualizerOfPreservesLimit
    (sectionsFunctor W ⋙ CategoryTheory.forget _) f g
  obtain ⟨t, ht, _⟩ := Types.unique_of_type_equalizer _ _ hFork s h
  exact ⟨t, ht⟩

/-- The inclusion of an equalizer is injective on sections. -/
theorem equalizerι_app_injective {M N : X.Modules} (f g : M ⟶ N) (W : X.Opens) :
    Function.Injective ((equalizer.ι f g).app W) := by
  let F := sectionsFunctor W ⋙ CategoryTheory.forget _
  let hFork := isLimitOfHasEqualizerOfPreservesLimit F f g
  have : Mono (F.map (equalizer.ι f g)) := Fork.IsLimit.mono hFork
  exact (CategoryTheory.mono_iff_injective _).mp this

end AlgebraicGeometry.Scheme.Modules
