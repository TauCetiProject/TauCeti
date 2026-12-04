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

/-- Evaluation of a module sheaf on an open, with values in the underlying type. -/
noncomputable abbrev evaluationInTypes (W : X.Opens) : X.Modules ⥤ Type u :=
  Modules.toPresheaf X ⋙ (CategoryTheory.evaluation _ _).obj (op W) ⋙ CategoryTheory.forget Ab

instance (W : X.Opens) : PreservesLimitsOfSize.{u, u} (evaluationInTypes W) :=
  let F := Modules.toPresheaf X
  let G := (CategoryTheory.evaluation X.Opensᵒᵖ Ab).obj (op W)
  let H := CategoryTheory.forget Ab
  letI : PreservesLimitsOfSize.{u, u} (G ⋙ H) := comp_preservesLimits G H
  comp_preservesLimits F (G ⋙ H)

private noncomputable def productSectionsLimit {J : Type u} (M : J → X.Modules)
    (W : X.Opens) :
    IsLimit (Fan.mk ((evaluationInTypes W).obj (∏ᶜ M))
      (fun j ↦ (evaluationInTypes W).map (Pi.π M j))) :=
  isLimitOfHasProductOfPreservesLimit (evaluationInTypes W) M

/-- Sections of a product of module sheaves are determined by their components. -/
theorem productSections_ext {J : Type u} {M : J → X.Modules} {W : X.Opens}
    {s t : Γ(∏ᶜ M, W)} (h : ∀ j, (Pi.π M j).app W s = (Pi.π M j).app W t) : s = t := by
  let a : PUnit ⟶ (evaluationInTypes W).obj (∏ᶜ M) := ↾fun _ ↦ s
  let b : PUnit ⟶ (evaluationInTypes W).obj (∏ᶜ M) := ↾fun _ ↦ t
  have hEq : a = b := Fan.IsLimit.hom_ext (productSectionsLimit M W) a b
    fun j ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ h j
  exact ConcreteCategory.congr_hom hEq PUnit.unit

/-- Any family of sections of the factors gives a section of the product. -/
theorem exists_productSections {J : Type u} {M : J → X.Modules} {W : X.Opens}
    (t : ∀ j, Γ(M j, W)) : ∃ s : Γ(∏ᶜ M, W), ∀ j, (Pi.π M j).app W s = t j := by
  let a (j : J) : PUnit ⟶ (evaluationInTypes W).obj (M j) := ↾fun _ ↦ t j
  let h := productSectionsLimit M W
  refine ⟨Fan.IsLimit.lift h a PUnit.unit, fun j ↦ ?_⟩
  exact ConcreteCategory.congr_hom (Fan.IsLimit.fac h a j) PUnit.unit

/-- Any section on which the two maps agree lifts to a section of the equalizer. -/
theorem exists_equalizerSections {M N : X.Modules} (f g : M ⟶ N) {W : X.Opens}
    (s : Γ(M, W)) (h : f.app W s = g.app W s) :
    ∃ t : Γ(equalizer f g, W), (equalizer.ι f g).app W t = s := by
  let hFork := isLimitOfHasEqualizerOfPreservesLimit (evaluationInTypes W) f g
  obtain ⟨t, ht, _⟩ := Types.unique_of_type_equalizer _ _ hFork s h
  exact ⟨t, ht⟩

/-- The inclusion of an equalizer is injective on sections. -/
theorem equalizerι_app_injective {M N : X.Modules} (f g : M ⟶ N) (W : X.Opens) :
    Function.Injective ((equalizer.ι f g).app W) := by
  let F := evaluationInTypes W
  let hFork := isLimitOfHasEqualizerOfPreservesLimit F f g
  have : Mono (F.map (equalizer.ι f g)) := Fork.IsLimit.mono hFork
  exact (CategoryTheory.mono_iff_injective _).mp this

end AlgebraicGeometry.Scheme.Modules
