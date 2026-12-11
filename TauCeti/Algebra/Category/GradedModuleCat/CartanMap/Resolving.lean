/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Exact.Resolution.FullSubcategory
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import TauCeti.CategoryTheory.Exact.Resolving

/-!
# Resolving graded modules with projective underlying module

Let `A` be a `k`-algebra and let `𝒜 : ℤ → Submodule k A` be grading data. A graded
module admitting a finite resolution by modules with finite projective underlying module is
itself finite. Such resolutions can be computed either in all graded modules or in the exact
category of finitely generated graded modules.

Consequently, if every finite graded module has such a resolution, these objects form a
resolving subcategory, using the extension and kernel closure results from
`TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Basic`. This supplies the resolving
hypotheses for the resolution theorem without a decomposition hypothesis on the algebra grading.

## References

* Charles A. Weibel, *The K-book*, Chapter V, Theorem 3.1, for resolving subcategories and the
  resolution theorem.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A)

/-- A graded module admitting a finite resolution by finite graded projectives is itself finite. -/
theorem gradedAdmitsFiniteProjectiveResolution_le_finiteModules :
    (gradedModuleCanonicalExactStructure 𝒜).admitsFiniteResolution
        (gradedFiniteProjectiveModules 𝒜) ≤ gradedFiniteModules 𝒜 := by
  intro M hM
  refine (gradedModuleCanonicalExactStructure 𝒜).admitsFiniteResolution_induction
    (gradedFiniteProjectiveModules 𝒜) gradedFiniteProjectiveModules_le_finiteModules
    (fun {K Q X} hQ {i p zero} hconf _ => ?_) hM
  rw [gradedModuleCanonicalExactStructure, GradedExactStructure.abelian_toExactStructure,
    ExactStructure.abelian_conflation] at hconf
  have : Module.Finite A Q := (gradedFiniteModules_iff.1
    (gradedFiniteProjectiveModules_le_finiteModules Q hQ))
  exact gradedFiniteModules_iff.2 <| Module.Finite.of_surjective p.hom
    ((GradedModuleCat.epi_iff_surjective p).1 hconf.epi_g)

/-- Restricting to finite graded modules does not change whether a finite graded module has a
finite resolution by modules with finite projective underlying module. -/
theorem admitsFiniteResolution_gradedFiniteProjectiveModules_in_finiteModules_iff
    (M : (gradedFiniteModules 𝒜).FullSubcategory) :
    (gradedFiniteModulesExactStructure 𝒜).toExactStructure.admitsFiniteResolution
        ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) M ↔
      (gradedModuleCanonicalExactStructure 𝒜).toExactStructure.admitsFiniteResolution
        (gradedFiniteProjectiveModules 𝒜) M.obj := by
  rw [gradedFiniteModulesExactStructure_toExactStructure]
  exact ExactStructure.admitsFiniteResolution_fullSubcategory_iff
    isExtensionClosed_gradedFiniteModules_gradedAbelian
    (gradedAdmitsFiniteProjectiveResolution_le_finiteModules 𝒜) M

/-- If every finite graded module admits a finite resolution by modules with finite projective
underlying module, these objects form a resolving subcategory of finite graded modules. This
holds for arbitrary grading data, without a decomposition hypothesis on the algebra. -/
theorem isResolving_gradedFiniteProjectiveModules_in_finiteModules
    (h : gradedFiniteModules 𝒜 ≤
      (gradedModuleCanonicalExactStructure 𝒜).toExactStructure.admitsFiniteResolution
        (gradedFiniteProjectiveModules 𝒜)) :
    (gradedFiniteModulesExactStructure 𝒜).toExactStructure.IsResolving
      ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) where
  isExtensionClosed := isExtensionClosed_gradedFiniteProjectiveModules_in_finiteModules
  prop_X₁ := gradedFiniteProjectiveModules_in_finiteModules_prop_X₁
  finiteResolution M :=
    (admitsFiniteResolution_gradedFiniteProjectiveModules_in_finiteModules_iff 𝒜 M).2
      (h M.obj M.property)

end TauCeti
