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

Let `A` be a `k`-algebra and let `𝒜 : ℤ → Submodule k A` be grading data. Among finitely
generated graded modules, those whose underlying modules are projective are closed under
extensions and kernels of epimorphisms between them. The latter assertion uses a splitting on
underlying modules only; no homogeneous splitting, or decomposition of the algebra grading, is
required.

Finite resolutions by these objects can be computed either in all graded modules or in the
exact category of finitely generated graded modules. Consequently, if every finite graded
module has such a resolution, these objects form a resolving subcategory. This supplies the
resolving hypotheses for the resolution theorem even when projectivity of the underlying
module has not been identified with categorical projectivity in the graded category.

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

/-- A graded module admitting a finite resolution by finite graded projectives is itself finite.
Each resolution step presents its target as a quotient of a finite graded module. -/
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
finite resolution by modules with finite projective underlying module. All the syzygies of
such a resolution are finite, since they themselves admit finite resolutions. -/
theorem admitsFiniteResolution_gradedFiniteProjectiveModules_in_finiteModules_iff
    (M : (gradedFiniteModules 𝒜).FullSubcategory) :
    (gradedFiniteModulesExactStructure 𝒜).toExactStructure.admitsFiniteResolution
        ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) M ↔
      (gradedModuleCanonicalExactStructure 𝒜).toExactStructure.admitsFiniteResolution
        (gradedFiniteProjectiveModules 𝒜) M.obj := by
  simpa only [gradedFiniteModulesExactStructure,
    GradedExactStructure.fullSubcategory_toExactStructure, ObjectProperty.ι_obj] using
    ExactStructure.admitsFiniteResolution_fullSubcategory_iff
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
      ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) := by
  let P := (gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι
  let : P.IsClosedUnderBinaryProducts := inferInstance
  exact
    { isExtensionClosed := isExtensionClosed_gradedFiniteProjectiveModules_in_finiteModules (𝒜 := 𝒜)
      prop_X₁ := fun {S} hS h₂ h₃ =>
        ((gradedFiniteProjectiveModules 𝒜).prop_inverseImage_iff _ _).2 <|
        gradedFiniteProjectiveModules_prop_X₁ (𝒜 := 𝒜)
        (S := S.map (gradedFiniteModules 𝒜).ι)
        ((gradedFiniteModulesExactStructure_conflation_iff (𝒜 := 𝒜) _).1 hS)
        (((gradedFiniteProjectiveModules 𝒜).prop_inverseImage_iff _ _).1 h₂)
        (gradedFiniteProjectiveModules_iff.1
          (((gradedFiniteProjectiveModules 𝒜).prop_inverseImage_iff _ _).1 h₃)).2
      finiteResolution := fun M =>
        (admitsFiniteResolution_gradedFiniteProjectiveModules_in_finiteModules_iff 𝒜 M).2
        (h M.obj M.property) }

end TauCeti
