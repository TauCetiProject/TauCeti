/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Resolution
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

/-- In a short exact sequence of graded modules with finite projective middle term and projective
underlying quotient, the kernel has finite projective underlying module. No decomposition
hypothesis on `𝒜` is needed, since the underlying sequence splits. -/
theorem gradedFiniteProjectiveModules_prop_X₁ {S : ShortComplex (GradedModuleCat.{uA} 𝒜)}
    (hS : S.ShortExact) (h₂ : gradedFiniteProjectiveModules 𝒜 S.X₂)
    (h₃ : Module.Projective A S.X₃) : gradedFiniteProjectiveModules 𝒜 S.X₁ := by
  obtain ⟨h₂fin, h₂proj⟩ := gradedFiniteProjectiveModules_iff.1 h₂
  let : Module.Finite A S.X₂ := h₂fin
  let : Module.Projective A S.X₂ := h₂proj
  let : Module.Projective A S.X₃ := h₃
  obtain ⟨s, hs⟩ := Module.projective_lifting_property S.g.hom LinearMap.id
    ((GradedModuleCat.epi_iff_surjective S.g).1 hS.epi_g)
  let e := ((GradedModuleCat.exact_iff.mp hS.exact).splitSurjectiveEquiv
    ((GradedModuleCat.mono_iff_injective S.f).1 hS.mono_f) ⟨s, hs⟩).val
  let : Module.Finite A (S.X₁ × S.X₃) := Module.Finite.equiv e
  let : Module.Projective A (S.X₁ × S.X₃) := Module.Projective.of_equiv e
  exact gradedFiniteProjectiveModules_iff.2
    ⟨Module.Finite.of_surjective (LinearMap.fst A S.X₁ S.X₃) Prod.fst_surjective,
    Module.Projective.of_split (LinearMap.inl A S.X₁ S.X₃)
      (LinearMap.fst A S.X₁ S.X₃) (LinearMap.fst_comp_inl _ _ _)⟩

/-- Restricting to finite graded modules does not change whether a finite graded module has a
finite resolution by modules with finite projective underlying module. All the syzygies of
such a resolution are finite, since they themselves admit finite resolutions. -/
theorem admitsFiniteResolution_gradedFiniteModules_iff
    (M : (gradedFiniteModules 𝒜).FullSubcategory) :
    (gradedFiniteModulesExactStructure 𝒜).toExactStructure.admitsFiniteResolution
        ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) M ↔
      (gradedModuleCanonicalExactStructure 𝒜).toExactStructure.admitsFiniteResolution
        (gradedFiniteProjectiveModules 𝒜) M.obj := by
  constructor
  · intro hM
    have hι : (gradedFiniteModulesExactStructure 𝒜).toExactStructure.IsConflationExact
        (gradedModuleCanonicalExactStructure 𝒜).toExactStructure (gradedFiniteModules 𝒜).ι := by
      constructor
      intro S hS
      simpa only [gradedModuleCanonicalExactStructure,
        GradedExactStructure.abelian_toExactStructure, ExactStructure.abelian_conflation] using
        (gradedFiniteModulesExactStructure_conflation_iff _).1 hS
    exact (gradedFiniteModulesExactStructure 𝒜).toExactStructure
      |>.admitsFiniteResolution_le_inverseImage
        ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) hι le_rfl M hM
  · intro hM
    have aux : ∀ {X : GradedModuleCat.{uA} 𝒜},
        (gradedModuleCanonicalExactStructure 𝒜).toExactStructure.admitsFiniteResolution
          (gradedFiniteProjectiveModules 𝒜) X → ∀ hX : gradedFiniteModules 𝒜 X,
        (gradedFiniteModulesExactStructure 𝒜).toExactStructure.admitsFiniteResolution
          ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) ⟨X, hX⟩ := by
      intro X hX
      obtain ⟨r⟩ := ((gradedModuleCanonicalExactStructure 𝒜).toExactStructure
        |>.admitsFiniteResolution_iff _).1 hX
      clear hX
      induction r with
      | base hP =>
        intro hX
        exact ((gradedFiniteModulesExactStructure 𝒜).toExactStructure.admitsFiniteResolution_iff
          _).2 ⟨.base hP⟩
      | @step K Q X hQ i p w hc r ih =>
        intro hX
        have hK : gradedFiniteModules 𝒜 K :=
          gradedAdmitsFiniteProjectiveResolution_le_finiteModules 𝒜 K
            (((gradedModuleCanonicalExactStructure 𝒜).toExactStructure.admitsFiniteResolution_iff
              _).2 ⟨r⟩)
        let i' : (⟨K, hK⟩ : (gradedFiniteModules 𝒜).FullSubcategory) ⟶
            ⟨Q, gradedFiniteProjectiveModules_le_finiteModules Q hQ⟩ := ObjectProperty.homMk i
        let p' : (⟨Q, gradedFiniteProjectiveModules_le_finiteModules Q hQ⟩ :
            (gradedFiniteModules 𝒜).FullSubcategory) ⟶ ⟨X, hX⟩ := ObjectProperty.homMk p
        have w' : i' ≫ p' = 0 := ObjectProperty.hom_ext _ w
        apply (gradedFiniteModulesExactStructure 𝒜).toExactStructure
          |>.admitsFiniteResolution_of_conflation
            ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι)
            (Q := ⟨Q, gradedFiniteProjectiveModules_le_finiteModules Q hQ⟩)
            hQ (i := i') (p := p') (zero := w') ?_ (ih hK)
        -- Forgetting the lifted maps recovers the original short complex.
        simpa only [ShortComplex.map, ObjectProperty.ι_obj, ObjectProperty.ι_map,
          ObjectProperty.homMk_hom, i', p', gradedFiniteModulesExactStructure_conflation_iff,
          gradedModuleCanonicalExactStructure, GradedExactStructure.abelian_toExactStructure,
          ExactStructure.abelian_conflation] using hc
    exact aux hM M.property

/-- The objects with finite projective underlying module are extension closed inside the exact
category of finite graded modules, for arbitrary algebra grading data. -/
theorem isExtensionClosed_gradedFiniteProjectiveModules_in_finiteModules :
    (gradedFiniteModulesExactStructure 𝒜).toExactStructure.IsExtensionClosed
      ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) where
  prop_X₂ {S} hS h₁ h₃ := by
    exact isExtensionClosed_gradedFiniteProjectiveModules.prop_X₂
      (S := S.map (gradedFiniteModules 𝒜).ι)
      ((ExactStructure.abelian_conflation _).2
        ((gradedFiniteModulesExactStructure_conflation_iff _).1 hS)) h₁ h₃

/-- If every finite graded module admits a finite resolution by modules with finite projective
underlying module, these objects form a resolving subcategory of finite graded modules. This
holds for arbitrary grading data, without a decomposition hypothesis on the algebra. -/
theorem isResolving_gradedFiniteProjectiveModules
    (h : gradedFiniteModules 𝒜 ≤
      (gradedModuleCanonicalExactStructure 𝒜).toExactStructure.admitsFiniteResolution
        (gradedFiniteProjectiveModules 𝒜)) :
    (gradedFiniteModulesExactStructure 𝒜).toExactStructure.IsResolving
      ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) := by
  let P := (gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι
  let : P.IsClosedUnderBinaryProducts :=
    (isExtensionClosed_gradedFiniteProjectiveModules_in_finiteModules 𝒜).isClosedUnderBinaryProducts
  exact
    { isExtensionClosed := isExtensionClosed_gradedFiniteProjectiveModules_in_finiteModules 𝒜
      prop_X₁ := fun {S} hS h₂ h₃ => gradedFiniteProjectiveModules_prop_X₁ 𝒜
        (S := S.map (gradedFiniteModules 𝒜).ι)
        ((gradedFiniteModulesExactStructure_conflation_iff (𝒜 := 𝒜) _).1 hS) h₂
        (gradedFiniteProjectiveModules_iff.1 h₃).2
      finiteResolution := fun M => (admitsFiniteResolution_gradedFiniteModules_iff 𝒜 M).2
        (h M.obj M.property) }

end TauCeti
