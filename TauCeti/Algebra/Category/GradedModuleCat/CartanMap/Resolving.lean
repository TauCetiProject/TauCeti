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
public import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.Resolving.Basic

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

The graded resolution theorem for this resolving subcategory then shows that the graded Cartan
map `K₀^gr(proj A) → G₀^gr(mod A)` is bijective, for arbitrary grading data and with no
finiteness hypothesis on `A`. Its source is identified with the resolving subcategory by
restricting the inclusion of finitely generated graded modules. When `𝒜` is a decomposition of
`A`, `TauCeti.gradedCartanEquiv` packages the same map as a linear equivalence and computes its
inverse by finite resolutions.

## Main results

* `TauCeti.isResolving_gradedFiniteProjectiveModules_in_finiteModules`: the finite graded modules
  with projective underlying module are resolving among finite graded modules, once every finite
  graded module has a finite resolution by them.
* `TauCeti.gradedFiniteProjectiveModules_in_finiteModules_shift`: that subcategory is stable under
  the shift of finite graded modules.
* `TauCeti.gradedCartanMap_bijective`: the graded Cartan map is bijective under the same
  resolution hypothesis, for arbitrary grading data.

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

/-- The objects with finite projective underlying module are stable under the shift of the exact
category of finite graded modules. -/
theorem gradedFiniteProjectiveModules_in_finiteModules_shift :
    ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι).inverseImage
        (gradedFiniteModulesExactStructure 𝒜).shift.functor =
      (gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι := by
  ext M
  simp only [ObjectProperty.prop_inverseImage_iff]
  refine ((gradedFiniteProjectiveModules 𝒜).prop_iff_of_iso
    ((gradedFiniteModulesExactStructureShiftFunctorCompιIso (𝒜 := 𝒜)).app M)).trans ?_
  exact (congrArg (· M.obj) (gradedFiniteProjectiveModules_shift (𝒜 := 𝒜))).to_iff

/-- The resolving objects among finite graded modules, viewed in all graded modules, have finite
projective underlying module. -/
private theorem gradedFiniteProjectiveModules_ι_comp_ι_obj
    (M : ((gradedFiniteProjectiveModules 𝒜).inverseImage
      (gradedFiniteModules 𝒜).ι).FullSubcategory) :
    gradedFiniteProjectiveModules 𝒜
      ((((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι).ι ⋙
        (gradedFiniteModules 𝒜).ι).obj M) :=
  (ObjectProperty.prop_inverseImage_iff _ _ _).1 M.property

private instance : Functor.Additive ((gradedFiniteProjectiveModules 𝒜).lift
    (((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι).ι ⋙
      (gradedFiniteModules 𝒜).ι) (gradedFiniteProjectiveModules_ι_comp_ι_obj 𝒜)) :=
  Functor.instAdditiveFullSubcategoryLift _ _ _

/-- Restricting the inclusion of finite graded modules identifies the resolving objects among
finite graded modules with the finite graded modules with projective underlying module, as a
graded conflation-exact functor. -/
private noncomputable def resolvingToGradedFiniteProjectiveModules :
    GradedConflationExact
      ((gradedFiniteModulesExactStructure 𝒜).fullSubcategory
        ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι)
        isExtensionClosed_gradedFiniteProjectiveModules_in_finiteModules
        (gradedFiniteProjectiveModules_in_finiteModules_shift 𝒜))
      (gradedFiniteProjectiveModulesExactStructure 𝒜)
      ((gradedFiniteProjectiveModules 𝒜).lift
        (((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι).ι ⋙
          (gradedFiniteModules 𝒜).ι) (gradedFiniteProjectiveModules_ι_comp_ι_obj 𝒜)) := by
  rw [gradedFiniteProjectiveModulesExactStructure]
  exact (GradedConflationExact.ι (gradedModuleCanonicalExactStructure 𝒜)
      (gradedFiniteModules 𝒜) isExtensionClosed_gradedFiniteModules_gradedAbelian
      gradedFiniteModules_gradedAbelian_shift).lift
    (gradedFiniteModulesExactStructure 𝒜)
    ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι)
    isExtensionClosed_gradedFiniteProjectiveModules_in_finiteModules
    isExtensionClosed_gradedFiniteProjectiveModules_gradedAbelian
    (gradedFiniteProjectiveModules_in_finiteModules_shift 𝒜)
    gradedFiniteProjectiveModules_gradedAbelian_shift
    (gradedFiniteProjectiveModules_ι_comp_ι_obj 𝒜)

/-- **The graded Cartan map is bijective for arbitrary grading data.** If every finitely generated
graded module admits a finite resolution by finitely generated graded modules with projective
underlying module, then `K₀^gr(proj A) → G₀^gr(mod A)` is an isomorphism. Neither finiteness of
`A` nor a decomposition hypothesis on `𝒜` is needed: the resolving subcategory of
`TauCeti.isResolving_gradedFiniteProjectiveModules_in_finiteModules` feeds the graded resolution
theorem `TauCeti.GradedExactStructure.IsResolving.laurentResolutionEquiv`, whose source is
identified with `K₀^gr(proj A)` by restricting the inclusion of finite graded modules. -/
theorem gradedCartanMap_bijective
    (h : gradedFiniteModules 𝒜 ≤
      (gradedModuleCanonicalExactStructure 𝒜).admitsFiniteResolution
        (gradedFiniteProjectiveModules 𝒜)) :
    Function.Bijective (gradedCartanMap 𝒜) := by
  have := isResolving_gradedFiniteProjectiveModules_in_finiteModules 𝒜 h
  let R := GradedExactStructure.IsResolving.laurentResolutionEquiv.{uA}
    (gradedFiniteModulesExactStructure 𝒜)
    ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι)
    (gradedFiniteProjectiveModules_in_finiteModules_shift 𝒜)
  let G := LaurentK0.map.{uA, uA} (resolvingToGradedFiniteProjectiveModules 𝒜)
  -- The resolution equivalence factors as `G` followed by the graded Cartan map.
  have hR : (gradedCartanMap 𝒜).comp G = R.toLinearMap :=
    LaurentK0.hom_ext _ fun X => by
      rw [LinearMap.comp_apply, LaurentK0.map_of, LinearEquiv.coe_toLinearMap,
        GradedExactStructure.IsResolving.laurentResolutionEquiv_of]
      exact gradedCartanMap_of (gradedFiniteProjectiveModules_ι_comp_ι_obj 𝒜 X)
  let ψ := G.comp R.symm.toLinearMap
  have hright : (gradedCartanMap 𝒜).comp ψ = LinearMap.id := by
    rw [← LinearMap.comp_assoc, hR, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
    rfl
  have hleft : ψ.comp (gradedCartanMap 𝒜) = LinearMap.id :=
    LaurentK0.hom_ext _ fun M => by
      have hM := GradedExactStructure.IsResolving.laurentResolutionEquiv_of.{uA}
        (gradedFiniteModulesExactStructure 𝒜)
        ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι)
        (gradedFiniteProjectiveModules_in_finiteModules_shift 𝒜)
        ⟨⟨M.obj, gradedFiniteProjectiveModules_le_finiteModules _ M.property⟩,
          (ObjectProperty.prop_inverseImage_iff _ _ _).2 M.property⟩
      rw [LinearMap.comp_apply, gradedCartanMap_of, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, ← hM, LinearEquiv.symm_apply_apply, LaurentK0.map_of]
      rfl
  exact ⟨Function.LeftInverse.injective (g := ψ) fun x => congr($hleft x),
    Function.RightInverse.surjective (g := ψ) fun x => congr($hright x)⟩

end TauCeti
