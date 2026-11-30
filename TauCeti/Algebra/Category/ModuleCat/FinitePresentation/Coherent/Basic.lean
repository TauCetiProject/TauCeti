/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Basic
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Projective
public import TauCeti.Algebra.Category.ModuleCat.WeakKernels
public import TauCeti.CategoryTheory.Limits.WeakLimits.WeakKernels
public import TauCeti.RingTheory.Coherent.Basic

/-!
# Coherence and the category of finitely presented modules

Over any ring `R`, `TauCeti.finitePresentationModules R` contains zero and is closed under finite
products, cokernels and retracts (`TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Basic`).
Closing the finitely presented `R`-modules under kernels is equivalent to `R` being left coherent
(`TauCeti.IsCoherentRing R`), and likewise to
`(TauCeti.finitePresentationModules R).FullSubcategory` having kernels or being abelian, and to
`proj R` (`(TauCeti.finiteProjectiveModules R).FullSubcategory`) having weak kernels.

The six-way equivalence including closure of finitely presented functors on `proj R` under kernels
is in `TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Coherent.FinitelyPresentedFunctor`.

## Main results

* `TauCeti.hasWeakKernels_finiteProjectiveModules_of_hasWeakKernels_finitePresentationModules` and
  `TauCeti.isCoherentRing_of_hasWeakKernels_finiteProjectiveModules`: the forward and backward steps
  relating weak kernels in `finitePresentationModules R`, weak kernels in `proj R`, and
  `IsCoherentRing R`.
* `TauCeti.hasWeakKernels_finiteProjectiveModules_iff_isCoherentRing`,
  `TauCeti.isClosedUnderKernels_finitePresentationModules_iff_isCoherentRing`,
  `TauCeti.hasKernels_finitePresentationModules_iff_isCoherentRing`,
  `TauCeti.nonempty_abelian_finitePresentationModules_iff_isCoherentRing`, and
  `TauCeti.nonempty_abelian_finitePresentationModules_iff_hasWeakKernels`: pairwise equivalences
  between left coherence of `R`, the module criteria, and `HasWeakKernels` on `proj R`.

## References

* S. U. Chase, *Direct products of modules*, Trans. Amer. Math. Soc. 97 (1960), 457–473.
* N. Bourbaki, *Algèbre Commutative*, Ch. I, §2, Exercise 12.
* [The Stacks Project, Section 10.90, Tag 05CU](https://stacks.math.columbia.edu/tag/05CU).
-/

public section

universe u

open CategoryTheory Limits
open scoped ZeroObject

namespace TauCeti

variable (R : Type u) [Ring R]

/-! ### Coherence criteria for modules and projective modules -/

/-- Over a left coherent ring `R`, finitely presented `R`-modules are closed under kernels in
`ModuleCat R`. Combined with `ContainsZero`, `IsClosedUnderCokernels` and
`IsClosedUnderFiniteProducts`, this makes `(finitePresentationModules R).FullSubcategory` abelian.
-/
instance [IsCoherentRing R] : (finitePresentationModules R).IsClosedUnderKernels where
  kernels_le := by
    rintro _ @⟨M, N, f, c, hc, hM, hN⟩
    have : Module.FinitePresentation R M := finitePresentationModules_iff.mp hM
    have : Module.FinitePresentation R N := finitePresentationModules_iff.mp hN
    have : Module.IsCoherent R M := IsCoherentRing.isCoherent_of_finitePresentation
    have : Module.IsCoherent R N := IsCoherentRing.isCoherent_of_finitePresentation
    have hK : Module.FinitePresentation R (LinearMap.ker f.hom) :=
      Module.IsCoherent.toFinitePresentation
    let e : c.pt ≅ ModuleCat.of R (LinearMap.ker f.hom) :=
      hc.conePointUniqueUpToIso (ModuleCat.kernelIsLimit f)
    exact (finitePresentationModules R).prop_of_iso e.symm (finitePresentationModules_iff.mpr hK)

/-- If the full subcategory of finitely presented `R`-modules has weak kernels, then `proj R` has
weak kernels: choosing a finite free cover of a weak kernel in
`(finitePresentationModules R).FullSubcategory` lifts morphisms from projective modules. -/
theorem hasWeakKernels_finiteProjectiveModules_of_hasWeakKernels_finitePresentationModules
    [HasWeakKernels (finitePresentationModules R).FullSubcategory] :
    HasWeakKernels (finiteProjectiveModules R).FullSubcategory := by
  let ι := ObjectProperty.ιOfLE (finiteProjectiveModules_le_finitePresentationModules R)
  refine ι.hasWeakKernels_of_projective_of_exists_epi (fun P ↦ ?_) fun K ↦ ?_
  · have : Module.Projective R P.obj := (finiteProjectiveModules_iff.mp P.property).2
    exact (projective_finitePresentationModules_iff R (ι.obj P)).mpr this
  · obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' R K.obj
    let F : (finiteProjectiveModules R).FullSubcategory :=
      FiniteProjectiveModules.of R (Fin n → R)
    have : Epi (ModuleCat.ofHom q : F.obj ⟶ K.obj) := (ModuleCat.epi_iff_surjective _).mpr hq
    have : Epi (ObjectProperty.homMk (ModuleCat.ofHom q) : ι.obj F ⟶ K) :=
      (finitePresentationModules R).ι.epi_of_epi_map
        (by simpa only [ObjectProperty.ι_map, ObjectProperty.homMk_hom] using this)
    exact ⟨F, ObjectProperty.homMk (ModuleCat.ofHom q), inferInstance⟩

/-- Over a left coherent ring `R`, the category of finitely generated projective `R`-modules has
weak kernels. -/
instance [IsCoherentRing R] : HasWeakKernels (finiteProjectiveModules R).FullSubcategory :=
  hasWeakKernels_finiteProjectiveModules_of_hasWeakKernels_finitePresentationModules R

/-- If `proj R` has weak kernels, then `R` is left coherent: for every linear map `f : Rⁿ →ₗ[R] R`,
a weak kernel `w : W ⟶ Rⁿ` in `proj R` has image equal to `LinearMap.ker f`, which is therefore
finitely generated. -/
theorem isCoherentRing_of_hasWeakKernels_finiteProjectiveModules
    [HasWeakKernels (finiteProjectiveModules R).FullSubcategory] : IsCoherentRing R := by
  rw [isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun n f ↦ ?_⟩
  let F : (finiteProjectiveModules R).FullSubcategory :=
    FiniteProjectiveModules.of R (Fin n → R)
  let eR := finiteProjectiveModulesRegularLinearEquiv R
  let φ : F ⟶ finiteProjectiveModulesRegular R :=
    ObjectProperty.homMk (ModuleCat.ofHom f ≫ eR.symm.toModuleIso.hom)
  have hker : LinearMap.ker φ.hom.hom = LinearMap.ker f := by
    rw [ObjectProperty.homMk_hom, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearEquiv.toModuleIso_hom]
    exact eR.symm.ker_comp f
  rw [← hker, ← (finiteProjectiveModules R).range_weakKernel_ι_eq_ker eR φ]
  exact Submodule.fg_range (weakKernel.ι φ).hom.hom

variable {R}

/-- `proj R` has weak kernels if and only if `R` is left coherent. -/
theorem hasWeakKernels_finiteProjectiveModules_iff_isCoherentRing :
    HasWeakKernels (finiteProjectiveModules R).FullSubcategory ↔ IsCoherentRing R :=
  ⟨fun _ ↦ isCoherentRing_of_hasWeakKernels_finiteProjectiveModules R, fun _ ↦ inferInstance⟩

/-- `finitePresentationModules R` is closed under kernels in `ModuleCat R` if and only if `R` is
left coherent. -/
theorem isClosedUnderKernels_finitePresentationModules_iff_isCoherentRing :
    (finitePresentationModules R).IsClosedUnderKernels ↔ IsCoherentRing R :=
  ⟨fun _ ↦
    have : HasKernels (finitePresentationModules R).FullSubcategory := inferInstance
    have := hasWeakKernels_finiteProjectiveModules_of_hasWeakKernels_finitePresentationModules R
    isCoherentRing_of_hasWeakKernels_finiteProjectiveModules R,
   fun _ ↦ inferInstance⟩

/-- `(finitePresentationModules R).FullSubcategory` has kernels if and only if `R` is left
coherent. -/
theorem hasKernels_finitePresentationModules_iff_isCoherentRing :
    HasKernels (finitePresentationModules R).FullSubcategory ↔ IsCoherentRing R :=
  ⟨fun _ ↦
    have := hasWeakKernels_finiteProjectiveModules_of_hasWeakKernels_finitePresentationModules R
    isCoherentRing_of_hasWeakKernels_finiteProjectiveModules R,
   fun _ ↦ inferInstance⟩

/-- `(finitePresentationModules R).FullSubcategory` is abelian if and only if `R` is left coherent.
-/
theorem nonempty_abelian_finitePresentationModules_iff_isCoherentRing :
    Nonempty (Abelian (finitePresentationModules R).FullSubcategory) ↔ IsCoherentRing R :=
  ⟨fun ⟨_⟩ ↦ hasKernels_finitePresentationModules_iff_isCoherentRing.mp inferInstance,
   fun _ ↦ ⟨inferInstance⟩⟩

/-- `(finitePresentationModules R).FullSubcategory` is abelian if and only if `proj R` has weak
kernels. -/
theorem nonempty_abelian_finitePresentationModules_iff_hasWeakKernels :
    Nonempty (Abelian (finitePresentationModules R).FullSubcategory) ↔
      HasWeakKernels (finiteProjectiveModules R).FullSubcategory :=
  nonempty_abelian_finitePresentationModules_iff_isCoherentRing.trans
    hasWeakKernels_finiteProjectiveModules_iff_isCoherentRing.symm

end TauCeti
