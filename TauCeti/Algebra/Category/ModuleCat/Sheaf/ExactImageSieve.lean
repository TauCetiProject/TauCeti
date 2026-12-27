/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.ExactImageSieve
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Exactness of sheaves of modules and local lifts of kernel sections

A complex `M₁ ⟶ M₂ ⟶ M₃` of sheaves of modules on a site is exact if and only if every section of
`M₂` killed by `M₂ ⟶ M₃` comes from `M₁` locally. The same condition on a complex of presheaves of
modules says that its sheafification is exact, so exactness can be checked on sections before
sheafifying. This is how to treat constructions such as exterior powers, which are defined as
sheafifications and whose sections are not known directly.

"Locally" is expressed by `CategoryTheory.Presheaf.imageSieve`: the sieve of morphisms `V ⟶ U`
along which the restriction of a section over `U` lies in the image is a covering sieve.

Throughout, presheaves of abelian groups on the site have weak sheafifications, and the local
isomorphisms are the locally bijective maps
(`CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective`).

## Main declarations

* `PresheafOfModules.exact_map_sheafification_iff`: the criterion for the sheafification of a short
  complex of presheaves of modules.
* `CategoryTheory.ShortComplex.sheafOfModules_exact_iff_imageSieve_mem`: the criterion for a short
  complex of sheaves of modules.
-/

public section

open CategoryTheory

universe v v' u u'

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasWeakSheafify J AddCommGrpCat.{v}]

/-- **Exactness of a sheafified complex of modules.** The sheafification of a complex
`P₁ ⟶ P₂ ⟶ P₃` of presheaves of modules is exact if and only if every section `x` of `P₂` with image
zero in `P₃` lifts to `P₁` locally: its image sieve under `P₁ ⟶ P₂` is a covering sieve. -/
theorem PresheafOfModules.exact_map_sheafification_iff {R₀ : Cᵒᵖ ⥤ RingCat.{u}} (α : R₀ ⟶ R.obj)
    [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    (S : ShortComplex (PresheafOfModules.{v} R₀)) :
    (S.map (sheafification α)).Exact ↔
      ∀ ⦃U : C⦄ (x : S.X₂.obj (Opposite.op U)), S.g.app (Opposite.op U) x = 0 →
        Presheaf.imageSieve ((toPresheaf R₀).map S.f) x ∈ J U := by
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{v}
  -- Forgetting the module structures commutes with sheafification: Mathlib's
  -- `PresheafOfModules.sheafificationCompToSheaf` is an identity isomorphism.
  exact ((S.map (sheafification α)).exact_map_iff_of_faithful (SheafOfModules.toSheaf R)).symm.trans
    (S.map (toPresheaf R₀)).exact_map_presheafToSheaf_iff

/-- **Exactness is local lifting of kernel sections.** A complex `M₁ ⟶ M₂ ⟶ M₃` of sheaves of
modules is exact if and only if every section `x` of `M₂` with image zero in `M₃` lifts to `M₁`
locally: its image sieve under `M₁ ⟶ M₂` is a covering sieve. -/
theorem CategoryTheory.ShortComplex.sheafOfModules_exact_iff_imageSieve_mem
    (S : ShortComplex (SheafOfModules.{v} R)) :
    S.Exact ↔ ∀ ⦃U : C⦄ (x : S.X₂.val.obj (Opposite.op U)), S.g.val.app (Opposite.op U) x = 0 →
      Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map S.f.val) x ∈ J U := by
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{v}
  -- By definition `((toSheaf R).map f).hom` is `(PresheafOfModules.toPresheaf R.obj).map f.val`.
  exact (S.exact_map_iff_of_faithful (SheafOfModules.toSheaf R)).symm.trans
    (S.map (SheafOfModules.toSheaf R)).exact_iff_imageSieve_mem
