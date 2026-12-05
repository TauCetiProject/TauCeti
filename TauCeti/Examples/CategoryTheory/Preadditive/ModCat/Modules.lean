/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
import TauCeti.Algebra.Category.ModuleCat.CartanMap.PrincipalIdealRing
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveDimension
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.RestrictedYoneda

/-!
# Tests: finitely generated and finitely presented functors on categories of modules

* For an infinite-dimensional vector space `K` over a field `k`, the restriction of `(-, K)` to
  finite-dimensional spaces is not finitely generated: a morphism `u : Y ⟶ K` from a
  finite-dimensional space through which every morphism from a finite-dimensional space factors
  would be surjective.
* For `C = proj ℤ`, the finitely generated projective (that is, free) abelian groups, kernels
  exist, since a subgroup of a finitely generated free abelian group is finitely generated and
  free. So every finitely presented functor on `proj ℤ` has projective dimension at most two.
-/

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u

/-- **For `C = mod k`, the restriction of `(-, K)` to finite-dimensional spaces is not finitely
generated** when `K` is infinite-dimensional: every vector `v ∈ K` is the image of the map
`k ⟶ K` sending `1` to `v`, so a right approximation `u : Y ⟶ K` by a finite-dimensional `Y`
would be surjective. -/
example (k : Type u) [Field k] (K : ModuleCat.{u} k) (hK : ¬ Module.Finite k K) :
    ¬ IsFinitelyGeneratedFunctor ((ModuleCat.isFG k).restrictedPreadditiveYoneda.obj K) := by
  rw [ObjectProperty.isFinitelyGeneratedFunctor_restrictedPreadditiveYoneda_obj_iff]
  rintro ⟨Y, hY, u, hu⟩
  have := (ModuleCat.isFG_iff Y).1 hY
  refine hK (Module.Finite.of_surjective u.hom fun v ↦ ?_)
  obtain ⟨h, hh⟩ := hu (ModuleCat.of k k) ((ModuleCat.isFG_iff _).2 inferInstance)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k K v))
  exact ⟨h.hom 1, by simpa using congrArg (fun f ↦ f.hom 1) hh⟩

/-- **For `C = proj ℤ` every finitely presented functor has projective dimension at most two**,
since `proj ℤ` has kernels: a subgroup of a finitely generated free abelian group is finitely
generated and free (`TauCeti.isClosedUnderSubobjects_finiteProjectiveModules`). -/
example (F : (isFinitelyPresentedFunctor
      (finiteProjectiveModules.{0} ℤ).FullSubcategory).FullSubcategory) :
    HasProjectiveDimensionLE F 2 :=
  hasProjectiveDimensionLE_two_of_hasKernels F

end TauCeti
