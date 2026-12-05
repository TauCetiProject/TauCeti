/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FGModuleCat.RestrictedYoneda
import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.PrincipalIdealRing
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveDimension

/-!
# Tests: finitely generated and finitely presented functors on categories of modules

* For an infinite-dimensional vector space `K` over a field `k`, the restriction of `(-, K)` to
  finite-dimensional spaces is not finitely generated, by the library criterion that it is finitely
  generated exactly when `K` is finitely generated.
* For `C = proj ℤ`, the finitely generated projective (that is, free) abelian groups, kernels
  exist, since a subgroup of a finitely generated free abelian group is finitely generated and
  free. So every finitely presented functor on `proj ℤ` has projective dimension at most two.
-/

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u

/-- **For `C = mod k`, the restriction of `(-, K)` to finite-dimensional spaces is not finitely
generated** when `K` is infinite-dimensional
(`ModuleCat.isFinitelyGeneratedFunctor_restrictedPreadditiveYoneda_isFG_obj_iff_finite`). -/
example (k : Type u) [Field k] (K : ModuleCat.{u} k) (hK : ¬ Module.Finite k K) :
    ¬ IsFinitelyGeneratedFunctor ((ModuleCat.isFG k).restrictedPreadditiveYoneda.obj K) :=
  fun h ↦ hK ((ModuleCat.isFinitelyGeneratedFunctor_restrictedPreadditiveYoneda_isFG_obj_iff_finite
    K).1 h)

/-- **For `C = proj ℤ` every finitely presented functor has projective dimension at most two**,
since `proj ℤ` has kernels: a subgroup of a finitely generated free abelian group is finitely
generated and free (`TauCeti.isClosedUnderSubobjects_finiteProjectiveModules`). -/
example (F : (isFinitelyPresentedFunctor
      (finiteProjectiveModules.{0} ℤ).FullSubcategory).FullSubcategory) :
    HasProjectiveDimensionLE F 2 :=
  hasProjectiveDimensionLE_two_of_hasKernels F

end TauCeti
