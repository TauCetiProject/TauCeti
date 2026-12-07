/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.DualNumber
import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.WeakKernels
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.WeakKernels

/-!
# Tests: weak kernels of finitely generated free and projective modules

* Over a Noetherian ring, the finitely generated free modules have weak kernels, given by a finite
  free module mapping onto the kernel. So do the finitely generated projective modules, and by the
  Freyd-Auslander criterion the finitely presented functors on them form an abelian category.
* For `B = k[ε]/(ε²)`, the category `proj B` has weak kernels.
-/

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u

/-- Over a Noetherian ring, finitely generated free modules have weak kernels. -/
example (R : Type u) [CommRing R] [IsNoetherianRing R] :
    HasWeakKernels (isFreeFiniteModule.{u} R).FullSubcategory :=
  inferInstance

/-- Over a Noetherian ring, the finitely presented functors on finitely generated projective
modules form an abelian category, by the Freyd-Auslander criterion. -/
noncomputable example (R : Type u) [CommRing R] [IsNoetherianRing R] :
    Abelian
      (isFinitelyPresentedFunctor (finiteProjectiveModules R).FullSubcategory).FullSubcategory :=
  inferInstance

/-- For `B = k[ε]/(ε²)`, the category `proj B` has weak kernels. -/
example (k : Type u) [Field k] :
    HasWeakKernels (finiteProjectiveModules (DualNumber k)).FullSubcategory :=
  inferInstance

end TauCeti
