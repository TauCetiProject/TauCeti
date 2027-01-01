/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Condensed.Module
public import TauCeti.Algebra.Homology.MacLaneCubical.Augmentation

import TauCeti.Algebra.Homology.MacLaneCubical.ModuleCat
import TauCeti.Algebra.Homology.MacLaneCubical.Sheaf

/-!
# Mac Lane's cubical construction for condensed modules

Let `A` be a condensed abelian group, or more generally a condensed module over a ring `R` for which
`ℤ ⟶ R` is an epimorphism of rings (`Algebra.IsEpi ℤ R`). The cubical construction
(`CategoryTheory.Functor.macLaneComplex`) of the functor `A ↦ R[A]` is a complex
`⋯ ⟶ R[A⁴] ⟶ R[A²] ⟶ R[A]` of free condensed modules on finite powers of `A`. This file shows that
it computes `A` in degree `0` (`CondensedMod.quasiIsoAt_macLaneAugmentation_app_zero`).

Its homology in each degree is an additive functor of `A`
(`CategoryTheory.Functor.additive_macLaneComplex_comp_homologyFunctor`), although `A ↦ R[A]` is not.
The terms are free condensed modules on the condensed sets `Aʳ`, out of which derived maps are
condensed cohomology groups.

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture IV.
-/

public section

universe u

open CategoryTheory Limits Condensed TauCeti

namespace CondensedMod

variable {R : Type (u + 1)} [Ring R]

/-- If `ℤ ⟶ R` is an epimorphism of rings, then the complex `⋯ ⟶ R[A⁴] ⟶ R[A²] ⟶ R[A]` of free
condensed modules on finite powers of a condensed module `A` computes `A` in degree `0`: the
sequence `R[A²] ⟶ R[A] ⟶ A ⟶ 0` is exact. If `ℤ ⟶ R` is surjective, the hypothesis holds by
`Algebra.isEpi_of_surjective_algebraMap`. -/
theorem quasiIsoAt_macLaneAugmentation_app_zero [Algebra.IsEpi ℤ R]
    (A : CondensedMod.{u} R) :
    QuasiIsoAt ((freeForgetAdjunction R).counit.macLaneAugmentation.app A) 0 :=
  Sheaf.quasiIsoAt_macLaneAugmentation_adjunction_counit_app_zero _ (ModuleCat.adj R)
    ModuleCat.quasiIsoAt_macLaneAugmentation_app_zero A

end CondensedMod
