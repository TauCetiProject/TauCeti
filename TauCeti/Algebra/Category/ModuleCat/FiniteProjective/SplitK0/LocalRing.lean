/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.SplitK0.Rank
import TauCeti.RingTheory.LocalRing.Module

/-!
# Split `K₀` of finitely generated projective modules over a local ring

Over a possibly noncommutative local ring `B`, every finitely generated projective module is free
(`Module.free_of_projective_of_isLocalRing`). Hence `SplitK0` of finitely generated projective
`B`-modules is isomorphic to `ℤ` (`TauCeti.FiniteProjectiveModules.rankEquiv`) and in particular
torsion-free (`TauCeti.FiniteProjectiveModules.isAddTorsionFree_splitK0`).

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter I, Lemma 2.2.
-/

public section

namespace TauCeti

universe u

/-- Over a possibly noncommutative local ring every finitely generated projective module is free,
so the split `K₀` of finitely generated projective modules is `ℤ`
(`TauCeti.FiniteProjectiveModules.rankEquiv`) and in particular torsion-free. -/
instance FiniteProjectiveModules.isAddTorsionFree_splitK0 (B : Type u) [Ring B] [IsLocalRing B] :
    IsAddTorsionFree (SplitK0.{u} (finiteProjectiveModules B).FullSubcategory) :=
  let e := rankEquiv B fun P ↦
    have := Module.free_of_projective_of_isLocalRing (R := B) (M := P.obj)
    inferInstance
  e.injective.isAddTorsionFree e.toAddMonoidHom

end TauCeti
