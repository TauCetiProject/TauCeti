/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Support
public import TauCeti.AlgebraicGeometry.Modules.Derived.Support
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.BasicOpen
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Tilde.Stalk

/-!
# Supports of complexes `M~` on an affine scheme

For a commutative ring `A` and an object `M` of the derived category `D(A)`, write `M~` for its
image in `D(𝒪_{Spec A})` under the functor induced by `N ↦ N~`. For a closed subset `Z` of `Spec A`,
`AlgebraicGeometry.Scheme.Modules.derivedSupportedOn_mapDerivedCategory_tilde_obj_iff` says that
`M~` is supported on `Z`, in the sense of
`AlgebraicGeometry.Scheme.Modules.derivedSupportedOn`, if and only if the cohomology modules of `M`
have support in `Z`.

## References

* [Stacks Project, Definition 36.6.1](https://stacks.math.columbia.edu/tag/08DA), for complexes
  supported on a closed subset.
-/

public section

open CategoryTheory DerivedCategory TopologicalSpace

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {A : CommRingCat.{u}} [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- On an affine scheme, the derived tilde of `M` is supported on `Z` if and only if the supports of
the cohomology modules of `M` are contained in `Z`. -/
theorem derivedSupportedOn_mapDerivedCategory_tilde_obj_iff {Z : Closeds (Spec A)}
    {M : DerivedCategory (ModuleCat.{u} A)} :
    derivedSupportedOn Z ((tilde.functor A).mapDerivedCategory.obj M) ↔
      ∀ n : ℤ, _root_.Module.support A ((homologyFunctor (ModuleCat.{u} A) n).obj M) ⊆
        (Z : Set (Spec A)) := by
  let := HasDerivedCategory.standard (Scheme.Opens.toScheme Z.compl).Modules
  rw [derivedSupportedOn_iff, Scheme.Opens.isZero_derivedRestrict_tilde_iff]
  refine forall_congr' fun n ↦ ?_
  have hsupp (N : ModuleCat.{u} A) :
      {x : Spec A | Nontrivial ((tilde N).presheaf.stalk x)} = _root_.Module.support A N :=
    Set.ext fun x ↦ tilde.nontrivial_stalk_iff_mem_support N x
  rw [isZero_restrict_iff_setOf_nontrivial_stalk_subset _ _ (Scheme.Opens.opensRange_ι _), hsupp]
  -- The points of `Spec A` are by definition the primes of `A`, so these are the same subset.
  rfl

end AlgebraicGeometry.Scheme.Modules
