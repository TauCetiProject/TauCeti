/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The Singer construction at an odd prime as an exact functor

Let `A` be the mod `p` Steenrod algebra at an odd prime `p`. This file regards the Singer
construction `M ↦ R₊(M)` as an exact endofunctor of the category of `A`-modules, and the
augmentations `ε : R₊(M) → M` as a natural transformation from it to the identity functor. In this
form the results of homological algebra for exact functors apply to it, such as the comparison of
`Tor`-groups in `TauCeti.isIso_balancedTor_map_app`.

## Main definitions

* `TauCeti.SingerModule.OddPrime.functor`: the Singer construction as a functor. It is additive and
  preserves finite limits and finite colimits.
* `TauCeti.SingerModule.OddPrime.augmentationNatTrans`: the augmentation as a natural
  transformation. Its components are epimorphisms.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v

namespace TauCeti.SingerModule.OddPrime

variable (p : ℕ) [Fact p.Prime]

/-- The Singer construction `M ↦ R₊(M)` as a functor on modules over the mod `p` Steenrod algebra at
an odd prime `p`. -/
@[expose, simps]
def functor : ModuleCat.{v} (OddPrimeSteenrodAlgebra p) ⥤
    ModuleCat.{v} (OddPrimeSteenrodAlgebra p) where
  obj M := .of _ (SingerModule M)
  map f := ModuleCat.ofHom (map f.hom)
  map_id _ := ModuleCat.hom_ext map_id
  map_comp f g := ModuleCat.hom_ext (map_comp g.hom f.hom)

instance : (functor.{v} p).Additive where
  map_add {_ _ f g} := by
    have h : map (f.hom + g.hom) = map f.hom + map g.hom :=
      LinearMap.ext fun _ ↦ SingerModule.ext fun _ ↦ by simp
    exact ModuleCat.hom_ext h

private theorem preservesFiniteLimits_and_preservesFiniteColimits_functor :
    PreservesFiniteLimits (functor.{v} p) ∧ PreservesFiniteColimits (functor.{v} p) :=
  ((functor p).exact_tfae.out 2 4 :).1 fun S hS ↦ ModuleCat.shortComplex_exact _ <|
    map_exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS)

/-- The Singer construction is left exact. -/
instance : PreservesFiniteLimits (functor.{v} p) :=
  (preservesFiniteLimits_and_preservesFiniteColimits_functor p).1

/-- The Singer construction is right exact. -/
instance : PreservesFiniteColimits (functor.{v} p) :=
  (preservesFiniteLimits_and_preservesFiniteColimits_functor p).2

/-- The augmentation `ε : R₊(M) → M` of the Singer construction as a natural transformation. -/
@[expose, simps]
def augmentationNatTrans : functor.{v} p ⟶ 𝟭 _ where
  app _ := ModuleCat.ofHom (augmentation p)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext (augmentation_map f.hom))

instance (M : ModuleCat.{v} (OddPrimeSteenrodAlgebra p)) : Epi ((augmentationNatTrans p).app M) :=
  (ModuleCat.epi_iff_surjective _).2 augmentation_surjective

end TauCeti.SingerModule.OddPrime
