/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic

/-!
# Rigidity of morphisms into an unramified scheme

Let `s : Y ⟶ Z` be separated, unramified and locally of finite type, for instance finite étale.
Two morphisms `f, g : X ⟶ Y` over `Z` agree on an open and closed subscheme of `X`, their
equalizer. If `X` is connected, `f` and `g` are therefore equal as soon as they agree on one
nonempty test scheme `W ⟶ X`, for instance at one residue field point of `X`
(`TauCeti.AlgebraicGeometry.ext_of_preconnectedSpace_of_formallyUnramified`).

## References

* The Stacks Project, [Tag 024T](https://stacks.math.columbia.edu/tag/024T).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {W X Y Z : Scheme.{u}}

/-- **Morphisms from a connected scheme into a separated unramified scheme are determined on any
nonempty test scheme.** Neither a reduced source nor a dominant test morphism is needed. -/
theorem ext_of_preconnectedSpace_of_formallyUnramified [PreconnectedSpace X] [Nonempty W]
    {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] [FormallyUnramified s] [LocallyOfFiniteType s]
    (h : f ≫ s = g ≫ s) (q : W ⟶ X) (hq : q ≫ f = q ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let W' : Over Z := Over.mk (q ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  let q' : W' ⟶ X' := Over.homMk q
  have : IsSeparated Y'.hom := ‹IsSeparated s›
  have : FormallyUnramified Y'.hom := ‹FormallyUnramified s›
  have : LocallyOfFiniteType Y'.hom := ‹LocallyOfFiniteType s›
  have : PreconnectedSpace X'.left := ‹PreconnectedSpace X›
  -- the equalizer is an open and closed subscheme of `X`, and it receives a morphism from `W`
  have hclopen : IsClopen (Set.range (equalizer.ι f' g').left) :=
    ⟨(equalizer.ι f' g').left.isClosedEmbedding.isClosed_range,
      (equalizer.ι f' g').left.isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range (equalizer.ι f' g').left).Nonempty :=
    ⟨_, (equalizer.lift q' (by ext1; exact hq) : W' ⟶ equalizer f' g').left
      (Classical.arbitrary W), rfl⟩
  have : Surjective (equalizer.ι f' g').left := ⟨Set.range_eq_univ.1 (hclopen.eq_univ hne)⟩
  have : IsIso (equalizer.ι f' g').left :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  rw [← cancel_epi (equalizer.ι f' g').left]
  exact congrArg (fun k ↦ k.left) (equalizer.condition f' g')

end TauCeti.AlgebraicGeometry
