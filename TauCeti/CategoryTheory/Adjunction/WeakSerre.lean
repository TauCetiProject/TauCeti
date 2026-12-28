/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# The essential image of an exact fully faithful left adjoint is a weak Serre subcategory

Let `L : C ⥤ D` be fully faithful. If `C` has kernels (resp. cokernels) and `L` preserves them, the
essential image of `L` is closed under kernels (resp. cokernels)
(`CategoryTheory.Functor.isClosedUnderKernels_essImage`,
`CategoryTheory.Functor.isClosedUnderCokernels_essImage`), by Mathlib's closure of the essential
image under the limits and colimits that `L` preserves.

If moreover `L` is left adjoint to `R`, with `L` left exact and `R` right exact, the essential image
of `L` is closed under extensions (`CategoryTheory.Adjunction.isClosedUnderExtensions_essImage`).
For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `D` with `X₁` and `X₃` in the essential
image, the counit `L R ⟶ 𝟭` maps the short exact sequence `0 ⟶ L R X₁ ⟶ L R X₂ ⟶ L R X₃ ⟶ 0` to
the given one, and is an isomorphism at the outer terms, as these lie in the essential image of the
fully faithful `L`. By the five lemma it is an isomorphism at `X₂`.

So if `C` and `D` are abelian and `L` and `R` are exact, the essential image of `L` is a weak Serre
subcategory of `D`. This is how the sheaves `π_X⁻¹ F` on the big étale site of a scheme form a weak
Serre subcategory (Stacks, Lemma 59.100.5).

## References

* [Stacks Project, Lemma 59.100.5](https://stacks.math.columbia.edu/tag/0F0H), first paragraph of
  the proof.
* [Stacks Project, Lemma 12.10.3](https://stacks.math.columbia.edu/tag/0754), weak Serre
  subcategories.
-/

public section

namespace CategoryTheory

open Limits

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} [L.Full] [L.Faithful]

namespace Functor

variable (L)

/-- The essential image of a fully faithful functor preserving kernels is closed under kernels. -/
instance isClosedUnderKernels_essImage [HasZeroMorphisms D]
    [HasLimitsOfShape WalkingParallelPair C] [PreservesLimitsOfShape WalkingParallelPair L] :
    L.essImage.IsClosedUnderKernels :=
  L.essImage.isClosedUnderKernels_of_isClosedUnderLimitsOfShape

/-- The essential image of a fully faithful functor preserving cokernels is closed under
cokernels. -/
instance isClosedUnderCokernels_essImage [HasZeroMorphisms D]
    [HasColimitsOfShape WalkingParallelPair C] [PreservesColimitsOfShape WalkingParallelPair L] :
    L.essImage.IsClosedUnderCokernels :=
  L.essImage.isClosedUnderCokernels_of_isClosedUnderColimitsOfShape

end Functor

namespace Adjunction

variable {R : D ⥤ C} (adj : L ⊣ R)
include adj

/-- **The essential image of a left exact fully faithful left adjoint with right exact right
adjoint is closed under extensions.** The counit compares a short exact sequence with its image
under `R ⋙ L`, which is short exact, and is an isomorphism at the outer terms when they lie in the
essential image, so at the middle term by the five lemma. -/
theorem isClosedUnderExtensions_essImage [HasZeroMorphisms C] [Preadditive D] [Balanced D]
    [L.PreservesZeroMorphisms] [R.PreservesZeroMorphisms]
    [PreservesFiniteLimits L] [PreservesFiniteColimits R] :
    L.essImage.IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := adj.leftAdjoint_preservesColimits
    have := adj.rightAdjoint_preservesLimits
    let φ := S.mapNatTrans adj.counit
    have : IsIso φ.τ₁ := adj.isIso_counit_app_iff_mem_essImage.2 h₁
    have : IsIso φ.τ₃ := adj.isIso_counit_app_iff_mem_essImage.2 h₃
    have : IsIso (adj.counit.app S.X₂) :=
      ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ (hS.map_of_exact (R ⋙ L)) hS
    exact adj.mem_essImage_of_counit_isIso S.X₂

end Adjunction

end CategoryTheory
