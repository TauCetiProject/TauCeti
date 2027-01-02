/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.LeftExact
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import TauCeti.CategoryTheory.Preadditive.Mono

/-!
# Full subcategories closed under kernels or cokernels

Let `C` be a category with zero morphisms, and let `P : ObjectProperty C`. If `P` is
closed under kernels (or under cokernels), then `P` is closed under isomorphisms
(`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isClosedUnderKernels`,
`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isClosedUnderCokernels`), since any
isomorphic object is a kernel (resp. cokernel) of a zero morphism. Closure under limits of shape
`WalkingParallelPair` implies closure under kernels
(`CategoryTheory.ObjectProperty.isClosedUnderKernels_of_isClosedUnderLimitsOfShape`), since a
kernel of `f` is a limit of the parallel pair `f, 0`; dually for cokernels
(`CategoryTheory.ObjectProperty.isClosedUnderCokernels_of_isClosedUnderColimitsOfShape`).
In particular, the essential image of a fully faithful functor `L : C ⥤ D` is closed under kernels
when `C` has equalizers and `L` preserves them, and under cokernels when `C` has coequalizers and
`L` preserves them (`CategoryTheory.Functor.isClosedUnderKernels_essImage`,
`CategoryTheory.Functor.isClosedUnderCokernels_essImage`), by Mathlib's closure of the essential
image under the limits and colimits that `L` preserves.

If `C` has a zero object, a weaker closure is enough: that `P` holds for the last term of a short
exact sequence whose first two terms satisfy `P`. Then `P` is closed under isomorphisms
(`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_prop_X₃`), and it holds for `0` as soon
as it holds for some object (`CategoryTheory.ObjectProperty.prop_zero_of_prop_X₃`).

When `C` is preadditive with kernels and `P` is closed under kernels, the inclusion
`P.ι : P.FullSubcategory ⥤ C` preserves monomorphisms
(`CategoryTheory.ObjectProperty.preservesMonomorphisms_ι`). Dually, when `C` has cokernels and `P`
is closed under cokernels, `P.ι` preserves epimorphisms
(`CategoryTheory.ObjectProperty.preservesEpimorphisms_ι`).

When `C` is preadditive with a zero object and finite products and `P` contains zero and is closed
under finite products, closure under kernels implies that `P.ι` preserves finite limits; dually,
closure under cokernels implies that `P.ι` preserves finite colimits. Thus finite limits and
colimits in the full subcategory are computed in `C`. In particular, when `C` is abelian and `P` is
closed under kernels, cokernels and finite products, `P.ι` is exact for Mathlib's inherited abelian
structure on `P.FullSubcategory` (`Mathlib.CategoryTheory.Abelian.Subcategory`).

These combine Mathlib's preservation of kernels and cokernels by `P.ι`
(`ObjectProperty.preservesKernels_ι`, `ObjectProperty.preservesCokernels_ι`) with the fact that an
additive functor preserving kernels (cokernels) preserves finite limits (colimits),
`Functor.preservesFiniteLimits_of_preservesKernels`.

In any preadditive category, a retract `X` of `Y` is the kernel of the complementary idempotent
`𝟙 Y - r.r ≫ r.i` (via `CategoryTheory.Limits.isSplitMonoEqualizes` and
`CategoryTheory.Preadditive.isLimitKernelForkOfFork`), so any object property closed under kernels
is automatically stable under retracts (`isStableUnderRetracts_of_isClosedUnderKernels`).
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

section IsClosedUnderIsomorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (P : ObjectProperty C)

/-- A property of objects closed under kernels is closed under isomorphisms: if `X` lies
in `P` and `e : X ≅ Y`, then `Y` is a kernel of the zero morphism `X ⟶ X` via `e.inv`. -/
instance (priority := 100) isClosedUnderIsomorphisms_of_isClosedUnderKernels
    [P.IsClosedUnderKernels] : P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX :=
    P.prop_of_isLimit_kernelFork
      (IsKernel.isoKernel (0 : X ⟶ X) e.inv (KernelFork.IsLimit.ofId (0 : X ⟶ X) rfl) e.symm
        (by simp))
      hX hX

/-- A property of objects closed under cokernels is closed under isomorphisms: if `X` lies
in `P` and `e : X ≅ Y`, then `Y` is a cokernel of the zero morphism `X ⟶ X` via `e.hom`. -/
instance (priority := 100) isClosedUnderIsomorphisms_of_isClosedUnderCokernels
    [P.IsClosedUnderCokernels] : P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX :=
    P.prop_of_isColimit_cokernelCofork
      (IsCokernel.cokernelIso (0 : X ⟶ X) e.hom (CokernelCofork.IsColimit.ofId (0 : X ⟶ X) rfl) e
        (by simp))
      hX hX

variable [HasZeroObject C] (prop_X₃ : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)

open scoped ZeroObject

include prop_X₃

/-- Let `P` be a property of objects such that the last term of a short exact sequence satisfies
`P` whenever the first two terms do. If `P` holds for some object `X`, then it holds for the zero
object, by the short exact sequence `0 ⟶ X ⟶ X ⟶ 0 ⟶ 0`. -/
theorem prop_zero_of_prop_X₃ {X : C} (hX : P X) : P 0 := by
  let S := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp)
  have h := TauCeti.IsKernelCokernelPair.of_isIso_f_of_isZero S (isZero_zero C)
  have := h.hasHomology
  exact prop_X₃ S h.shortExact hX hX

/-- A property of objects is closed under isomorphisms if the last term of a short exact sequence
satisfies it whenever the first two terms do: if `X` lies in `P` and `e : X ≅ Y`, then
`0 ⟶ 0 ⟶ X ⟶ Y ⟶ 0` is short exact. -/
theorem isClosedUnderIsomorphisms_of_prop_X₃ : P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    let S := ShortComplex.mk (0 : 0 ⟶ X) e.hom (by simp)
    have h := TauCeti.IsKernelCokernelPair.of_isIso_g_of_isZero S (isZero_zero C)
    have := h.hasHomology
    exact prop_X₃ S h.shortExact (P.prop_zero_of_prop_X₃ prop_X₃ hX) hX

end IsClosedUnderIsomorphisms

section IsClosedUnderKernels

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (P : ObjectProperty C)

/-- A property of objects closed under limits of shape `WalkingParallelPair` is closed under
kernels: a kernel of `f : X ⟶ Y` is a limit of the parallel pair `f, 0`. -/
theorem isClosedUnderKernels_of_isClosedUnderLimitsOfShape
    [P.IsClosedUnderLimitsOfShape WalkingParallelPair] : P.IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact P.prop_of_isLimit hk (by rintro (_ | _) <;> assumption)

/-- A property of objects closed under colimits of shape `WalkingParallelPair` is closed under
cokernels: a cokernel of `f : X ⟶ Y` is a colimit of the parallel pair `f, 0`. -/
theorem isClosedUnderCokernels_of_isClosedUnderColimitsOfShape
    [P.IsClosedUnderColimitsOfShape WalkingParallelPair] : P.IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact P.prop_of_isColimit hk (by rintro (_ | _) <;> assumption)

end IsClosedUnderKernels

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Functor

open Limits

section EssImage

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms D] (L : C ⥤ D) [L.Full]
  [L.Faithful]

/-- The essential image of a fully faithful functor is closed under kernels when the source has
equalizers and the functor preserves them. -/
instance isClosedUnderKernels_essImage [HasLimitsOfShape WalkingParallelPair C]
    [PreservesLimitsOfShape WalkingParallelPair L] : L.essImage.IsClosedUnderKernels :=
  L.essImage.isClosedUnderKernels_of_isClosedUnderLimitsOfShape

/-- The essential image of a fully faithful functor is closed under cokernels when the source has
coequalizers and the functor preserves them. -/
instance isClosedUnderCokernels_essImage [HasColimitsOfShape WalkingParallelPair C]
    [PreservesColimitsOfShape WalkingParallelPair L] : L.essImage.IsClosedUnderCokernels :=
  L.essImage.isClosedUnderCokernels_of_isClosedUnderColimitsOfShape

end EssImage

end CategoryTheory.Functor

namespace CategoryTheory.ObjectProperty

open Limits

section IsStableUnderRetracts

/-- A property of objects in a preadditive category that is closed under kernels is stable under
retracts: a retract `X` of `Y` is the kernel of the complementary idempotent `𝟙 Y - r.r ≫ r.i`. -/
instance (priority := 100) isStableUnderRetracts_of_isClosedUnderKernels {C : Type*}
    [Category* C] [Preadditive C] (P : ObjectProperty C) [P.IsClosedUnderKernels] :
    P.IsStableUnderRetracts where
  of_retract r hY :=
    P.prop_of_isLimit_kernelFork
      (Preadditive.isLimitKernelForkOfFork (isSplitMonoEqualizes r.i)) hY hY

end IsStableUnderRetracts

section PreservesMono

variable {C : Type*} [Category* C] [Preadditive C] (P : ObjectProperty C)

/-- In a preadditive category with kernels, the inclusion of the full subcategory of a property
closed under kernels preserves monomorphisms. -/
instance preservesMonomorphisms_ι [HasKernels C] [P.IsClosedUnderKernels] :
    P.ι.PreservesMonomorphisms :=
  have := P.preservesKernels_ι
  Functor.preservesMonomorphisms_of_preservesKernels P.ι

/-- In a preadditive category with cokernels, the inclusion of the full subcategory of a property
closed under cokernels preserves epimorphisms. -/
instance preservesEpimorphisms_ι [HasCokernels C] [P.IsClosedUnderCokernels] :
    P.ι.PreservesEpimorphisms :=
  have := P.preservesCokernels_ι
  Functor.preservesEpimorphisms_of_preservesCokernels P.ι

end PreservesMono

section ExactInclusion

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasFiniteProducts C]
  (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderFiniteProducts]

/-- The inclusion of a full subcategory containing zero and closed under finite products and
kernels preserves finite limits. -/
instance preservesFiniteLimits_ι [HasKernels C] [P.IsClosedUnderKernels] :
    PreservesFiniteLimits P.ι :=
  have := P.preservesKernels_ι
  -- The source category inherits biproducts and equalizers from its products and kernels.
  have : HasBinaryBiproducts P.FullSubcategory := .of_hasBinaryProducts
  have := Preadditive.hasEqualizers_of_hasKernels (C := P.FullSubcategory)
  Functor.preservesFiniteLimits_of_preservesKernels P.ι

/-- The inclusion of a full subcategory containing zero and closed under finite products and
cokernels preserves finite colimits. -/
instance preservesFiniteColimits_ι [HasCokernels C] [P.IsClosedUnderCokernels] :
    PreservesFiniteColimits P.ι :=
  have := P.preservesCokernels_ι
  -- The source category inherits finite coproducts (as biproducts) and coequalizers from its
  -- products and cokernels.
  have : HasBinaryBiproducts P.FullSubcategory := .of_hasBinaryProducts
  have : HasFiniteBiproducts P.FullSubcategory := .of_hasFiniteProducts
  have := Preadditive.hasCoequalizers_of_hasCokernels (C := P.FullSubcategory)
  Functor.preservesFiniteColimits_of_preservesCokernels P.ι

end ExactInclusion

/-- Closure under finite coproducts and cokernels implies closure under finite colimits. -/
theorem isClosedUnderFiniteColimits_of_isClosedUnderCokernels
    {C : Type*} [Category* C] [Preadditive C] [HasFiniteCoproducts C] [HasCokernels C]
    (P : ObjectProperty C) [P.IsClosedUnderFiniteCoproducts] [P.IsClosedUnderCokernels] :
    P.IsClosedUnderFiniteColimits where
  isClosedUnderColimitsOfShape J _ _ := by
    let : HasBinaryBiproducts P.FullSubcategory := .of_hasBinaryCoproducts
    let : HasCoequalizers P.FullSubcategory := Preadditive.hasCoequalizers_of_hasCokernels
    let : HasFiniteColimits P.FullSubcategory :=
      hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
    have := P.preservesCokernels_ι
    have := Functor.preservesCoequalizers_of_preservesCokernels P.ι
    have : PreservesFiniteCoproducts P.ι := ⟨fun _ ↦ inferInstance⟩
    have := preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts P.ι
    exact P.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι J

end CategoryTheory.ObjectProperty
