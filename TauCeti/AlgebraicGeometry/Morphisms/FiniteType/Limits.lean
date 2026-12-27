/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

import Mathlib.CategoryTheory.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic

/-!
# Finite limits of schemes locally of finite type over a base

Let `S` be a scheme. The schemes locally of finite type over `S`, as a full subcategory of the
schemes over `S`, are closed under fibre products and contain the terminal object `S`. So they have
finite limits, computed in schemes over `S`. In particular the diagonal of a separated morphism,
formed in this subcategory, is a closed immersion.

## Main results

* `AlgebraicGeometry.LocallyOfFiniteType.hasFiniteLimits_overObj`: schemes locally of finite type
  over `S` have finite limits.
* `AlgebraicGeometry.LocallyOfFiniteType.preservesFiniteLimits_overObj_ι`: these are computed in
  schemes over `S`.
* `AlgebraicGeometry.LocallyOfFiniteType.isClosedImmersion_diagonal_hom_left`: the diagonal of a
  separated morphism is a closed immersion.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.LocallyOfFiniteType

variable {S : Scheme.{u}}

/-- The schemes locally of finite type over `S` are closed under fibre products over `S`. -/
instance isClosedUnderLimitsOfShape_walkingCospan :
    (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).IsClosedUnderLimitsOfShape
      WalkingCospan :=
  have := MorphismProperty.HasOfPostcompProperty.of_le (W := @LocallyOfFiniteType.{u})
    (W' := @LocallyOfFiniteType) ⊤ le_top
  Over.closedUnderLimitsOfShape_pullback _

/-- The base `S` is locally of finite type over `S`. -/
instance isClosedUnderLimitsOfShape_pempty :
    (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).IsClosedUnderLimitsOfShape
      (Discrete PEmpty.{1}) :=
  have : MorphismProperty.ContainsIdentities (C := Scheme.{u}) @LocallyOfFiniteType :=
    ⟨fun _ ↦ inferInstance⟩
  have : MorphismProperty.RespectsIso (C := Scheme.{u}) @LocallyOfFiniteType :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  Over.closedUnderLimitsOfShape_discrete_empty _

/-- Schemes locally of finite type over `S` have fibre products. -/
instance hasPullbacks_overObj :
    HasPullbacks (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).FullSubcategory :=
  hasLimitsOfShape_of_closedUnderLimits _ _

/-- Schemes locally of finite type over `S` have a terminal object, `S`. -/
instance hasTerminal_overObj :
    HasTerminal (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).FullSubcategory :=
  hasLimitsOfShape_of_closedUnderLimits _ _

/-- Schemes locally of finite type over `S` have finite limits. -/
instance hasFiniteLimits_overObj :
    HasFiniteLimits (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).FullSubcategory :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- The inclusion of schemes locally of finite type over `S` into schemes over `S` preserves finite
limits. -/
instance preservesFiniteLimits_overObj_ι :
    PreservesFiniteLimits (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).ι :=
  have : PreservesLimitsOfShape (Discrete PEmpty.{1})
      (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).ι := inferInstance
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- The diagonal of a separated morphism, formed in schemes locally of finite type over `S`, is a
closed immersion. -/
instance isClosedImmersion_diagonal_hom_left
    {X Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).FullSubcategory} (f : X ⟶ Y)
    [IsSeparated f.hom.left] : IsClosedImmersion (pullback.diagonal f).hom.left := by
  let F := (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).ι ⋙ Over.forget _
  -- The fibre product is that of schemes, so this is the diagonal of the morphism of schemes.
  have h : IsPullback (F.map (pullback.fst f f)) (F.map (pullback.snd f f)) (F.map f) (F.map f) :=
    ((IsPullback.of_hasPullback f f).map (ObjectProperty.ι _)).map (Over.forget _)
  have hδ : F.map (pullback.diagonal f) ≫ h.isoPullback.hom = pullback.diagonal (F.map f) := by
    ext1 <;> simp [← Functor.map_comp]
  have hs : IsClosedImmersion (pullback.diagonal (F.map f)) :=
    IsSeparated.isClosedImmersion_diagonal (f := f.hom.left)
  rw [← hδ, MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion] at hs
  exact hs

end AlgebraicGeometry.LocallyOfFiniteType
