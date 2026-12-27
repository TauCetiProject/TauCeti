/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import TauCeti.AlgebraicGeometry.Limits.LocallyRingedSpace

/-!
# Analytification preserves fibre products

Let `X ⟶ S` and `Y ⟶ S` be morphisms of complex schemes locally of finite type. Then `X ×_S Y` is
locally of finite type over `ℂ`, and its analytification is the fibre product of `X^an` and `Y^an`
over `S^an` in the category of complex analytic spaces
(`TauCeti.complexSchemeAnalytification.isPullback_map`). In particular this fibre product of
analytic spaces exists. No separatedness or quasi-compactness is assumed.

The reason is formal, given that the fibre product of schemes has its universal property for all
locally ringed spaces (`AlgebraicGeometry.Scheme.isPullback_toLRSHom`): a morphism from an analytic
space `A` to `(X ×_S Y)^an` is a morphism `A ⟶ X ×_S Y` of locally ringed spaces over `ℂ`, which is
a pair of morphisms to `X` and `Y` over `S`, which is a pair of morphisms to `X^an` and `Y^an` over
`S^an`. The same argument shows that analytification preserves all finite limits
(`TauCeti.complexSchemeAnalytification.preservesFiniteLimits`), so for instance it sends products
over `ℂ` to products and sends the diagonal of `X` over `S` to that of `X^an` over `S^an`.

## Main results

* `TauCeti.LocallyOfFiniteTypeComplexScheme.hasFiniteLimits`: complex schemes locally of finite type
  have finite limits, computed in schemes over `ℂ`.
* `TauCeti.complexSchemeAnalytification.preservesFiniteLimits`: analytification preserves finite
  limits.
* `TauCeti.complexSchemeAnalytification.isPullback_map`: analytification sends cartesian squares to
  cartesian squares.
* `TauCeti.complexSchemeAnalytification.pullbackIso`: the isomorphism of `(X ×_S Y)^an` with the
  fibre product of `X^an` and `Y^an` over `S^an`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII, 1.2.
-/

public noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace TauCeti

namespace LocallyOfFiniteTypeComplexScheme

/-- If a composition is locally of finite type, so is its first factor. -/
private theorem hasOfPostcompProperty :
    MorphismProperty.HasOfPostcompProperty (C := Scheme.{u}) @LocallyOfFiniteType
      @LocallyOfFiniteType where
  of_postcomp f g _ _ := locallyOfFiniteType_of_comp f g

/-- The schemes locally of finite type over `ℂ` are closed under fibre products over `ℂ`. -/
instance isClosedUnderLimitsOfShape_walkingCospan :
    (MorphismProperty.overObj @LocallyOfFiniteType
      (X := Spec (.of (ULift.{u} ℂ)))).IsClosedUnderLimitsOfShape WalkingCospan :=
  have := hasOfPostcompProperty.{u}
  Over.closedUnderLimitsOfShape_pullback _

/-- `Spec ℂ` is locally of finite type over `ℂ`. -/
instance isClosedUnderLimitsOfShape_pempty :
    (MorphismProperty.overObj @LocallyOfFiniteType
      (X := Spec (.of (ULift.{u} ℂ)))).IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
  have : MorphismProperty.ContainsIdentities (C := Scheme.{u}) @LocallyOfFiniteType :=
    ⟨fun _ ↦ inferInstance⟩
  have : MorphismProperty.RespectsIso (C := Scheme.{u}) @LocallyOfFiniteType :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  Over.closedUnderLimitsOfShape_discrete_empty _

/-- Complex schemes locally of finite type have fibre products. -/
instance hasPullbacks : HasPullbacks LocallyOfFiniteTypeComplexScheme.{u} :=
  hasLimitsOfShape_of_closedUnderLimits _ _

/-- Complex schemes locally of finite type have a terminal object, `Spec ℂ`. -/
instance hasTerminal : HasTerminal LocallyOfFiniteTypeComplexScheme.{u} :=
  hasLimitsOfShape_of_closedUnderLimits _ _

/-- Complex schemes locally of finite type have finite limits. -/
instance hasFiniteLimits : HasFiniteLimits LocallyOfFiniteTypeComplexScheme.{u} :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- The inclusion of complex schemes locally of finite type into schemes over `ℂ` preserves finite
limits. -/
instance preservesFiniteLimits_ι :
    PreservesFiniteLimits (MorphismProperty.overObj @LocallyOfFiniteType
      (X := Spec (.of (ULift.{u} ℂ)))).ι :=
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (MorphismProperty.overObj
      @LocallyOfFiniteType (X := Spec (.of (ULift.{u} ℂ)))).ι := inferInstance
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- The forgetful functor from complex schemes locally of finite type to locally ringed spaces over
`ℂ` preserves finite limits. -/
instance preservesFiniteLimits_forgetToLocallyRingedSpace :
    PreservesFiniteLimits forgetToLocallyRingedSpace.{u} :=
  have := PreservesFiniteLimits.overPost (X := Spec (.of (ULift.{u} ℂ)))
    (F := Scheme.forgetToLocallyRingedSpace.{u})
  comp_preservesFiniteLimits (ObjectProperty.ι _)
    (Over.post (X := Spec (.of (ULift.{u} ℂ))) Scheme.forgetToLocallyRingedSpace.{u})

end LocallyOfFiniteTypeComplexScheme

namespace complexSchemeAnalytification

open LocallyOfFiniteTypeComplexScheme (forgetToLocallyRingedSpace)

/-- Morphisms from `A` to `X^an` are morphisms from `A` to `X`, naturally in `X`. -/
private def compCoyonedaIso (A : ComplexAnalyticSpace.{u}) :
    complexSchemeAnalytification.{u} ⋙ coyoneda.obj (op A) ≅
      forgetToLocallyRingedSpace ⋙ coyoneda.obj (op A.obj) :=
  NatIso.ofComponents (fun X ↦ (homEquiv X A).toIso) fun f ↦ by
    ext l
    exact homEquiv_comp_map l f

/-- Analytification preserves every limit which the forgetful functor to locally ringed spaces over
`ℂ` preserves. -/
theorem preservesLimit_of_preservesLimit_forgetToLocallyRingedSpace {J : Type*} [Category* J]
    (K : J ⥤ LocallyOfFiniteTypeComplexScheme.{u})
    [PreservesLimit K forgetToLocallyRingedSpace.{u}] :
    PreservesLimit K complexSchemeAnalytification.{u} where
  preserves hc := ⟨coyonedaJointlyReflectsLimits _ _ fun A ↦
    have : PreservesLimit K (complexSchemeAnalytification.{u} ⋙ coyoneda.obj A) :=
      preservesLimit_of_natIso K (compCoyonedaIso A.unop).symm
    isLimitOfPreserves (complexSchemeAnalytification.{u} ⋙ coyoneda.obj A) hc⟩

/-- **Analytification preserves finite limits.** -/
instance preservesFiniteLimits : PreservesFiniteLimits complexSchemeAnalytification.{u} where
  preservesFiniteLimits _ _ _ :=
    ⟨fun {K} ↦ preservesLimit_of_preservesLimit_forgetToLocallyRingedSpace K⟩

variable {P X Y S : LocallyOfFiniteTypeComplexScheme.{u}}

/-- **Analytification preserves fibre products.** It sends a cartesian square of complex schemes
locally of finite type to a cartesian square of complex analytic spaces. -/
theorem isPullback_map {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback fst snd f g) :
    IsPullback (complexSchemeAnalytification.map fst) (complexSchemeAnalytification.map snd)
      (complexSchemeAnalytification.map f) (complexSchemeAnalytification.map g) :=
  h.map _

variable (f : X ⟶ S) (g : Y ⟶ S)

/-- The analytifications of two morphisms of complex schemes with the same target have a fibre
product in complex analytic spaces. -/
instance hasPullback_map :
    HasPullback (complexSchemeAnalytification.map f) (complexSchemeAnalytification.map g) :=
  (isPullback_map (.of_hasPullback f g)).hasPullback

/-- The analytification of `X ×_S Y` is the fibre product of `X^an` and `Y^an` over `S^an`. -/
def pullbackIso : complexSchemeAnalytification.obj (pullback f g) ≅
    pullback (complexSchemeAnalytification.map f) (complexSchemeAnalytification.map g) :=
  (isPullback_map (.of_hasPullback f g)).isoPullback

/-- The isomorphism `(X ×_S Y)^an ≅ X^an ×_{S^an} Y^an` is compatible with the first projections. -/
@[reassoc (attr := simp)]
theorem pullbackIso_hom_fst : (pullbackIso f g).hom ≫ pullback.fst _ _ =
    complexSchemeAnalytification.map (pullback.fst f g) :=
  IsPullback.isoPullback_hom_fst _

/-- The isomorphism `(X ×_S Y)^an ≅ X^an ×_{S^an} Y^an` is compatible with the second
projections. -/
@[reassoc (attr := simp)]
theorem pullbackIso_hom_snd : (pullbackIso f g).hom ≫ pullback.snd _ _ =
    complexSchemeAnalytification.map (pullback.snd f g) :=
  IsPullback.isoPullback_hom_snd _

/-- The analytification of the diagonal of `X` over `S` is the diagonal of `X^an` over `S^an`. -/
@[reassoc (attr := simp)]
theorem map_diagonal_comp_pullbackIso_hom :
    complexSchemeAnalytification.map (pullback.diagonal f) ≫ (pullbackIso f f).hom =
      pullback.diagonal (complexSchemeAnalytification.map f) := by
  ext1 <;> simp [← Functor.map_comp]

end complexSchemeAnalytification

end TauCeti
