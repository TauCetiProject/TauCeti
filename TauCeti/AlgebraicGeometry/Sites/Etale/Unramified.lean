/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.SourceDescent
public import TauCeti.AlgebraicGeometry.Sites.Etale.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.SourceDescent

/-!
# Unramified morphisms are étale local on the source and on the target

Being unramified, that is, locally of finite type and formally unramified, is a property of
morphisms of schemes which is local on the source and on the target for the étale precoverage and
stable under postcomposition with open immersions. This is what is needed to define unramified
morphisms of algebraic spaces.

## Main results

* `TauCeti.AlgebraicGeometry.Unramified.isLocalAtSource_etalePrecoverage` and
  `TauCeti.AlgebraicGeometry.Unramified.isLocalAtTarget_etalePrecoverage`: étale locality.
* `TauCeti.AlgebraicGeometry.Unramified.respectsRight_isOpenImmersion`: stability under
  postcomposition with open immersions.
-/

public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace TauCeti.AlgebraicGeometry.Unramified

/-- Unramifiedness is local at the source for the étale precoverage: it descends along étale
surjections of the source. -/
instance isLocalAtSource_etalePrecoverage :
    IsLocalAtSource @Unramified.{u} Scheme.etalePrecoverage :=
  let N : MorphismProperty Scheme.{u} := @Unramified
  have : IsZariskiLocalAtSource N := HasRingHomProperty.instIsZariskiLocalAtSource
  have : N.HasOfPrecompProperty (@Surjective ⊓ @Etale) :=
    ⟨fun g f ⟨_, (_ : Etale g)⟩ (_ : Unramified (g ≫ f)) ↦
      have : LocallyOfFiniteType f := LocallyOfFiniteType.of_comp_surjective g f
      Unramified.of_comp_surjective g f⟩
  isLocalAtSource_etalePrecoverage_of_comp_surjective N fun _ _ f (_ : Etale f) ↦ inferInstance

/-- Unramifiedness is local at the target for the étale precoverage, by fpqc descent. -/
instance isLocalAtTarget_etalePrecoverage :
    IsLocalAtTarget @Unramified.{u} Scheme.etalePrecoverage :=
  let N : MorphismProperty Scheme.{u} := @Unramified
  have : IsZariskiLocalAtTarget N := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : N.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  have := descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation N
  have := descendsAlong_surjective_inf_etale N
  have : N.IsStableUnderBaseChangeAgainst @Etale := ⟨fun _ _ _ _ ↦ inferInstance⟩
  isLocalAtTarget_etalePrecoverage_of_descendsAlong N

/-- Unramifiedness is stable under postcomposition with open immersions. -/
instance respectsRight_isOpenImmersion : RespectsRight @Unramified.{u} @IsOpenImmersion :=
  ⟨fun g (_ : IsOpenImmersion g) f (_ : Unramified f) ↦ (inferInstance : Unramified (f ≫ g))⟩

end TauCeti.AlgebraicGeometry.Unramified
