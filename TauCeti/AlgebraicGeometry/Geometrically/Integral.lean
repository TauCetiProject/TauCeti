/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Geometrically integral morphisms

Mathlib's `AlgebraicGeometry.GeometricallyIntegral` is stable under base change. This file records
its compatibility with isomorphisms and Zariski-local descent on the target:

* `TauCeti.AlgebraicGeometry.geometricallyIntegral_of_isIso`: an isomorphism of schemes is
  geometrically integral.
* `TauCeti.AlgebraicGeometry.isClosedUnderIsomorphisms_isIntegral`: `AlgebraicGeometry.IsIntegral`
  is closed under scheme isomorphisms.
* `TauCeti.AlgebraicGeometry.respectsIso_geometricallyIntegral`: `GeometricallyIntegral` respects
  isomorphisms.
* `TauCeti.AlgebraicGeometry.isZariskiLocalAtTarget_geometricallyIntegral`: `GeometricallyIntegral`
  is Zariski-local on the target.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- The fibred self-product of a geometrically integral morphism locally of finite type
is geometrically integral over the base. -/
theorem GeometricallyIntegral.pullback_fst_comp_self {X T : Scheme.{u}} (f : X ⟶ T)
    [GeometricallyIntegral f] [LocallyOfFiniteType f] :
    GeometricallyIntegral (pullback.fst f f ≫ f) := by
  constructor
  intro K _ b Z g h H
  let q := pullback.fst b f
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.fst b f))
  have : IsIntegral (pullback b f) := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (pullback.fst b f))
  have : IsLocallyNoetherian (pullback b f) := LocallyOfFiniteType.isLocallyNoetherian q
  let hs := IsPullback.of_hasPullback b f
  exact IsIntegral.of_isIso ((IsPullback.pullback_map hs hs).flip.isoPullback.hom ≫
    H.isoPullback.inv)

/-- An isomorphism of schemes is geometrically integral. -/
lemma geometricallyIntegral_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    GeometricallyIntegral f :=
  ⟨fun _ _ _ _ _ snd h ↦ have := h.isIso_snd_of_isIso; .of_isIso (inv snd)⟩

/-- `AlgebraicGeometry.IsIntegral` is closed under isomorphisms of schemes. -/
instance isClosedUnderIsomorphisms_isIntegral :
    ObjectProperty.IsClosedUnderIsomorphisms _root_.AlgebraicGeometry.IsIntegral :=
  ⟨fun e _ ↦ .of_isIso e.hom⟩

/-- `GeometricallyIntegral` respects isomorphisms on both source and target. -/
instance respectsIso_geometricallyIntegral : MorphismProperty.RespectsIso @GeometricallyIntegral :=
  GeometricallyIntegral.eq_geometrically ▸ inferInstance

/-- `GeometricallyIntegral` is Zariski-local on the target. -/
instance isZariskiLocalAtTarget_geometricallyIntegral :
    IsZariskiLocalAtTarget @GeometricallyIntegral :=
  GeometricallyIntegral.eq_geometrically ▸ inferInstance

end AlgebraicGeometry

end TauCeti
