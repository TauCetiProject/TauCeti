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
its compatibility with fibre products, isomorphisms and Zariski-local descent on the target:

* `TauCeti.AlgebraicGeometry.GeometricallyIntegral.pullback_fst_comp`: the fibre product of two
  geometrically integral morphisms is geometrically integral over the base when the first
  morphism is locally of finite type, and
  `TauCeti.AlgebraicGeometry.GeometricallyIntegral.comp_of_isPullback` is the same statement for
  an arbitrary cartesian square.
* `TauCeti.AlgebraicGeometry.GeometricallyIntegral.isIntegral_pullback`: the fibre of a
  geometrically integral morphism over a field-valued point is integral.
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

/-- The fibre product of two geometrically integral morphisms is geometrically integral over
the base when the first morphism is locally of finite type. -/
theorem GeometricallyIntegral.pullback_fst_comp {X Y T : Scheme.{u}} (f : X ⟶ T) (g : Y ⟶ T)
    [GeometricallyIntegral f] [GeometricallyIntegral g] [LocallyOfFiniteType f] :
    GeometricallyIntegral (pullback.fst f g ≫ f) := by
  constructor
  intro K _ b Z p h H
  let q := pullback.fst b f
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.fst b f))
  have : IsIntegral (pullback b f) := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (pullback.fst b f))
  have : IsLocallyNoetherian (pullback b f) := LocallyOfFiniteType.isLocallyNoetherian q
  exact IsIntegral.of_isIso ((IsPullback.pullback_map (IsPullback.of_hasPullback b f)
    (IsPullback.of_hasPullback b g)).flip.isoPullback.hom ≫ H.isoPullback.inv)

/-- The fibre `Spec k ×_S X` of a geometrically integral morphism `f : X ⟶ S` over a point
`g : Spec k ⟶ S` with values in a field is integral. -/
instance GeometricallyIntegral.isIntegral_pullback {k : Type u} [Field k] {X S : Scheme.{u}}
    (f : X ⟶ S) [GeometricallyIntegral f] (g : Spec (.of k) ⟶ S) : IsIntegral (pullback g f) :=
  GeometricallyIntegral.geometrically_isIntegral g _ _ (IsPullback.of_hasPullback g f).flip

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

/-- For a cartesian square `P = X ×_T Y` of geometrically integral morphisms `f : X ⟶ T` and
`g : Y ⟶ T`, with `f` locally of finite type, the composite `P ⟶ X ⟶ T` is geometrically integral.
This is `GeometricallyIntegral.pullback_fst_comp` for an arbitrary cartesian square. -/
theorem GeometricallyIntegral.comp_of_isPullback {P X Y T : Scheme.{u}} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ T} {g : Y ⟶ T} (H : IsPullback fst snd f g) [GeometricallyIntegral f]
    [GeometricallyIntegral g] [LocallyOfFiniteType f] : GeometricallyIntegral (fst ≫ f) := by
  rw [← H.isoPullback_hom_fst, Category.assoc]
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral _ _).2
    (GeometricallyIntegral.pullback_fst_comp f g)

/-- `GeometricallyIntegral` is Zariski-local on the target. -/
instance isZariskiLocalAtTarget_geometricallyIntegral :
    IsZariskiLocalAtTarget @GeometricallyIntegral :=
  GeometricallyIntegral.eq_geometrically ▸ inferInstance

end AlgebraicGeometry

end TauCeti
