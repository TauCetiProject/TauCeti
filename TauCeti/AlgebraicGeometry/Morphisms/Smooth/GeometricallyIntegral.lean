/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
import TauCeti.CategoryTheory.Limits.MorphismProperty

/-!
# Geometric integrality of smooth, geometrically connected morphisms

After base change to a field, a smooth scheme is locally Noetherian with regular local rings.
Its local rings are therefore domains, and connectedness implies integrality via
`TauCeti.AlgebraicGeometry.Smooth.isIntegral_of_connectedSpace`.

Over a field, a connected scheme with a rational point is geometrically connected
(`TauCeti.geometricallyConnected_of_section`). Hence a connected scheme smooth over a field with a
rational point is geometrically integral. Smoothness is needed here: the connected scheme
`Spec k[x, y] ⧸ (x y)` has the rational point `(0, 0)` but is not irreducible.

## Main declarations

* `TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral`: a smooth, geometrically connected
  morphism is geometrically integral.
* `TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section`: a connected scheme smooth
  over a field with a rational point is geometrically integral.
* `TauCeti.AlgebraicGeometry.Smooth.smooth_and_geometricallyConnected_of_isLimit_fan`: finite
  products of smooth, geometrically connected schemes over a base are smooth and geometrically
  connected.

## References

* [The Stacks Project, Lemma 33.25.10 (0CDW)](https://stacks.math.columbia.edu/tag/0CDW), for the
  geometric integrality of a smooth connected scheme with a rational point.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- A smooth, geometrically connected morphism of schemes is geometrically integral. -/
instance (priority := low) Smooth.geometricallyIntegral {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    [GeometricallyConnected f] : GeometricallyIntegral f := by
  constructor
  intro K _ y Z fst snd h
  have : Smooth snd := MorphismProperty.of_isPullback h inferInstance
  have : ConnectedSpace Z := GeometricallyConnected.geometrically_connectedSpace y fst snd h
  exact Smooth.isIntegral_of_connectedSpace snd

/-- A smooth morphism of relative dimension one that is geometrically connected, such as a smooth
geometrically connected family of curves, is geometrically integral. This is an instance path to
`Smooth.geometricallyIntegral`, which cannot infer `Smooth f` from `SmoothOfRelativeDimension 1 f`
on its own. -/
instance (priority := low) geometricallyIntegral_of_smoothOfRelativeDimension_one
    {X Y : Scheme.{u}} (f : X ⟶ Y) [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] :
    GeometricallyIntegral f :=
  have := SmoothOfRelativeDimension.smooth 1 f
  inferInstance

open CategoryTheory.Limits in
/-- **Finite products of smooth, geometrically connected schemes.** The product over `S` of finitely
many schemes `X i` smooth and geometrically connected over `S` is smooth and geometrically connected
over `S`. -/
theorem Smooth.smooth_and_geometricallyConnected_of_isLimit_fan {S : Scheme.{u}} {ι : Type*}
    [Finite ι] {X : ι → Over S} {c : Fan X} (hc : IsLimit c) [∀ i, Smooth (X i).hom]
    [∀ i, GeometricallyConnected (X i).hom] :
    Smooth c.pt.hom ∧ GeometricallyConnected c.pt.hom := by
  let P : MorphismProperty Scheme.{u} := @Smooth ⊓ @GeometricallyConnected
  have : P.IsStableUnderBaseChange := .inf
  have : P.IsMultiplicative :=
    { id_mem Y := ⟨inferInstance, ⟨fun K _ y Z fst snd h ↦ by
        have := h.isIso_snd_of_isIso
        exact snd.homeomorph.connectedSpace_iff.mpr inferInstance⟩⟩
      comp_mem f g := fun ⟨_, _⟩ ⟨_, _⟩ ↦ ⟨inferInstance, .comp f g⟩ }
  have := Over.ConstructProducts.over_finiteProducts_of_finiteWidePullbacks (B := S)
  have := Over.isClosedUnderFiniteProducts P (X := S)
  exact (P.overObj (X := S)).prop_of_isLimit_fan hc fun i ↦ ⟨inferInstance, inferInstance⟩

/-- **A connected smooth scheme with a rational point is geometrically integral.** If `X` is a
connected scheme, `f : X ⟶ Spec k` is smooth over a field `k`, and `f` has a section `s`, then
`X ×_k Spec K` is integral for every field `K` over `k`. -/
theorem Smooth.geometricallyIntegral_of_section {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} [Smooth f] [ConnectedSpace X] {s : Spec (.of k) ⟶ X}
    (hs : s ≫ f = 𝟙 _) : GeometricallyIntegral f :=
  have := geometricallyConnected_of_section hs
  inferInstance

end AlgebraicGeometry

end TauCeti
