/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.FormalScheme.Basic

/-!
# Flat morphisms of formal schemes

A morphism `f : X ⟶ Y` of formal schemes is *flat* (`TauCeti.FormalScheme.Flat`) if all its maps of
local rings `𝒪_{Y,f(x)} → 𝒪_{X,x}` are flat. Open immersions, in particular isomorphisms and the
inclusions of open formal subschemes, are flat, and flat morphisms are closed under composition. A
morphism of ordinary schemes is flat as a morphism of formal schemes if and only if it is flat
(`TauCeti.FormalScheme.flat_ofScheme_map_iff`).

Inverse image of modules along a flat morphism is exact; see
`TauCeti.FormalScheme.Modules.preservesFiniteLimits_pullback_of_flat`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 6.7.1 and 6.7.2.
-/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

/-- A morphism `f : X ⟶ Y` of formal schemes is **flat** if the map of local rings
`𝒪_{Y,f(x)} → 𝒪_{X,x}` is flat for every point `x` of `X`. -/
@[mk_iff]
class Flat (f : X ⟶ Y) : Prop where
  /-- The maps of local rings of a flat morphism are flat. -/
  flat_stalkMap (f) (x : X) : (f.hom.stalkMap x).hom.Flat

/-- Open immersions of formal schemes are flat. -/
instance (priority := 900) Flat.of_isOpenImmersion (f : X ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f)] : Flat f where
  flat_stalkMap x := .of_bijective (stalkMap_bijective_of_isOpenImmersion f x)

/-- Isomorphisms of formal schemes are flat. -/
instance (priority := 900) Flat.of_isIso (f : X ⟶ Y) [IsIso f] : Flat f :=
  .of_isOpenImmersion f

/-- The identity is flat. -/
instance Flat.id (X : FormalScheme.{u}) : Flat (𝟙 X) :=
  .of_isIso _

/-- A composite of flat morphisms of formal schemes is flat. -/
instance Flat.comp (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [Flat g] : Flat (f ≫ g) where
  flat_stalkMap x := by
    -- `h` is stated separately because its two sides have the same source only by definition: the
    -- point `(f ≫ g).hom.base x` unfolds to `g.hom.base (f.hom.base x)`.
    have h : (f ≫ g).hom.stalkMap x = g.hom.stalkMap (f.hom.base x) ≫ f.hom.stalkMap x :=
      LocallyRingedSpace.stalkMap_comp f.hom g.hom x
    rw [h]
    exact (Flat.flat_stalkMap g _).comp (Flat.flat_stalkMap f x)

/-- A morphism of schemes is flat as a morphism of formal schemes if and only if it is flat. -/
@[simp]
theorem flat_ofScheme_map_iff {S T : Scheme.{u}} (f : S ⟶ T) :
    Flat (ofScheme.map f) ↔ AlgebraicGeometry.Flat f :=
  -- `ofScheme.map f` keeps the morphism of locally ringed spaces of `f` (`ofScheme_map`), so both
  -- sides are the flatness of the same maps of local rings.
  (flat_iff _).trans (AlgebraicGeometry.Flat.iff_flat_stalkMap f).symm

/-- A flat morphism of schemes is flat as a morphism of formal schemes. -/
instance {S T : Scheme.{u}} (f : S ⟶ T) [AlgebraicGeometry.Flat f] : Flat (ofScheme.map f) :=
  (flat_ofScheme_map_iff f).mpr inferInstance

/-- A flat morphism of schemes is flat as a morphism of formal schemes. This is the previous
instance with source and target in the form `S.toFormalScheme`, to which `simp` rewrites
`ofScheme.obj S`; instance search does not see that the two are equal. -/
instance {S T : Scheme.{u}} (f : S ⟶ T) [AlgebraicGeometry.Flat f] :
    Flat (X := S.toFormalScheme) (Y := T.toFormalScheme) (ofScheme.map f) :=
  (flat_ofScheme_map_iff f).mpr inferInstance

end TauCeti.FormalScheme
