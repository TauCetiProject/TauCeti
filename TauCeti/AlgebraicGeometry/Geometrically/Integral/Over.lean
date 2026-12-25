/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Geometrically.Integral

/-!
# Geometrically integral objects of `Over S`

The product `X ⊗ Y` in `Over S` of two geometrically integral `S`-schemes, the first locally of
finite type over `S`, is geometrically integral over `S`
(`TauCeti.AlgebraicGeometry.GeometricallyIntegral.pullback_fst_comp`). This instance makes the
domains of the structure maps of a monoid object of `Over S`, and of its axioms, available where
geometric integrality over `S` is required. Geometric integrality of the structure morphism is
also preserved by base change `(Over.pullback f).obj Y`, whose structure morphism instance search
does not unfold.

## Main declarations

* `TauCeti.AlgebraicGeometry.geometricallyIntegral_tensorObj_hom`: products of geometrically
  integral `S`-schemes are geometrically integral.
* `TauCeti.AlgebraicGeometry.geometricallyIntegral_over_pullback_obj_hom`: the base change of a
  geometrically integral `S`-scheme is geometrically integral.

The instance that the unit is geometrically integral,
`TauCeti.AlgebraicGeometry.geometricallyIntegral_tensorUnit_hom`, lives in
`TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}}

/-- The product in `Over S` of two geometrically integral `S`-schemes, the first locally of finite
type over `S`, is geometrically integral over `S`. -/
instance geometricallyIntegral_tensorObj_hom (X Y : Over S) [GeometricallyIntegral X.hom]
    [GeometricallyIntegral Y.hom] [LocallyOfFiniteType X.hom] :
    GeometricallyIntegral (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]
  exact GeometricallyIntegral.pullback_fst_comp _ _

/-- The base change in `Over` of a geometrically integral structure morphism is geometrically
integral. -/
instance geometricallyIntegral_over_pullback_obj_hom {S' : Scheme.{u}} (f : S' ⟶ S)
    (Y : Over S) [GeometricallyIntegral Y.hom] :
    GeometricallyIntegral ((Over.pullback f).obj Y).hom :=
  inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd Y.hom f))

end TauCeti.AlgebraicGeometry
