/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Morphisms.Integral.ClosedPoints

/-!
# Fibres integral over the residue field

For a morphism `f : X ⟶ Y`, suppose the structure map of the fibre over `y` to `Spec κ(y)`
is integral. Since the spectrum of a field is T₁, `Scheme.Hom.t1Space_of_isIntegralHom`
implies that every point is closed in the fibre, even when the fibre is infinite
(`Scheme.Hom.t1Space_fiber_of_isIntegralHom_fiberToSpecResidueField`).
If `f` is integral, the hypothesis holds for every `y`
(`Scheme.Hom.isIntegralHom_fiberToSpecResidueField`).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The structure morphism of a fibre of an integral morphism is integral. -/
instance isIntegralHom_fiberToSpecResidueField [IsIntegralHom f] (y : Y) :
    IsIntegralHom (f.fiberToSpecResidueField y) :=
  -- The structure map is the second projection in the defining pullback of the fibre.
  inferInstanceAs (IsIntegralHom (pullback.snd f (Y.fromSpecResidueField y)))

/-- If the fibre over `y` is integral over `Spec κ(y)`, every point is closed in that fibre. -/
instance t1Space_fiber_of_isIntegralHom_fiberToSpecResidueField (y : Y)
    [IsIntegralHom (f.fiberToSpecResidueField y)] : T1Space (f.fiber y) :=
  (f.fiberToSpecResidueField y).t1Space_of_isIntegralHom

end AlgebraicGeometry.Scheme.Hom
