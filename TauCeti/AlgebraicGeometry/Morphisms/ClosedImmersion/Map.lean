/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-! # Closed immersions induced by changing a pullback factor -/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Changing the second factor of a fibre product by a closed immersion gives a
closed immersion of the fibre products. -/
instance isClosedImmersion_pullback_mapSnd {X Y S T : Scheme} (i : X ⟶ Y)
    [IsClosedImmersion i] (f : Y ⟶ S) (π : T ⟶ S) :
    IsClosedImmersion (pullback.mapSnd π f (i ≫ f) i rfl) :=
  MorphismProperty.of_isPullback (isPullback_mapSnd_snd i f rfl π).flip inferInstance

end AlgebraicGeometry
