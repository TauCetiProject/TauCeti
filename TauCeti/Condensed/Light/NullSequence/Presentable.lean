/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.Condensed.Light.NullSequence.Basic

import Mathlib.CategoryTheory.Presentable.Retracts
import TauCeti.Condensed.Light.Colimits

/-!
# Finite presentability of the null-sequence module

The null-sequence module is a retract of the free light condensed module on the convergent
sequence, which is finitely presentable, so it is finitely presentable.

See Rodríguez Camargo, *Notes on Solid Geometry*, Definition 3.2.1.
-/

public section

universe u

open CategoryTheory LightCondensed

namespace TauCeti

variable (R : Type u) [Ring R]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The null-sequence module is finitely presentable, as a retract of the free module on the
convergent sequence. -/
instance isFinitelyPresentable_nullSeq : IsFinitelyPresentable.{u} (nullSeq R) := by
  have : IsFinitelyPresentable.{u}
      ((lightProfiniteToLightCondSet ⋙ free R).obj (Under.mk inftyPoint.{u}).right) :=
    LightProfinite.isFinitelyPresentable_free R _
  exact (reducedLightFreeRetract R (Under.mk inftyPoint)).isCardinalPresentable
    (Cardinal.aleph0 : Cardinal.{u})

end TauCeti
