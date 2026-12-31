/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.Antilinear
public import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure.Standard

/-!
# The self-duality of `ℂ²` given by its quaternionic structure

The standard quaternionic structure `J(a, b) = (-conj b, conj a)` on `ℂ²` is antiunitary and squares
to `-1`, so its cup is a self-duality of `ℂ²` with zigzag sign `-1`.

## Main declarations

* `TauCeti.FDHilbertCat.isSignedCup_cup_stdQuaternionicStructure`: the cup of the standard
  quaternionic structure has sign `-1`.
-/

public section

open CategoryTheory

namespace TauCeti.FDHilbertCat

/-- The antiunitary `J(a, b) = (-conj b, conj a)` of `ℂ²` squares to `-1`, so its cup is a
self-duality of `ℂ²` with sign `-1`. -/
theorem isSignedCup_cup_stdQuaternionicStructure :
    IsSignedCup (-1) (LinearMap.cup (X := of ℂ (EuclideanSpace ℂ (Fin 2)))
      (Y := of ℂ (EuclideanSpace ℂ (Fin 2))) stdQuaternionicStructure.toLinearMap) :=
  (LinearMap.isSignedCup_cup_iff _).2 fun x ↦
    (stdQuaternionicStructure_stdQuaternionicStructure x).trans (by simp)

end TauCeti.FDHilbertCat
