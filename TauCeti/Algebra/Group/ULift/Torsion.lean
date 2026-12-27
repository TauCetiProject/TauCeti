/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Logic.Function.ULift

/-!
# Universe lifts of torsion-free monoids

The universe lift `ULift M` of a torsion-free monoid `M` is torsion-free.

## Main results

* `ULift.instIsMulTorsionFree`, `ULift.instIsAddTorsionFree`: `ULift M` is torsion-free if `M` is.
-/

public section

universe u v

namespace ULift

/-- The universe lift of a torsion-free monoid is torsion-free. -/
@[to_additive /-- The universe lift of a torsion-free additive monoid is torsion-free. -/]
instance instIsMulTorsionFree {M : Type u} [Monoid M] [IsMulTorsionFree M] :
    IsMulTorsionFree (ULift.{v} M) :=
  Function.Injective.isMulTorsionFree (MulEquiv.ulift : ULift.{v} M ≃* M).toMonoidHom
    ULift.down_injective

end ULift
