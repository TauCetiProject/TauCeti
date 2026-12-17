/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic

/-!
# Normal epimorphisms

A normal epimorphism with a kernel is a cokernel of its kernel inclusion.
This is dual to `CategoryTheory.NormalMono.isLimitKernelForkCokernelπ`.
-/

public section

namespace CategoryTheory

open Limits

/-- Every normal epimorphism is a cokernel of its kernel inclusion. -/
noncomputable def NormalEpi.isColimitCokernelCoforkKernelι {C : Type*} [Category* C]
    [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) [hf : NormalEpi f] [HasKernel f] :
    IsColimit (CokernelCofork.ofπ f (kernel.condition f)) :=
  isCokernelOfComp (kernel.lift f hf.g hf.w) hf.g hf.isColimit
    (kernel.condition f) (kernel.lift_ι f hf.g hf.w)

end CategoryTheory
