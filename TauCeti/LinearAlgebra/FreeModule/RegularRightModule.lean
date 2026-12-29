/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Opposite
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The regular right module

A ring `R` is a right module over itself, that is, a module over `Rᵐᵒᵖ`. This file records that this
module is free and finite. Together with the instances of Mathlib for finite products, it follows
that `ι → R` is a finite free right module for every finite type `ι`.
-/

public section

namespace TauCeti

variable (R : Type*) [Semiring R]

/-- The regular right module of a ring is free. -/
instance free_mulOpposite_self : Module.Free Rᵐᵒᵖ R :=
  .of_equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ (M := R)).symm

/-- The regular right module of a ring is finitely generated. -/
instance finite_mulOpposite_self : Module.Finite Rᵐᵒᵖ R :=
  .equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ (M := R)).symm

end TauCeti
