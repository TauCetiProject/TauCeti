/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelIso.Basic

/-!
# The underlying equivalence of an inverse relation isomorphism

The equivalence underlying `f.symm` is the inverse of the equivalence underlying `f`.
-/

public section

namespace RelIso

variable {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}

/-- The equivalence underlying `f.symm` is the inverse of the one underlying `f`. -/
@[simp]
theorem toEquiv_symm (f : r ≃r s) : f.symm.toEquiv = f.toEquiv.symm := (rfl)

/-- The inverse of the equivalence underlying `f` is `f.symm` as a function. -/
@[simp]
theorem coe_symm_toEquiv (f : r ≃r s) : (f.toEquiv.symm : β → α) = f.symm := (rfl)

end RelIso
