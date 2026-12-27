/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# The domain action of permutations on functions

The permutations of a type `α` act on the functions `α → ι` through their action on the domain;
this is Mathlib's action of `(Equiv.Perm α)ᵈᵐᵃ`. The action is reindexing: a permutation `σ` sends
`f` to `f ∘ σ` (`DomMulAct.perm_smul_eq_comp`).
-/

public section

namespace DomMulAct

/-- The domain action of a permutation on a function is precomposition with the permutation. -/
theorem perm_smul_eq_comp {α ι : Type*} (g : (Equiv.Perm α)ᵈᵐᵃ) (f : α → ι) :
    g • f = f ∘ ⇑(mk.symm g : Equiv.Perm α) := by
  funext a
  rw [smul_apply, Equiv.Perm.smul_def, Function.comp_apply]

end DomMulAct
