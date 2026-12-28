/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.LocallyNilpotent

/-!
# Word kernels and negation

Negating a family of endomorphisms does not affect its word kernels. This allows commuting
sum bounds to be used for differences, in particular on spaces of linear maps.
-/

public section

namespace Module.End

/-- Changing the sign of each operator preserves every word kernel. -/
@[simp]
theorem wordKer_neg {ι R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (g : ι → End R V) (d : ℕ) : wordKer (fun i ↦ -g i) d = wordKer g d := by
  induction d with
  | zero => simp
  | succ d ih =>
    ext x
    rw [mem_wordKer_succ, ih, mem_wordKer_succ]
    simp only [LinearMap.neg_apply, mem_wordKer_iff, map_neg, neg_eq_zero]

end Module.End
