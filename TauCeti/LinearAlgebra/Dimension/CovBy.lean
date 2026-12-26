/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Cover
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Covering relation and dimension in the lattice of subspaces

In the lattice of subspaces of a vector space, a subspace `B` of finite dimension covers `A` exactly
when it contains `A` and its dimension is one more than that of `A`. So the lattice of subspaces of
a finite-dimensional space is graded by the dimension, and its saturated chains are the chains along
which the dimension goes up by one at each step.

## Main results

* `Submodule.covBy_iff_le_and_finrank_eq_add_one`: `A ⋖ B ↔ A ≤ B ∧ dim B = dim A + 1`.
-/

public section

open Module

namespace Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A finite-dimensional subspace `B` covers a subspace `A` exactly when `A ≤ B` and
`dim B = dim A + 1`. -/
theorem covBy_iff_le_and_finrank_eq_add_one {A B : Submodule K V} [FiniteDimensional K B] :
    A ⋖ B ↔ A ≤ B ∧ finrank K B = finrank K A + 1 := by
  suffices h : A ≤ B → (A ⋖ B ↔ finrank K B = finrank K A + 1) from
    ⟨fun hAB ↦ ⟨hAB.le, (h hAB.le).1 hAB⟩, fun ⟨hle, hAB⟩ ↦ (h hle).2 hAB⟩
  intro hle
  have hquot := finrank_quotient_add_finrank (A.comap B.subtype)
  rw [(comapSubtypeEquivOfLe hle).finrank_eq] at hquot
  rw [covBy_iff_quot_is_simple hle, isSimpleModule_iff_finrank_eq_one, ← hquot]
  omega

end Submodule
