/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Maximal nonnegative subspaces contain the radical

By Sylvester's law of inertia, a subspace `W` on which a quadratic form `Q` over an ordered field
is nonnegative has dimension at most `dim M - sigNeg Q`
(`QuadraticForm.sigPos_add_finrank_le_of_nonpos` applied to `-Q`). This file shows that a
nonnegative subspace of exactly that dimension contains the radical of `Q`
(`QuadraticForm.radical_le_of_finrank_add_sigNeg_eq`): adding radical vectors to `W` keeps `Q`
nonnegative, so by maximality it adds nothing.

This is the linear algebra behind the stability of Kirwan's minimal degeneracy under submersions:
at a critical point of `f ∘ π`, the kernel of `dπ` lies in the radical of the Hessian, hence in
every maximal positive semidefinite subspace of it.
-/

public section

open Module QuadraticMap

namespace QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [FiniteDimensional K M]

/-- **A maximal positive semidefinite subspace contains the radical.** If a quadratic form is
nonnegative on a subspace `W` whose dimension is the dimension of the space minus the negative
index, the largest dimension a nonnegative subspace can have, then `W` contains the radical. -/
theorem radical_le_of_finrank_add_sigNeg_eq (Q : QuadraticForm K M) {W : Submodule K M}
    (hW : ∀ x ∈ W, 0 ≤ Q x) (hdim : finrank K W + sigNeg Q = finrank K M) : Q.radical ≤ W := by
  have hnn : ∀ x ∈ W ⊔ Q.radical, (-Q) x ≤ 0 := fun x hx ↦ by
    obtain ⟨w, hw, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
    rw [neg_apply, neg_nonpos, add_comm, (mem_radical_iff'.1 hr).2 w]
    exact hW w hw
  have hle := sigPos_add_finrank_le_of_nonpos hnn
  rw [sigPos_neg] at hle
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : W ≤ W ⊔ Q.radical) (by omega)
  exact heq ▸ le_sup_right

end QuadraticForm
