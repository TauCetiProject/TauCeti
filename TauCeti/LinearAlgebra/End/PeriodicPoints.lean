/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# Periodic points of an endomorphism of a Noetherian module

The periodic points of a linear endomorphism `f` of a Noetherian module have a common period `N`.
Thus on a periodic point `x` the power `f ^ n` depends only on `n` modulo `N`, with `N` independent
of `x`. For a square matrix over `ℂ` this bounds all powers uniformly on the periodic vectors, even
when the powers are unbounded on the whole space. Over an algebraically closed field of
characteristic zero, the periodic points are the vectors in the sum of the eigenspaces of `f` for
roots of unity.

## Main results

* `Module.End.exists_pos_forall_mem_periodicPts_isPeriodicPt`: the common period.
-/

public section

open Function

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [IsNoetherian R M]

/-- **The periodic points of an endomorphism of a Noetherian module have a common period.** -/
theorem exists_pos_forall_mem_periodicPts_isPeriodicPt (f : Module.End R M) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ periodicPts f, IsPeriodicPt f N x := by
  let P (n : ℕ) : Submodule R M := LinearMap.eqLocus (f ^ n.factorial) 1
  have hP (n : ℕ) (x : M) : x ∈ P n ↔ IsPeriodicPt f n.factorial x := by
    simp [P, IsPeriodicPt, IsFixedPt, pow_apply_eq_iterate]
  have hmono : Monotone P := fun m n hmn x hx ↦
    (hP n x).mpr (((hP m x).mp hx).trans_dvd (Nat.factorial_dvd_factorial hmn))
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr ‹_› ⟨P, hmono⟩
  refine ⟨N.factorial, N.factorial_pos, fun x ⟨n, hn, hx⟩ ↦ (hP N x).mp ?_⟩
  have h : P N = P (max N n) := hN _ (le_max_left N n)
  rw [h, hP]
  exact hx.trans_dvd (Nat.dvd_factorial hn (le_max_right N n))

end Module.End
