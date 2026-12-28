/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.LinearRecurrence.NatShift
import TauCeti.LinearAlgebra.Dual.Basis

/-!
# The forward shift on the solution space of a recurrence

The shift restricts to the solution space. In the initial-value basis, powers of its
matrix recover each term by evaluating the shifted solution at zero.
-/

public section

open Module
open scoped Matrix

namespace LinearRecurrence

variable {R : Type*} [CommSemiring R] (E : LinearRecurrence R)

/-- The forward shift on solutions of a linear recurrence. -/
def solutionShift : End R E.solSpace :=
  (LinearMap.funLeft R R Nat.succ).restrict fun u hu ↦ by
    rw [← E.is_sol_iff_mem_solSpace] at hu ⊢
    intro k
    simp only [LinearMap.funLeft_apply, Nat.succ_eq_add_one]
    simpa only [Nat.add_right_comm k 1] using hu (k + 1)

/-- A single forward shift reads the next entry. -/
@[simp]
theorem solutionShift_apply (u : E.solSpace) (i : ℕ) :
    (E.solutionShift u).val i = u.val (i + 1) := by
  rw [solutionShift, LinearMap.coe_restrict_apply, LinearMap.funLeft_apply]

/-- Advancing a solution by `k` steps shifts every index by `k`. -/
@[simp]
theorem solutionShift_pow_apply (k : ℕ) (u : E.solSpace) (i : ℕ) :
    ((E.solutionShift ^ k) u).val i = u.val (i + k) := by
  rw [solutionShift, Module.End.pow_restrict, LinearMap.coe_restrict_apply,
    TauCeti.funLeft_succ_pow_apply]

/-- In the initial-value basis the transition matrix shifts the solution, and
evaluation at index zero reads off the requested term. -/
theorem sum_solutionShift_pow_repr (k : ℕ) (u : E.solSpace) :
    let A := LinearMap.toMatrix E.basis E.basis E.solutionShift
    ∑ i, (E.basis i).val 0 * (A ^ k *ᵥ ⇑(E.basis.repr u)) i = u.val k := by
  dsimp only
  rw [LinearMap.toMatrix_pow, LinearMap.toMatrix_mulVec_repr]
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply,
    solutionShift_pow_apply, zero_add, mul_comm] using
    E.basis.sum_repr_mul_apply ((LinearMap.proj 0).comp E.solSpace.subtype)
      ((E.solutionShift ^ k) u)

end LinearRecurrence
