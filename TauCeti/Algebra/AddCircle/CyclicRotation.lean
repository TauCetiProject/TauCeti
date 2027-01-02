/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Algebra.AddCircle

/-!
# The rotation of order `n` of a circle

The class of `p / n` in the circle `𝕜 ⧸ p ℤ` generates the subgroup of order `n`. Group actions and
representations of the circle are written multiplicatively, so this file records that element in
`Multiplicative (AddCircle p)`, where it is the rotation by `p / n`.

## Main definitions

* `TauCeti.cyclicRotation`: the rotation by `p / n`, in multiplicative notation.

## Main results

* `TauCeti.cyclicRotation_pow`: its `k`-th power is the rotation by `p * (k / n)`.
* `TauCeti.cyclicRotation_pow_self`: its `n`-th power is `1`.
* `TauCeti.orderOf_cyclicRotation`: it has order `n`, for a nonzero period in characteristic zero
  and positive `n`.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [DivisionRing 𝕜] (p : 𝕜)

/-- The rotation by `p / n` of the circle `𝕜 ⧸ p ℤ`, in multiplicative notation. For a nonzero
period in characteristic zero and positive `n` it generates the cyclic subgroup of order `n`
(`TauCeti.orderOf_cyclicRotation`). -/
def cyclicRotation (n : ℕ) : Multiplicative (AddCircle p) :=
  .ofAdd ((p / n : 𝕜) : AddCircle p)

/-- Unfolding formula for `TauCeti.cyclicRotation`. -/
theorem cyclicRotation_def (n : ℕ) :
    cyclicRotation p n = .ofAdd ((p / n : 𝕜) : AddCircle p) :=
  (rfl)

/-- The `k`-th power of the rotation by `p / n` is the rotation by `p * (k / n)`. -/
theorem cyclicRotation_pow (n k : ℕ) :
    cyclicRotation p n ^ k = .ofAdd ((p * (k / n) : 𝕜) : AddCircle p) := by
  rw [cyclicRotation, ← ofAdd_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc,
    Nat.cast_comm, mul_div_assoc]

/-- The `n`-th power of the rotation by `p / n` is the identity. -/
@[simp]
theorem cyclicRotation_pow_self (n : ℕ) : cyclicRotation p n ^ n = 1 := by
  rw [cyclicRotation, ← ofAdd_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp
    (AddCircle.coe_period_div_mem_torsionBy p), ofAdd_zero]

/-- For a nonzero period in characteristic zero and positive `n`, the rotation by `p / n` has order
exactly `n`. -/
theorem orderOf_cyclicRotation [CharZero 𝕜] [NeZero p] {n : ℕ} (hn : 0 < n) :
    orderOf (cyclicRotation p n) = n := by
  rw [cyclicRotation, orderOf_ofAdd_eq_addOrderOf, AddCircle.addOrderOf_period_div_of_ne_zero p hn]

end TauCeti
