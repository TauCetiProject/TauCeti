/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Powers of basis elements in the group algebra of a circle group

In the group algebra `R[𝕜/pℤ]` of the circle group `AddCircle p`, written multiplicatively, the
basis element at the class of `x : 𝕜` raised to the `k`th power is the basis element at the class
of `k * x`: `(r e_[x]) ^ k = rᵏ e_[k x]`. For `p = 1` over `ℚ` this is the normal form
`e_[1/m] ^ k = e_[k/m]` of the rational characters in `R[ℚ/ℤ]`.

## Main results

* `MonoidAlgebra.single_ofAdd_coe_pow`: `(r e_[x]) ^ k = rᵏ e_[k x]` in `R[𝕜/pℤ]`.
-/

public section

namespace MonoidAlgebra

variable {R 𝕜 : Type*} [Semiring R] [Ring 𝕜] {p : 𝕜}

/-- In the group algebra of the circle group `AddCircle p`, the `k`th power of the basis element
`r e_[x]` at the class of `x` is `rᵏ e_[k x]`. -/
theorem single_ofAdd_coe_pow (x : 𝕜) (r : R) (k : ℕ) :
    single (Multiplicative.ofAdd (x : AddCircle p)) r ^ k =
      single (Multiplicative.ofAdd ((k * x : 𝕜) : AddCircle p)) (r ^ k) := by
  rw [single_pow, ← ofAdd_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul]

end MonoidAlgebra
