/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Distributing a power over a chain of linear maps

If `C (j + 1) ∘ Y = B j ∘ C j`, a power of `Y` before a chain can be moved into the
successive steps: one copy at each step, starting at the last. The maps `B j` have
varying domains and codomains and need not be endomorphisms.
-/

public section

namespace LinearMap

/-- Suppose that inserting `Y` before the `(j + 1)`-st prefix `C (j + 1)` is the same as applying
`B j` after `C j`. If `D` is the chain formed from the `B j`, then `C n` after `Y ^ n` agrees with
`D n`. No commutation or invertibility of `Y` is required. -/
theorem comp_pow_eq_of_succ_comp_eq {R : Type*} [Semiring R] {V : ℕ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (C D : ∀ j, V 0 →ₗ[R] V j) (Y : Module.End R (V 0))
    (B : ∀ j, V j →ₗ[R] V (j + 1)) {n : ℕ} (h₀ : C 0 = D 0)
    (hC : ∀ j < n, (C (j + 1)).comp Y = (B j).comp (C j))
    (hD : ∀ j < n, D (j + 1) = (B j).comp (D j)) :
    (C n).comp (Y ^ n) = D n := by
  induction n with
  | zero => simpa only [pow_zero, Module.End.one_eq_id, LinearMap.comp_id] using h₀
  | succ n ih =>
    have hp := ih (fun j hj ↦ hC j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hD j (Nat.lt_succ_of_lt hj))
    rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hC n (Nat.lt_succ_self n),
      LinearMap.comp_assoc, hp, hD n (Nat.lt_succ_self n)]

end LinearMap
