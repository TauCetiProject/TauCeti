/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Tactic.Abel

/-!
# The first-order expansion of powers of a distributive action

Let a monoid `G` act distributively on an additive commutative group `A`, and let `σ : G`. If
`σ - 1` maps `A` into an additive subgroup `I` and `I` into an additive subgroup `J`, then the
powers of `σ` act to first order like multiples of `σ`:
`σ ^ m x - x ≡ m (σ x - x)` modulo `J`.

## Main results

* `TauCeti.pow_smul_sub_sub_nsmul_mem`: `σ ^ m • x - x - m • (σ • x - x) ∈ J`.
-/

public section

namespace TauCeti

variable {G : Type*} [Monoid G] {A : Type*} [AddCommGroup A] [DistribMulAction G A]

/-- If `σ - 1` maps `A` into an additive subgroup `I` and `I` into an additive subgroup `J`, then
the powers of `σ` act to first order like multiples of `σ`: `σ ^ m x - x ≡ m (σ x - x)` modulo
`J`. -/
theorem pow_smul_sub_sub_nsmul_mem {I J : AddSubgroup A} {σ : G}
    (hI : ∀ x : A, σ • x - x ∈ I) (hJ : ∀ y ∈ I, σ • y - y ∈ J) (m : ℕ) (x : A) :
    σ ^ m • x - x - m • (σ • x - x) ∈ J := by
  -- Every power of `σ` moves `x` by an element of `I`.
  have hy (k : ℕ) : σ ^ k • x - x ∈ I := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ← sub_add_sub_cancel _ (σ ^ k • x)]
      exact add_mem (hI _) ih
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : σ ^ (m + 1) • x - x - (m + 1) • (σ • x - x) =
        (σ ^ m • x - x - m • (σ • x - x)) + (σ • (σ ^ m • x - x) - (σ ^ m • x - x)) := by
      simp only [pow_succ', mul_smul, smul_sub, add_nsmul, one_nsmul]
      abel
    rw [hsplit]
    exact add_mem ih (hJ _ (hy m))

end TauCeti
