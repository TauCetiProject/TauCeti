/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
# Upper bounds for partial products of tuples

If every entry of a tuple is at most `a`, then its `i`-th partial product is at most `a ^ i`. The
lower bounds, for entries at least `1` or at least `a`, are in
`TauCeti.Algebra.Order.BigOperators.Fin`.

## Main results

* `Fin.partialProd_le_pow`, `Fin.partialSum_le_nsmul`: if every entry of `f` is at most `a`, then
  `Fin.partialProd f i ≤ a ^ i` (`Fin.partialSum f i ≤ i • a`).
-/

public section

namespace Fin

/-- If every entry of a tuple is at most `a`, then its `i`-th partial product is at most `a ^ i`. -/
@[to_additive /-- If every entry of a tuple is at most `a`, then its `i`-th partial sum is at most
`i • a`. -/]
theorem partialProd_le_pow {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]
    {n : ℕ} {f : Fin n → M} {a : M} (hf : ∀ i, f i ≤ a) (i : Fin (n + 1)) :
    partialProd f i ≤ a ^ (i : ℕ) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [partialProd_succ, val_succ, pow_succ]
    exact mul_le_mul' ih (hf i)

end Fin
