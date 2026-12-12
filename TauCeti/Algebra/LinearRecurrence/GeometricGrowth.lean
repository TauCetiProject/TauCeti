/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine recursions with geometrically growing forcing

When the nonnegative forcing sequence grows at least geometrically up to a uniform factor, a
first-order affine recursion with a smaller nonnegative multiplier and nonnegative forcing
coefficient is bounded by a constant times the forcing sequence, provided its initial value
is bounded by the initial forcing cost. This estimate applies even if the forcing does not grow
at every step, and is used to bound both the cycle and the total work of full multigrid.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, proof of Proposition 6.7.4, p. 171 (the case of geometric growth by four).
-/

public section

namespace TauCeti

/-- Suppose `n` is nonnegative and `q^k n_j ≤ d q^j n_k` for `j ≤ k`.
If `C ≥ 0`, `0 ≤ p < q`, `w₀ ≤ C n₀` and `wₖ₊₁ ≤ C nₖ₊₁ + p wₖ`, then
`wₖ ≤ (q C d / (q - p)) nₖ` for every `k`. -/
theorem le_mul_of_affine_recursion_of_geometric_growth {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n w : ℕ → K} {C d p q : K}
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hpq : p < q)
    (hn0 : ∀ k, 0 ≤ n k) (hn : ∀ j k, j ≤ k → q ^ k * n j ≤ d * q ^ j * n k)
    (hw0 : w 0 ≤ C * n 0) (hw : ∀ k, w (k + 1) ≤ C * n (k + 1) + p * w k)
    (k : ℕ) : w k ≤ q * C * d / (q - p) * n k := by
  have hq : 0 < q := hp.trans_lt hpq
  have hgap : 0 < q - p := sub_pos.mpr hpq
  -- Fix the final level and compare all earlier levels with a geometric majorant.
  let A := C * d * n k
  have hcost (j : ℕ) (hj : j ≤ k) : q ^ k * (C * n j) ≤ A * q ^ j := calc
    q ^ k * (C * n j) = C * (q ^ k * n j) := by ring
    _ ≤ C * (d * q ^ j * n k) := mul_le_mul_of_nonneg_left (hn j k hj) hC
    _ = A * q ^ j := by dsimp [A]; ring
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((mul_nonneg (pow_nonneg hq.le k) (mul_nonneg hC (hn0 k))).trans (hcost k le_rfl))
    (pow_pos hq k)
  let x (j : ℕ) := (q - p) * (q ^ k * w j) / q ^ j
  let f (t : K) := (q - p) * A + (p / q) * t
  have hf : Monotone f := fun a b hab ↦
    add_le_add_right (mul_le_mul_of_nonneg_left hab (div_nonneg hp hq.le)) _
  have hbound : x k ≤ q * A := by
    apply hf.seq_le_seq (y := fun _ ↦ q * A) k
    · dsimp [x]
      rw [pow_zero, div_one]
      calc (q - p) * (q ^ k * w 0) ≤ (q - p) * (q ^ k * (C * n 0)) := by gcongr
        _ ≤ (q - p) * A := by simpa using
          mul_le_mul_of_nonneg_left (hcost 0 (Nat.zero_le k)) hgap.le
        _ ≤ q * A := mul_le_mul_of_nonneg_right (sub_le_self q hp) hA
    · intro j hj
      dsimp [x, f]
      apply (div_le_iff₀ (pow_pos hq (j + 1))).2
      calc (q - p) * (q ^ k * w (j + 1)) ≤
          (q - p) * (q ^ k * (C * n (j + 1) + p * w j)) := by gcongr; exact hw j
        _ = (q - p) * (q ^ k * (C * n (j + 1))) + p * ((q - p) * (q ^ k * w j)) := by ring
        _ ≤ (q - p) * (A * q ^ (j + 1)) + p * ((q - p) * (q ^ k * w j)) :=
          add_le_add_left (mul_le_mul_of_nonneg_left (hcost (j + 1) hj) hgap.le) _
        _ = ((q - p) * A + p / q * ((q - p) * (q ^ k * w j) / q ^ j)) * q ^ (j + 1) := by
          rw [pow_succ]
          field_simp [hq.ne']
    · intro j _
      dsimp [f]
      apply le_of_eq
      field_simp [hq.ne']
      ring
  have hfinal : (q - p) * w k ≤ q * A := by
    dsimp [x] at hbound
    rwa [mul_comm (q ^ k) (w k), ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero k hq.ne')] at hbound
  calc w k ≤ q * A / (q - p) := (le_div_iff₀ hgap).2 (by simpa only [mul_comm] using hfinal)
    _ = q * C * d / (q - p) * n k := by dsimp [A]; ring

end TauCeti
