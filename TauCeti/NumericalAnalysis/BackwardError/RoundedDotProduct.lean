/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.SumTree

/-!
# Inner products with rounding to nearest

Suppose each exact product is in the normal range or is representable, and no addition
overflows. Round each product and sum the rounded products on any binary tree. The Jeannerod–Rump
bound for the absolute error is `n u ∑ |xᵢ yᵢ|`, with no smallness condition on `n u`.
It applies to any tie rule and allows gradual underflow in the additions.

The estimate uses `FreeAddMagma.abs_roundedEval_sub_sum_map_leaves_le_of_leaf_error` with the
exact products as reference values. Applying the exact-input summation bound to the rounded
products instead would introduce a second-order term.

## References

* C.-P. Jeannerod and S. M. Rump, *Improved error bounds for inner products in floating-point
  arithmetic*, SIAM J. Matrix Anal. Appl. 34 (2013), 338–344.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  §5.1, p. 172.
-/

public section

open TauCeti

namespace FreeAddMagma

/-- **Jeannerod–Rump bound.** Suppose each exact product is in the normal range or is
representable (in particular, it may be zero), and no addition overflows. Rounding each
product and addition to nearest gives absolute error at most `n u ∑ |xᵢ yᵢ|` in any order. -/
theorem abs_roundedEval_sub_dotProduct_le_of_isRoundToNearest {F : FloatingPointFormat}
    {n : ℕ} (t : FreeAddMagma (Fin n)) (hperm : t.leaves.Perm (List.finRange n))
    {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd) {x y : Fin n → ℝ}
    (hxy : ∀ i, x i * y i ∈ F.normalRange ∪ F.numbers)
    (hΩ : t.SumsBoundedBy rnd (fun i ↦ rnd (x i * y i)) F.maxFinite) :
    |t.roundedEval rnd (fun i ↦ rnd (x i * y i)) - ∑ i, x i * y i| ≤
      n * F.unitRoundoff .nearest * ∑ i, |x i * y i| := by
  have hu := (F.unitRoundoff_pos .nearest).le
  have herr (i : Fin n) : |rnd (x i * y i) - x i * y i| ≤ F.unitRoundoff .nearest * |x i * y i| :=
    ((h.hasRelativeError (hxy i)).mono
      (div_le_self hu (le_add_of_nonneg_right hu))).abs_sub_le
  have hlen : 1 + ((t.length - 1 : ℕ) : ℝ) = n := by
    have heq : t.length = n := by
      rw [← length_leaves, hperm.length_eq, List.length_finRange]
    have := t.length_pos
    norm_cast
    omega
  have hsum := abs_roundedEval_sub_sum_map_leaves_le_of_leaf_error
    (x := fun i ↦ x i * y i) h (fun _ _ ↦ h.mem_numbers _) (fun i _ ↦ herr i) le_rfl hΩ
  rwa [sum_map_leaves_eq_sum hperm, sum_map_leaves_eq_sum hperm,
    ← one_add_mul, hlen] at hsum

end FreeAddMagma
