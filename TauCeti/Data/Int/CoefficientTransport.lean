/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Function
public import TauCeti.Algebra.Group.Surjective

/-!
# Support and agreement of integer-indexed coefficients under translation

For a surjective component map `e : κ → ι`, translate each coefficient sequence by `q j`:
`n ↦ c (e j) (n + q j)`. A lower support bound `L i` becomes `L (e j) - q j`, and agreement on
`[L i, B i]` becomes agreement on `[L (e j) - q j, B (e j) - q j]`.

These are index-arithmetic results for comparing coefficient sequences after an integer change
of exponent lift. They require only surjectivity of the component map and no analytic expansion
or coefficient representation. Both follow from `Function.Surjective.forall_apply_add_iff`.
-/

public section

namespace Function.Surjective

/-- A lower support bound for integer-indexed coefficients transports through a surjective
component map and a componentwise integer translation. -/
theorem forall_eq_zero_of_lt_apply_add_iff {κ ι α : Type*} [Zero α] {e : κ → ι}
    (he : Surjective e) (q : κ → ℤ) (c : ι → ℤ → α) (L : ι → ℤ) :
    (∀ j n, n < L (e j) - q j → c (e j) (n + q j) = 0) ↔
      ∀ i n, n < L i → c i n = 0 := by
  rw [← he.forall_apply_add_iff q fun i m ↦ m < L i → c i m = 0]
  simp only [lt_sub_iff_add_lt]

/-- Agreement of integer-indexed coefficients on componentwise closed intervals transports
through a surjective component map and a componentwise integer translation. -/
theorem forall_eqOn_Icc_comp_add_right_iff {κ ι α : Type*} {e : κ → ι} (he : Surjective e)
    (q : κ → ℤ) (c d : ι → ℤ → α) (L B : ι → ℤ) :
    (∀ j, Set.EqOn (c (e j) ∘ fun n ↦ n + q j) (d (e j) ∘ fun n ↦ n + q j)
        (Set.Icc (L (e j) - q j) (B (e j) - q j))) ↔
      ∀ i, Set.EqOn (c i) (d i) (Set.Icc (L i) (B i)) := by
  simp only [Set.EqOn, Set.mem_Icc, comp_apply]
  rw [← he.forall_apply_add_iff q fun i m ↦ L i ≤ m ∧ m ≤ B i → c i m = d i m]
  simp only [sub_le_iff_le_add, le_sub_iff_add_le]

end Function.Surjective
