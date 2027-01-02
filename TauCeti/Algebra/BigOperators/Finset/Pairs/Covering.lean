/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Pairs
import Mathlib.Tactic.NoncommRing

/-!
# Sums over increasing pairs and covering pairs

Let `ι` be a finite linear order. In the sum of `a p.1` over the pairs `p : ι × ι` with
`p.1 < p.2`, the value `a i` is counted once for each index above `i`. For a covering pair `i ⋖ j`
this number is one larger for `i` than for `j`, so adding a multiple of `e_j - e_i` to `a` changes
the sum by this multiple.

## Main result

* `TauCeti.sum_filter_lt_add_smul_single_sub_single`
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- For a covering pair `i ⋖ j`, adding `k (e_j - e_i)` to `a` lowers the sum of `a p.1` over the
pairs `p.1 < p.2` by `k`, since there is one more index above `i` than above `j`. -/
theorem sum_filter_lt_add_smul_single_sub_single {A : Type*} [Ring A] {i j : ι} (hij : i ⋖ j)
    (a : ι → A) (k : A) :
    ∑ p : ι × ι with p.1 < p.2, (a + k • (Pi.single j 1 - Pi.single i 1) : ι → A) p.1 =
      (∑ p : ι × ι with p.1 < p.2, a p.1) - k := by
  classical
  have h (l : ι) : ∑ p : ι × ι with p.1 < p.2, (Pi.single l 1 : ι → A) p.1 =
      (#{x | l < x} : A) := by
    rw [sum_finset_product' _ univ (fun a ↦ {x | a < x}) (by simp)
      (f := fun a _ ↦ (Pi.single l 1 : ι → A) a)]
    simp [Pi.single_apply]
  have hcard : #{x | i < x} = #{x | j < x} + 1 := by
    rw [← card_insert_of_notMem (a := j) (by simp)]
    congr 1
    ext x
    have h₁ := hij.1
    have h₂ := hij.2 (c := x)
    simp only [mem_filter_univ, mem_insert]
    grind
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, h, hcard]
  push_cast
  noncomm_ring

end TauCeti
