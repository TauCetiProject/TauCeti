/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import TauCeti.Algebra.BigOperators.Ring.List

/-!
# Comparing the values of a word in a seminormed ring

A word `w = l₁ ⋯ lₖ` takes the value `f l₁ * ⋯ * f lₖ` at a family `f` of elements of a ring. In a
seminormed ring with `‖1‖ ≤ 1`, this file bounds the difference of the values at two families `f`
and `g` in terms of the length of the word, a bound of the norms of the letters, and a bound of the
differences between corresponding letters. The difference telescopes over the letters by
`List.prod_map_sub_prod_map`.

## Main results

Both results are for a seminormed ring with `‖1‖ ≤ 1`.

* `List.norm_prod_map_le_pow_length`: a word of length `k` in letters of norm at most `M` has norm
  at most `M ^ k`.
* `List.norm_prod_map_sub_prod_map_le`: if moreover corresponding letters differ by at most `r`,
  then the two values differ by at most `k * M ^ (k - 1) * r`.

The analogous bound for products over a finite set in a commutative ring is
`TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub`.
-/

public section

namespace List

variable {ι R : Type*} [SeminormedRing R] {f g : ι → R} {M : ℝ} {w : List ι}

/-- In a seminormed ring with `‖1‖ ≤ 1`, the value of a word of length `k` in letters of norm at
most `M` has norm at most `M ^ k`. -/
theorem norm_prod_map_le_pow_length (h1 : ‖(1 : R)‖ ≤ 1) (hf : ∀ l ∈ w, ‖f l‖ ≤ M) :
    ‖(w.map f).prod‖ ≤ M ^ w.length := by
  rcases eq_or_ne w [] with rfl | hw
  · simpa using h1
  · refine (norm_prod_le' (by simpa using hw)).trans ?_
    simpa only [map_map, map_const', prod_replicate] using
      prod_map_le_prod_map₀ (norm ∘ f) (fun _ ↦ M) (fun _ _ ↦ norm_nonneg _) hf

/-- In a seminormed ring with `‖1‖ ≤ 1`, the values of a word of length `k` at two families with
letters of norm at most `M`, whose corresponding letters differ by at most `r`, differ by at most
`k * M ^ (k - 1) * r`. -/
theorem norm_prod_map_sub_prod_map_le {r : ℝ} (h1 : ‖(1 : R)‖ ≤ 1) (hf : ∀ l ∈ w, ‖f l‖ ≤ M)
    (hg : ∀ l ∈ w, ‖g l‖ ≤ M) (hfg : ∀ l ∈ w, ‖g l - f l‖ ≤ r) :
    ‖(w.map g).prod - (w.map f).prod‖ ≤ w.length * M ^ (w.length - 1) * r := by
  rw [prod_map_sub_prod_map, mul_assoc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (M ^ (w.length - 1) * r)
    fun i _ ↦ ?_).trans_eq (by simp))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf _ (w.get_mem i))
  have hi : i.val + (w.length - (i + 1)) = w.length - 1 := by omega
  calc _ ≤ M ^ i.val * r * M ^ (w.length - (i + 1)) := by
        refine norm_mul₃_le.trans ?_
        have hr := hfg _ (w.get_mem i)
        have hU := norm_prod_map_le_pow_length h1 fun l hl ↦ hf l (mem_of_mem_take (i := i) hl)
        have hV := norm_prod_map_le_pow_length h1 fun l hl ↦ hg l (mem_of_mem_drop (i := i + 1) hl)
        rw [length_take_of_le i.isLt.le] at hU
        rw [length_drop] at hV
        have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
        gcongr
    _ = M ^ (w.length - 1) * r := by rw [← hi, pow_add]; ring

end List
