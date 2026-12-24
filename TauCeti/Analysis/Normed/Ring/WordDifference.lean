/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Comparing the values of a word in a noncommutative ring

A word `w = l₁ ⋯ lₖ` takes the value `f l₁ * ⋯ * f lₖ` at a family `f` of elements of a ring. This
file compares the values at two families `f` and `g`. The difference telescopes over the letters:

$$g(l_1) \cdots g(l_k) - f(l_1) \cdots f(l_k) =
  \sum_i f(l_1) \cdots f(l_{i-1}) \, (g(l_i) - f(l_i)) \, g(l_{i+1}) \cdots g(l_k).$$

In a seminormed ring this bounds the difference of the values by the largest difference between
corresponding letters.

## Main results

* `List.prod_map_sub_prod_map`: the telescoping identity.
* `List.norm_prod_map_le_pow_length`: a word of length `k` in letters of norm at most `M` has norm
  at most `M ^ k`.
* `List.norm_prod_map_sub_prod_map_le`: if moreover corresponding letters differ by at most `r`,
  then the two values differ by at most `k * M ^ (k - 1) * r`.

The analogous bound for products over a finite set in a commutative ring is
`TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub`.
-/

public section

namespace List

variable {ι R : Type*}

/-- **Telescoping the difference of two values of a word.** The values of the word `w` at two
families `f` and `g` of elements of a ring differ by the sum, over the letters of `w`, of the
products with `f` before the letter, the difference `g - f` at the letter, and `g` after it. -/
theorem prod_map_sub_prod_map [Ring R] (f g : ι → R) (w : List ι) :
    (w.map g).prod - (w.map f).prod = ∑ i : Fin w.length,
      ((w.take i).map f).prod * (g (w.get i) - f (w.get i)) * ((w.drop (i + 1)).map g).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have key : g a * (w.map g).prod - f a * (w.map f).prod =
        (g a - f a) * (w.map g).prod + f a * ((w.map g).prod - (w.map f).prod) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [map_cons, map_cons, prod_cons, prod_cons, key, ih, Finset.mul_sum]
    simp [Fin.sum_univ_succ, mul_assoc]

variable [SeminormedRing R] {f g : ι → R} {M : ℝ} {w : List ι}

/-- The value of a word of length `k` in letters of norm at most `M` has norm at most `M ^ k`. -/
theorem norm_prod_map_le_pow_length (h1 : ‖(1 : R)‖ ≤ 1) (hf : ∀ l ∈ w, ‖f l‖ ≤ M) :
    ‖(w.map f).prod‖ ≤ M ^ w.length := by
  induction w with
  | nil => simpa using h1
  | cons a w ih =>
    simp only [mem_cons, forall_eq_or_imp] at hf
    rw [map_cons, prod_cons, length_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul hf.1 (ih hf.2) (norm_nonneg _)
      ((norm_nonneg _).trans hf.1))

/-- The values of a word of length `k` at two families with letters of norm at most `M`, whose
corresponding letters differ by at most `r`, differ by at most `k * M ^ (k - 1) * r`. -/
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
