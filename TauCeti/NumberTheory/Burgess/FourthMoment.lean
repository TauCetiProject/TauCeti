/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
import TauCeti.NumberTheory.Burgess.Moment
import TauCeti.NumberTheory.DirichletCharacter.IntervalSum
import TauCeti.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.MulChar.Real
import TauCeti.NumberTheory.MulChar.WeilBound

/-!
# The fourth moment of short character sums

Let `F` be a finite field with `q` elements, `χ` a nontrivial complex multiplicative character
on `F`, and `S ⊆ F` a set of `h ≥ 1` shifts. Burgess's moment bound at `r = 2` gives
`∑_x ‖∑_{s ∈ S} χ (x + s)‖⁴ ≤ 3 h² q + 3 h⁴ √q`. McGown and Trudgian refine it:

* if `χ` has order greater than `2`, the sum is less than `(2h² - h) q + 3 (h⁴ - 2h² + h) √q`;
* if `χ` has order `2`, it is less than `(3h² - 2h) q + 2 (h⁴ - 3h² + 2h) √q`.

Expanding the fourth power writes the moment as a sum over the quadruples `(b₀, b₁, c₀, c₁)` of
shifts of the complete sums `∑_x χ ((x + b₀) (x + b₁) ((x + c₀) (x + c₁)) ^ (d - 1))`, `d` the order
of `χ`. Every such sum has norm at most `q - 1`, as the polynomial has a root.

* For `d > 2` the quadruples whose second pair rearranges the first number `2h² - h`; for every
  other quadruple Weil's bound gives `3 √q`.
* For `d = 2` the sum is at most `2` in norm when exactly two of the four shifts agree or three
  agree, by the autocorrelation `∑_x χ (x + b) χ (x + c) = -1` for `b ≠ c`. When the four shifts
  `a, b, c, e` are distinct, the substitution `x = -a + 1/u` turns it into `∑_u χ (g u) - 1` for
  a cubic `g` with three distinct roots, and Weil's bound gives `2 √q + 1`. This settles
  `h ≤ √q`. For `h > √q` the second moment `∑_x ‖∑_{s ∈ S} χ (x + s)‖² = h q - h²` and
  `‖∑_{s ∈ S} χ (x + s)‖ ≤ h` bound the fourth moment by `h³ q ≤ h⁴ √q`.

For a character modulo a prime `p` and the shifts `0 ≤ m < h`, complete periods of `χ` sum to zero,
so these bounds hold for every `h ≥ 1`, as both right sides increase with `h`.

## Main results

* `MulChar.sum_norm_sum_apply_add_sq`: the second moment `∑_x ‖∑_{s ∈ S} χ (x + s)‖² = h q - h²`.
* `MulChar.sum_norm_sum_apply_add_pow_four_lt_of_two_lt_orderOf`: the refinement for `χ` of order
  greater than `2`.
* `MulChar.sum_norm_sum_apply_add_pow_four_lt_of_orderOf_eq_two`: the refinement for `χ` of
  order `2`.
* `DirichletCharacter.sum_norm_sum_range_pow_four_lt_of_two_lt_orderOf` and
  `DirichletCharacter.sum_norm_sum_range_pow_four_lt_of_orderOf_eq_two`: the same bounds for
  `W₂(h) = ∑_{x mod p} ‖∑_{0 ≤ m < h} χ (x + m)‖⁴`, for every `h ≥ 1`.

## References

* K. J. McGown and T. Trudgian, *Explicit upper bounds on the least primitive root*, Proc. Amer.
  Math. Soc. 148 (2020), 1049–1061, Proposition 1. Its proof bounds the sum for four distinct
  shifts by `2 √q`, which fails for some single quadruples (for `q = 19` the quadruple
  `(1, 2, 4, 9)` gives `-9`, and `9 > 2 √19`); the bound `2 √q + 1` used here suffices.
* E. Treviño, *The least k-th power non-residue*, J. Number Theory 149 (2015), 201–224,
  Theorem 1.2, for the expansion of the moment.
-/

public section

open Finset Function

namespace MulChar

variable {F : Type*} [Field F] [Fintype F] {χ : MulChar F ℂ}

/-- The autocorrelation `∑_x χ (x + b) χ⁻¹ (x + c)` is `q - 1` on the diagonal and `-1` off it. -/
private theorem sum_apply_add_mul_inv_apply_add [DecidableEq F] (hχ : χ ≠ 1) (b c : F) :
    ∑ x, χ (x + b) * χ⁻¹ (x + c) = (if b = c then (Nat.card F : ℂ) else 0) - 1 := by
  split_ifs with hbc
  · subst hbc
    have h : ∑ x, χ (x + b) * χ⁻¹ (x + b) = ∑ y, (1 : MulChar F ℂ) y :=
      Fintype.sum_equiv (Equiv.addRight b) _ _ fun x ↦ by
        rw [← mul_apply, mul_inv_cancel, Equiv.coe_addRight]
    rw [h, sum_one_eq_card_units, Fintype.card_units, Nat.card_eq_fintype_card,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · rw [sum_apply_add_mul_inv_apply_add_of_ne hχ hbc, zero_sub]

/-- **The second moment of shifted character sums.** For a nontrivial complex character `χ` on a
finite field with `q` elements and a finite set `S` of shifts,
`∑_x ‖∑_{s ∈ S} χ (x + s)‖² = |S| q - |S|²`. -/
theorem sum_norm_sum_apply_add_sq (hχ : χ ≠ 1) (S : Finset F) :
    ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 2 = #S * Nat.card F - (#S : ℝ) ^ 2 := by
  classical
  apply Complex.ofReal_injective
  have hx (x : F) : ((‖∑ s ∈ S, χ (x + s)‖ ^ 2 : ℝ) : ℂ) =
      ∑ s ∈ S, ∑ t ∈ S, χ (x + s) * χ⁻¹ (x + t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul_sum]
    simp [star_apply']
  rw [Complex.ofReal_sum]
  simp_rw [hx]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ), sum_apply_add_mul_inv_apply_add hχ, sum_sub_distrib, sum_ite_eq,
    sum_const]
  simp [sq]

/-- A character sum over a polynomial with a root has norm at most `q - 1`. -/
private theorem norm_sum_apply_le_card_sub_one {f : F → F} {x₀ : F} (h : f x₀ = 0) :
    ‖∑ x, χ (f x)‖ ≤ Nat.card F - 1 := by
  classical
  rw [← sum_erase (s := univ) (f := fun x ↦ χ (f x)) (a := x₀) (by simp [h])]
  refine (norm_sum_le _ _).trans
    ((sum_le_card_nsmul _ _ 1 fun x _ ↦ norm_apply_le_one χ _).trans ?_)
  rw [card_erase_of_mem (mem_univ x₀), card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Expanding the fourth power: the fourth moment is at most the sum, over the quadruples of
shifts, of the norms of the complete sums `∑_x χ ((x + b₀) (x + b₁) ((x + c₀) (x + c₁)) ^ (d - 1))`,
where `d` is the order of `χ`. -/
private theorem sum_norm_sum_apply_add_pow_four_le (hχ : χ ≠ 1) (S : Finset F) :
    ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 4 ≤
      ∑ b₀ ∈ S, ∑ b₁ ∈ S, ∑ c₀ ∈ S, ∑ c₁ ∈ S,
        ‖∑ x : F, χ ((x + b₀) * (x + b₁) * ((x + c₀) * (x + c₁)) ^ (orderOf χ - 1))‖ := by
  let T (b₀ b₁ c₀ c₁ : F) : ℂ :=
    ∑ x : F, χ ((x + b₀) * (x + b₁) * ((x + c₀) * (x + c₁)) ^ (orderOf χ - 1))
  have hexp : ((∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 4 : ℝ) : ℂ) =
      ∑ b : Fin 2 → S, ∑ c : Fin 2 → S, T (b 0) (b 1) (c 0) (c 1) := by
    rw [Complex.ofReal_sum, ← Fintype.sum_prod_type']
    simp_rw [show 4 = 2 * 2 from rfl, norm_sum_apply_add_pow_eq hχ S 2, Fin.prod_univ_two]
    exact sum_comm
  -- the sum over pairs of functions `Fin 2 → S` is the fourfold sum over `S`
  have hfin (g : F → F → ℝ) :
      ∑ b : Fin 2 → S, g (b 0) (b 1) = ∑ b₀ ∈ S, ∑ b₁ ∈ S, g b₀ b₁ := by
    rw [Fintype.sum_equiv (finTwoArrowEquiv S) (fun b ↦ g (b 0) (b 1)) (fun p ↦ g p.1 p.2)
      fun _ ↦ rfl,
      Fintype.sum_prod_type, ← sum_coe_sort S]
    exact sum_congr rfl fun b₀ _ ↦ sum_coe_sort S (g b₀)
  calc ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 4
      = ‖∑ b : Fin 2 → S, ∑ c : Fin 2 → S, T (b 0) (b 1) (c 0) (c 1)‖ := by
        rw [← hexp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ∑ b : Fin 2 → S, ∑ c : Fin 2 → S, ‖T (b 0) (b 1) (c 0) (c 1)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ = ∑ b : Fin 2 → S, ∑ c₀ ∈ S, ∑ c₁ ∈ S, ‖T (b 0) (b 1) c₀ c₁‖ :=
        sum_congr rfl fun b _ ↦ hfin fun c₀ c₁ ↦ ‖T (b 0) (b 1) c₀ c₁‖
    _ = _ := hfin fun b₀ b₁ ↦ ∑ c₀ ∈ S, ∑ c₁ ∈ S, ‖T b₀ b₁ c₀ c₁‖

/-- `∑_{a, b ∈ S} [a ≠ b] = |S|² - |S|`. -/
private theorem sum_sum_ite_eq_zero_one {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ a ∈ S, ∑ b ∈ S, (if a = b then 0 else 1 : ℝ) = (#S : ℝ) ^ 2 - #S := by
  have h (a b : α) : (if a = b then 0 else 1 : ℝ) = 1 - if a = b then 1 else 0 := by
    split_ifs <;> simp
  simp [h, sum_sub_distrib, sum_ite_eq, sq]

/-- The quadruples of `S` whose second pair repeats the first: `|S|²` of them. -/
private theorem sum_ite_eq_and_eq {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ b₀ ∈ S, ∑ b₁ ∈ S, ∑ c₀ ∈ S, ∑ c₁ ∈ S,
      (if b₀ = c₀ ∧ b₁ = c₁ then 1 else 0 : ℝ) = (#S : ℝ) ^ 2 := by
  simp [ite_and, sum_ite_eq, sq]

/-- The quadruples of `S` whose second pair repeats the first, with distinct entries:
`|S|² - |S|` of them. -/
private theorem sum_ite_eq_and_eq_and_ne {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ b₀ ∈ S, ∑ b₁ ∈ S, ∑ c₀ ∈ S, ∑ c₁ ∈ S,
      (if b₀ = c₀ ∧ b₁ = c₁ ∧ b₀ ≠ b₁ then 1 else 0 : ℝ) = (#S : ℝ) ^ 2 - #S := by
  simpa [ite_and, sum_ite_eq] using sum_sum_ite_eq_zero_one S

/-- The quadruples of `S` whose second pair swaps the first, with distinct entries:
`|S|² - |S|` of them. -/
private theorem sum_ite_eq_and_eq_and_ne_swap {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ b₀ ∈ S, ∑ b₁ ∈ S, ∑ c₀ ∈ S, ∑ c₁ ∈ S,
      (if b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁ then 1 else 0 : ℝ) = (#S : ℝ) ^ 2 - #S := by
  simpa [ite_and, sum_ite_eq] using sum_sum_ite_eq_zero_one S

/-- The quadruples of `S` made of two constant pairs: `|S|²` of them. -/
private theorem sum_ite_eq_and_eq_of_eq {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ b₀ ∈ S, ∑ b₁ ∈ S, ∑ c₀ ∈ S, ∑ c₁ ∈ S,
      (if b₀ = b₁ ∧ c₀ = c₁ then 1 else 0 : ℝ) = (#S : ℝ) ^ 2 := by
  simp [ite_and, sum_ite_eq, sq]

/-- The quadruples of `S` made of two pairs of distinct entries: `(|S|² - |S|)²` of them. -/
private theorem sum_ite_ne_and_ne {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ b₀ ∈ S, ∑ b₁ ∈ S, ∑ c₀ ∈ S, ∑ c₁ ∈ S,
      (if b₀ ≠ b₁ ∧ c₀ ≠ c₁ then 1 else 0 : ℝ) = ((#S : ℝ) ^ 2 - #S) ^ 2 := by
  have h (b₀ b₁ c₀ c₁ : α) : (if b₀ ≠ b₁ ∧ c₀ ≠ c₁ then 1 else 0 : ℝ) =
      (if b₀ = b₁ then 0 else 1) * (if c₀ = c₁ then 0 else 1) := by
    split_ifs <;> simp_all
  simp_rw [h, ← mul_sum, ← sum_mul, sum_sum_ite_eq_zero_one S, sq]

/-! ### Characters of order greater than `2` -/

/-- Two pairs whose occurrence counts agree modulo `d > 2` are rearrangements of each other. -/
private theorem eq_and_eq_or_eq_and_eq_of_occCount {α : Type*} {d : ℕ} (hd : 2 < d)
    {b₀ b₁ c₀ c₁ : α}
    (h : ∀ v, (occCount ![b₀, b₁] v : ZMod d) = occCount ![c₀, c₁] v) :
    (b₀ = c₀ ∧ b₁ = c₁) ∨ (b₀ = c₁ ∧ b₁ = c₀) := by
  classical
  have key (v : α) : (if b₀ = v then 1 else 0) + (if b₁ = v then 1 else 0) =
      (if c₀ = v then 1 else 0) + (if c₁ = v then 1 else 0) := by
    have hle (e₀ e₁ : α) : occCount ![e₀, e₁] v ≤ 2 := by
      rw [occCount_eq_sum, Fin.sum_univ_two]
      split_ifs <;> simp
    have hv := h v
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((hle b₀ b₁).trans_lt hd),
      Nat.mod_eq_of_lt ((hle c₀ c₁).trans_lt hd), occCount_eq_sum, occCount_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two] at hv
    convert hv using 2 <;> simp <;> congr
  have h₀ := key b₀
  have h₁ := key b₁
  by_cases e₀ : c₀ = b₀
  · refine Or.inl ⟨e₀.symm, ?_⟩
    by_contra e₁
    rw [e₀, ite_eq_right (show ¬c₁ = b₁ from fun e ↦ e₁ e.symm)] at h₁
    split_ifs at h₁ <;> first | omega | contradiction
  · have e₁ : c₁ = b₀ := by
      by_contra e₁
      rw [ite_eq_left (rfl : b₀ = b₀), ite_eq_right e₀, ite_eq_right e₁] at h₀
      split_ifs at h₀
    refine Or.inr ⟨e₁.symm, ?_⟩
    by_contra e₂
    rw [e₁, ite_eq_right (show ¬c₀ = b₁ from fun e ↦ e₂ e.symm)] at h₁
    split_ifs at h₁ <;> first | omega | contradiction

/-- For `χ` of order `d > 2`, the complete sum attached to a quadruple of shifts has norm at
most `q - 1` if the second pair rearranges the first, and at most `3 √q` by Weil's bound
otherwise. -/
private theorem norm_sum_apply_mul_pow_le_of_two_lt_orderOf [DecidableEq F] (hχ : 2 < orderOf χ)
    (b₀ b₁ c₀ c₁ : F) :
    ‖∑ x : F, χ ((x + b₀) * (x + b₁) * ((x + c₀) * (x + c₁)) ^ (orderOf χ - 1))‖ ≤
      3 * √(Nat.card F) + (Nat.card F - 1 - 3 * √(Nat.card F)) *
        ((if b₀ = c₀ ∧ b₁ = c₁ then 1 else 0) +
          (if b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁ then 1 else 0)) := by
  have hroot : ‖∑ x : F, χ ((x + b₀) * (x + b₁) * ((x + c₀) * (x + c₁)) ^ (orderOf χ - 1))‖ ≤
      Nat.card F - 1 := norm_sum_apply_le_card_sub_one (x₀ := -b₀) (by simp)
  by_cases h₂ : b₀ = c₀ ∧ b₁ = c₁
  · have h₃ : ¬(b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁) := fun h ↦ h.2.2 (h.1.trans h₂.2.symm)
    simpa [ite_eq_left h₂, ite_eq_right h₃] using hroot
  by_cases h₃ : b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁
  · simpa [ite_eq_right h₂, ite_eq_left h₃] using hroot
  simp only [ite_eq_right h₂, ite_eq_right h₃, add_zero, mul_zero]
  -- the occurrence counts differ modulo the order, so Weil's bound applies
  have hweil := norm_sum_apply_prod_add_mul_prod_add_pow_le (χ := χ) (b := ![b₀, b₁])
    (c := ![c₀, c₁]) (by
      by_contra hc
      push Not at hc
      rcases eq_and_eq_or_eq_and_eq_of_occCount hχ hc with h | h
      · exact h₂ h
      · exact h₃ ⟨h.1, h.2, fun e ↦ h₂ ⟨e.trans h.2, e.symm.trans h.1⟩⟩)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hweil
  exact hweil.trans_eq (by norm_num)

/-- **McGown and Trudgian's fourth moment for characters of order greater than `2`.** For a
complex character `χ` of order greater than `2` on a finite field with `q` elements and a nonempty
set `S` of `h` shifts, `∑_x ‖∑_{s ∈ S} χ (x + s)‖⁴ < (2h² - h) q + 3 (h⁴ - 2h² + h) √q`. -/
theorem sum_norm_sum_apply_add_pow_four_lt_of_two_lt_orderOf (hχ : 2 < orderOf χ) (S : Finset F)
    (hS : S.Nonempty) :
    ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 4 <
      (2 * #S ^ 2 - #S) * Nat.card F + 3 * ((#S : ℝ) ^ 4 - 2 * #S ^ 2 + #S) * √(Nat.card F) := by
  classical
  have hχ1 : χ ≠ 1 := by rintro rfl; simp at hχ
  have hS1 : (1 : ℝ) ≤ #S := Nat.one_le_cast.mpr hS.card_pos
  calc ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 4
      ≤ ∑ b₀ ∈ S, ∑ b₁ ∈ S, ∑ c₀ ∈ S, ∑ c₁ ∈ S, (3 * √(Nat.card F) +
          (Nat.card F - 1 - 3 * √(Nat.card F)) * ((if b₀ = c₀ ∧ b₁ = c₁ then 1 else 0) +
            (if b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁ then 1 else 0))) :=
        (sum_norm_sum_apply_add_pow_four_le hχ1 S).trans (sum_le_sum fun _ _ ↦ sum_le_sum
          fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
            norm_sum_apply_mul_pow_le_of_two_lt_orderOf hχ _ _ _ _)
    _ = 3 * √(Nat.card F) * #S ^ 4 +
          (Nat.card F - 1 - 3 * √(Nat.card F)) * (#S ^ 2 + (#S ^ 2 - #S)) := by
        simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
          sum_ite_eq_and_eq, sum_ite_eq_and_eq_and_ne_swap]
        ring
    _ < _ := by nlinarith

/-! ### Characters of order `2` -/

omit [Fintype F] in
/-- A character of order `2` is its own inverse. -/
private theorem inv_eq_self_of_orderOf_eq_two (hχ : orderOf χ = 2) : χ⁻¹ = χ :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, ← hχ, pow_orderOf_eq_one])

omit [Fintype F] in
/-- A character of order `2` does not see nonzero square factors. -/
private theorem apply_sq_mul_of_orderOf_eq_two (hχ : orderOf χ = 2) {y : F} (hy : y ≠ 0)
    (z : F) : χ (y ^ 2 * z) = χ z := by
  have h1 : χ y ^ 2 = 1 := by
    rw [← pow_apply' χ two_ne_zero, ← hχ, pow_orderOf_eq_one, one_apply hy.isUnit]
  rw [map_mul, map_pow, h1, one_mul]

/-- For `χ` of order `2` and `b ≠ c`, `∑_x χ ((x + a)² (x + b) (x + c))` has norm at most `2`: it
is `-1 - χ ((b - a) (c - a))`. -/
private theorem norm_sum_apply_sq_mul_le_two (hχ : orderOf χ = 2) (a : F) {b c : F}
    (hbc : b ≠ c) : ‖∑ x, χ ((x + a) ^ 2 * ((x + b) * (x + c)))‖ ≤ 2 := by
  classical
  have hχ1 : χ ≠ 1 := by rintro rfl; simp at hχ
  have hauto := sum_apply_add_mul_inv_apply_add_of_ne hχ1 hbc
  rw [inv_eq_self_of_orderOf_eq_two hχ, ← add_sum_erase _ _ (mem_univ (-a))] at hauto
  -- away from `x = -a` the square factor is invisible
  have hsum : ∑ x, χ ((x + a) ^ 2 * ((x + b) * (x + c))) =
      ∑ x ∈ univ.erase (-a), χ (x + b) * χ (x + c) := by
    rw [← sum_erase (s := univ) (a := -a) (by simp)]
    refine sum_congr rfl fun x hx ↦ ?_
    have hx' : x + a ≠ 0 := fun h ↦ (mem_erase.mp hx).1 (eq_neg_of_add_eq_zero_left h)
    rw [apply_sq_mul_of_orderOf_eq_two hχ hx', map_mul]
  rw [hsum, eq_sub_of_add_eq' hauto]
  calc ‖-1 - χ (-a + b) * χ (-a + c)‖ ≤ ‖(-1 : ℂ)‖ + ‖χ (-a + b)‖ * ‖χ (-a + c)‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ 1 + 1 * 1 := by
        rw [norm_neg, norm_one]
        gcongr <;> exact norm_apply_le_one χ _
    _ = 2 := by norm_num

/-- For `χ` of order `2`, the substitution `x = -a + 1/u` turns
`∑_x χ ((x + a) (x + b) (x + c) (x + e))` into `∑_u χ (g u) - 1` for the cubic
`g u = (1 + (b - a) u) (1 + (c - a) u) (1 + (e - a) u)`. -/
private theorem sum_apply_mul_eq_sum_apply_sub_one (hχ : orderOf χ = 2) (a b c e : F) :
    ∑ x, χ ((x + a) * (x + b) * ((x + c) * (x + e))) =
      ∑ u, χ ((1 + (b - a) * u) * (1 + (c - a) * u) * (1 + (e - a) * u)) - 1 := by
  classical
  rw [← sum_erase (s := univ) (a := -a) (by simp), ← add_sum_erase _ _ (mem_univ 0)]
  simp only [mul_zero, add_zero, mul_one, map_one, add_sub_cancel_left]
  refine sum_nbij' (fun x ↦ (x + a)⁻¹) (fun u ↦ u⁻¹ - a) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa [add_eq_zero_iff_eq_neg] using (mem_erase.mp hx).1
  · intro u hu
    simpa using (mem_erase.mp hu).1
  · intro x _
    simp
  · intro u _
    simp
  · intro x hx
    have hx' : x + a ≠ 0 := fun h ↦ (mem_erase.mp hx).1 (eq_neg_of_add_eq_zero_left h)
    have key : (x + a) * (x + b) * ((x + c) * (x + e)) = ((x + a) ^ 2) ^ 2 *
        ((1 + (b - a) * (x + a)⁻¹) * (1 + (c - a) * (x + a)⁻¹) * (1 + (e - a) * (x + a)⁻¹)) := by
      field_simp
      ring
    rw [key, apply_sq_mul_of_orderOf_eq_two hχ (pow_ne_zero 2 hx')]

/-- For `χ` of order `2` and four distinct shifts `a, b, c, e`, the sum
`∑_x χ ((x + a) (x + b) (x + c) (x + e))` has norm at most `2 √q + 1`: it is `∑_u χ (g u) - 1` for
a cubic `g` with the three distinct roots `-1 / (b - a)`, `-1 / (c - a)` and `-1 / (e - a)`. -/
private theorem norm_sum_apply_mul_le_two_mul_sqrt_add_one (hχ : orderOf χ = 2) {a b c e : F}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ‖∑ x, χ ((x + a) * (x + b) * ((x + c) * (x + e)))‖ ≤ 2 * √(Nat.card F) + 1 := by
  classical
  have hχ1 : χ ≠ 1 := by rintro rfl; simp at hχ
  have hβ : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hγ : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hδ : e - a ≠ 0 := sub_ne_zero.mpr hae.symm
  have hinj {y z : F} (h : y ≠ z) : -(y - a)⁻¹ ≠ -(z - a)⁻¹ := by
    rwa [ne_eq, neg_inj, inv_inj, sub_left_inj]
  set T : Finset F := {-(b - a)⁻¹, -(c - a)⁻¹, -(e - a)⁻¹}
  have hT₁ : -(b - a)⁻¹ ∉ ({-(c - a)⁻¹, -(e - a)⁻¹} : Finset F) := by
    simp [hinj hbc, hinj hbe]
  have hT : #T = 3 := by rw [card_insert_of_notMem hT₁, card_pair (hinj hce)]
  -- the cubic is a constant times the product of three distinct linear factors
  have hg (u : F) : χ ((1 + (b - a) * u) * (1 + (c - a) * u) * (1 + (e - a) * u)) =
      χ ((b - a) * (c - a) * (e - a)) * ∏ t ∈ T, χ (u - t) := by
    rw [prod_insert hT₁, prod_pair (hinj hce), ← map_mul, ← map_mul, ← map_mul]
    congr 1
    simp only [sub_neg_eq_add]
    field_simp
    ring
  have hweil := norm_sum_prod_apply_sub_le χ hχ1 (T := T) (by simp [T])
  rw [hT] at hweil
  rw [sum_apply_mul_eq_sum_apply_sub_one hχ]
  calc ‖∑ u, χ ((1 + (b - a) * u) * (1 + (c - a) * u) * (1 + (e - a) * u)) - 1‖
      ≤ ‖χ ((b - a) * (c - a) * (e - a))‖ * ‖∑ u, ∏ t ∈ T, χ (u - t)‖ + ‖(1 : ℂ)‖ := by
        simp_rw [hg, ← mul_sum, ← norm_mul]
        exact norm_sub_le _ _
    _ ≤ 1 * ((3 - 1) * √(Nat.card F)) + 1 := by
        rw [norm_one]
        gcongr
        exacts [norm_apply_le_one χ _, by exact_mod_cast hweil]
    _ = 2 * √(Nat.card F) + 1 := by ring

omit [Fintype F] in
/-- A quadruple of shifts with a repetition, other than two equal pairs, is `(a, a, b, c)` with
`b ≠ c` up to order. -/
private theorem exists_sq_mul_of_not_injective {b₀ b₁ c₀ c₁ : F}
    (h₁ : ¬(b₀ = b₁ ∧ c₀ = c₁)) (h₂ : ¬(b₀ = c₀ ∧ b₁ = c₁)) (h₃ : ¬(b₀ = c₁ ∧ b₁ = c₀))
    (h₄ : ¬(b₀ ≠ b₁ ∧ b₀ ≠ c₀ ∧ b₀ ≠ c₁ ∧ b₁ ≠ c₀ ∧ b₁ ≠ c₁ ∧ c₀ ≠ c₁)) :
    ∃ a b c : F, b ≠ c ∧
      ∀ x, (x + b₀) * (x + b₁) * ((x + c₀) * (x + c₁)) = (x + a) ^ 2 * ((x + b) * (x + c)) := by
  by_cases e₁ : b₀ = b₁
  · exact ⟨b₀, c₀, c₁, fun h ↦ h₁ ⟨e₁, h⟩, fun x ↦ by rw [← e₁]; ring⟩
  by_cases e₂ : b₀ = c₀
  · exact ⟨b₀, b₁, c₁, fun h ↦ h₂ ⟨e₂, h⟩, fun x ↦ by rw [← e₂]; ring⟩
  by_cases e₃ : b₀ = c₁
  · exact ⟨b₀, b₁, c₀, fun h ↦ h₃ ⟨e₃, h⟩, fun x ↦ by rw [← e₃]; ring⟩
  by_cases e₄ : b₁ = c₀
  · exact ⟨b₁, b₀, c₁, fun h ↦ h₃ ⟨h, e₄⟩, fun x ↦ by rw [← e₄]; ring⟩
  by_cases e₅ : b₁ = c₁
  · exact ⟨b₁, b₀, c₀, fun h ↦ h₂ ⟨h, e₅⟩, fun x ↦ by rw [← e₅]; ring⟩
  by_cases e₆ : c₀ = c₁
  · exact ⟨c₀, b₀, b₁, fun h ↦ h₁ ⟨h, e₆⟩, fun x ↦ by rw [← e₆]; ring⟩
  exact absurd ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ h₄

/-- For `χ` of order `2`, the complete sum attached to a quadruple of shifts has norm at most
`q - 1` for two equal pairs, at most `2 √q + 1` for four distinct shifts and at most `2` otherwise.
The bound below has these values, apart from the extra `2 √q - 1` in the second and third
indicators, which only weakens it. -/
private theorem norm_sum_apply_mul_le_of_orderOf_eq_two [DecidableEq F] (hχ : orderOf χ = 2)
    (b₀ b₁ c₀ c₁ : F) :
    ‖∑ x : F, χ ((x + b₀) * (x + b₁) * ((x + c₀) * (x + c₁)))‖ ≤
      2 + (Nat.card F - 3) * ((if b₀ = b₁ ∧ c₀ = c₁ then 1 else 0) +
        (if b₀ = c₀ ∧ b₁ = c₁ ∧ b₀ ≠ b₁ then 1 else 0) +
        (if b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁ then 1 else 0)) +
      (2 * √(Nat.card F) - 1) * (if b₀ ≠ b₁ ∧ c₀ ≠ c₁ then 1 else 0) := by
  have hs1 : 1 ≤ √(Nat.card F) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Nat.card_pos)
  have hroot : ‖∑ x : F, χ ((x + b₀) * (x + b₁) * ((x + c₀) * (x + c₁)))‖ ≤ Nat.card F - 1 :=
    norm_sum_apply_le_card_sub_one (x₀ := -b₀) (by simp)
  have h4 : (0 : ℝ) ≤ (2 * √(Nat.card F) - 1) * (if b₀ ≠ b₁ ∧ c₀ ≠ c₁ then 1 else 0) :=
    mul_nonneg (by linarith) (by split_ifs <;> norm_num)
  by_cases h₁ : b₀ = b₁ ∧ c₀ = c₁
  · have h₂ : ¬(b₀ = c₀ ∧ b₁ = c₁ ∧ b₀ ≠ b₁) := fun h ↦ h.2.2 h₁.1
    have h₃ : ¬(b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁) := fun h ↦ h.2.2 h₁.1
    simp only [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right h₃]
    linarith
  have hne (h : b₀ = b₁) (h' : c₀ = c₁) : False := h₁ ⟨h, h'⟩
  by_cases h₂ : b₀ = c₀ ∧ b₁ = c₁
  · have h₂' : b₀ = c₀ ∧ b₁ = c₁ ∧ b₀ ≠ b₁ :=
      ⟨h₂.1, h₂.2, fun e ↦ hne e (h₂.1.symm.trans (e.trans h₂.2))⟩
    have h₃ : ¬(b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁) := fun h ↦ h.2.2 (h.1.trans h₂.2.symm)
    simp only [ite_eq_right h₁, ite_eq_left h₂', ite_eq_right h₃]
    linarith
  by_cases h₃ : b₀ = c₁ ∧ b₁ = c₀
  · have h₃' : b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁ :=
      ⟨h₃.1, h₃.2, fun e ↦ hne e (h₃.2.symm.trans (e.symm.trans h₃.1))⟩
    have h₂' : ¬(b₀ = c₀ ∧ b₁ = c₁ ∧ b₀ ≠ b₁) := fun h ↦ h₂ ⟨h.1, h.2.1⟩
    simp only [ite_eq_right h₁, ite_eq_right h₂', ite_eq_left h₃']
    linarith
  have h₂' : ¬(b₀ = c₀ ∧ b₁ = c₁ ∧ b₀ ≠ b₁) := fun h ↦ h₂ ⟨h.1, h.2.1⟩
  have h₃' : ¬(b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁) := fun h ↦ h₃ ⟨h.1, h.2.1⟩
  simp only [ite_eq_right h₁, ite_eq_right h₂', ite_eq_right h₃', add_zero, mul_zero]
  by_cases h₄ : b₀ ≠ b₁ ∧ b₀ ≠ c₀ ∧ b₀ ≠ c₁ ∧ b₁ ≠ c₀ ∧ b₁ ≠ c₁ ∧ c₀ ≠ c₁
  · obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h₄
    rw [ite_eq_left ⟨e₁, e₆⟩]
    linarith [norm_sum_apply_mul_le_two_mul_sqrt_add_one hχ e₁ e₂ e₃ e₄ e₅ e₆]
  obtain ⟨a, b, c, hbc, hf⟩ := exists_sq_mul_of_not_injective h₁ h₂ h₃ h₄
  simp_rw [hf]
  linarith [norm_sum_apply_sq_mul_le_two hχ a hbc]

/-- The fourth moment for `χ` of order `2` and `h ≤ √q` shifts, summed over the quadruples. -/
private theorem sum_norm_sum_apply_add_pow_four_lt_of_orderOf_eq_two_of_le (hχ : orderOf χ = 2)
    (S : Finset F) (hS : S.Nonempty) (hle : (#S : ℝ) ≤ √(Nat.card F)) :
    ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 4 <
      (3 * #S ^ 2 - 2 * #S) * Nat.card F + 2 * ((#S : ℝ) ^ 4 - 3 * #S ^ 2 + 2 * #S) *
        √(Nat.card F) := by
  classical
  have hχ1 : χ ≠ 1 := by rintro rfl; simp at hχ
  set q : ℝ := (Nat.card F : ℝ)
  set h : ℝ := (#S : ℝ)
  have hS1 : 1 ≤ h := Nat.one_le_cast.mpr hS.card_pos
  calc ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 4
      ≤ ∑ b₀ ∈ S, ∑ b₁ ∈ S, ∑ c₀ ∈ S, ∑ c₁ ∈ S, (2 + (q - 3) *
          ((if b₀ = b₁ ∧ c₀ = c₁ then 1 else 0) + (if b₀ = c₀ ∧ b₁ = c₁ ∧ b₀ ≠ b₁ then 1 else 0) +
            (if b₀ = c₁ ∧ b₁ = c₀ ∧ b₀ ≠ b₁ then 1 else 0)) +
          (2 * √q - 1) * (if b₀ ≠ b₁ ∧ c₀ ≠ c₁ then 1 else 0)) := by
        refine (sum_norm_sum_apply_add_pow_four_le hχ1 S).trans (sum_le_sum fun _ _ ↦ sum_le_sum
          fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ ?_)
        simpa only [hχ, Nat.add_one_sub_one, pow_one] using
          norm_sum_apply_mul_le_of_orderOf_eq_two hχ _ _ _ _
    _ = 2 * h ^ 4 + (q - 3) * (h ^ 2 + 2 * (h ^ 2 - h)) + (2 * √q - 1) * (h ^ 2 - h) ^ 2 := by
        simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
          sum_ite_eq_and_eq_of_eq, sum_ite_eq_and_eq_and_ne, sum_ite_eq_and_eq_and_ne_swap,
          sum_ite_ne_and_ne]
        ring
    _ < _ := by
        -- the difference is `4 √q h (h - 1)² - h⁴ - 2h³ + 10h² - 6h`, positive for `h ≤ √q`
        have key₁ : 4 * h ^ 2 * (h - 1) ^ 2 ≤ 4 * √q * h * (h - 1) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 4 * h * (h - 1) ^ 2)
          nlinarith
        have key₂ : 0 < h * ((h - 1) * (3 * h ^ 2 - 7 * h + 7) + 1) := by
          have : 0 < 3 * h ^ 2 - 7 * h + 7 := by nlinarith [sq_nonneg (h - 7 / 6)]
          have : 0 ≤ (h - 1) * (3 * h ^ 2 - 7 * h + 7) := mul_nonneg (by linarith) this.le
          positivity
        nlinarith

/-- **McGown and Trudgian's fourth moment for characters of order `2`.** For a complex character
`χ` of order `2` on a finite field with `q` elements and a nonempty set `S` of `h` shifts,
`∑_x ‖∑_{s ∈ S} χ (x + s)‖⁴ < (3h² - 2h) q + 2 (h⁴ - 3h² + 2h) √q`. -/
theorem sum_norm_sum_apply_add_pow_four_lt_of_orderOf_eq_two (hχ : orderOf χ = 2) (S : Finset F)
    (hS : S.Nonempty) :
    ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 4 <
      (3 * #S ^ 2 - 2 * #S) * Nat.card F + 2 * ((#S : ℝ) ^ 4 - 3 * #S ^ 2 + 2 * #S) *
        √(Nat.card F) := by
  rcases le_or_gt (#S : ℝ) √(Nat.card F) with hle | hlt
  · exact sum_norm_sum_apply_add_pow_four_lt_of_orderOf_eq_two_of_le hχ S hS hle
  -- for `h > √q`, bound the fourth moment by `h²` times the second moment `h q - h²`
  have hχ1 : χ ≠ 1 := by rintro rfl; simp at hχ
  set q : ℝ := (Nat.card F : ℝ)
  set h : ℝ := (#S : ℝ)
  have hs1 : 1 ≤ √q := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Nat.card_pos)
  have hS1 : 1 ≤ h := Nat.one_le_cast.mpr hS.card_pos
  have hnorm (x : F) : ‖∑ s ∈ S, χ (x + s)‖ ^ 4 ≤ h ^ 2 * ‖∑ s ∈ S, χ (x + s)‖ ^ 2 := by
    have h₁ : ‖∑ s ∈ S, χ (x + s)‖ ≤ h := (norm_sum_le _ _).trans <|
      (sum_le_card_nsmul _ _ 1 fun s _ ↦ norm_apply_le_one χ _).trans_eq (by simp [h])
    have h₂ : ‖∑ s ∈ S, χ (x + s)‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [show 4 = 2 + 2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have hq : √q * √q = q := Real.mul_self_sqrt (by positivity)
  calc ∑ x : F, ‖∑ s ∈ S, χ (x + s)‖ ^ 4
      ≤ ∑ x : F, h ^ 2 * ‖∑ s ∈ S, χ (x + s)‖ ^ 2 := sum_le_sum fun x _ ↦ hnorm x
    _ = h ^ 2 * (h * q - h ^ 2) := by rw [← mul_sum, sum_norm_sum_apply_add_sq hχ1]
    _ < _ := by
        -- `h³ q ≤ h⁴ √q`, and `h⁴ ≤ 2h⁴ - 3h² + 2h` because `h⁴ - 3h² + 2h = h (h - 1)² (h + 2)`
        have key₁ : h ^ 3 * q ≤ h ^ 4 * √q :=
          calc h ^ 3 * q = h ^ 3 * √q * √q := by rw [mul_assoc, hq]
            _ ≤ h ^ 3 * √q * h := mul_le_mul_of_nonneg_left hlt.le (by positivity)
            _ = h ^ 4 * √q := by ring
        have key₂ : (3 * h ^ 2 - 2 * h) * √q ≤ (3 * h ^ 2 - 2 * h) * q :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith [hS1])
        have key₃ : 0 ≤ (h ^ 4 - 3 * h ^ 2 + 2 * h) * √q := by
          refine mul_nonneg ?_ (by positivity)
          nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ h) (sq_nonneg (h - 1)))
            (by positivity : (0 : ℝ) ≤ h + 2)]
        nlinarith

end MulChar

namespace DirichletCharacter

variable {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}

/-- The residues of `0 ≤ k < h % p` modulo `p` are distinct. -/
private theorem injOn_natCast_range_mod (h : ℕ) :
    Set.InjOn (fun k : ℕ ↦ (k : ZMod p)) (range (h % p)) := by
  intro m hm n hn hmn
  have hlt (k : ℕ) (hk : k ∈ (range (h % p) : Set ℕ)) : k < p :=
    (mem_range.mp hk).trans (Nat.mod_lt _ (Fact.out : p.Prime).pos)
  have := congrArg ZMod.val hmn
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt m hm), Nat.mod_eq_of_lt (hlt n hn)] at this
  exact this

/-- Complete periods of a nonprincipal `χ` modulo `p` sum to zero, so the sum over the shifts
`0 ≤ m < h` is the sum over the `h % p` distinct shifts `0 ≤ m < h % p`. -/
private theorem sum_range_apply_add_eq_sum_image (hχ : χ ≠ 1) (x : ZMod p) (h : ℕ) :
    ∑ m ∈ range h, χ (x + m) =
      ∑ s ∈ (range (h % p)).image (fun k : ℕ ↦ (k : ZMod p)), χ (x + s) := by
  have hI (n : ℕ) : χ.intervalSum ((x - 1).val : ℤ) n = ∑ m ∈ range n, χ (x + m) := by
    simp [intervalSum_eq_sum_range]
  rw [sum_image (injOn_natCast_range_mod h), ← hI, ← intervalSum_mod_level hχ, hI]

/-- A bound `f (|S|)` for the fourth moment over every nonempty set `S` of shifts, with `f`
increasing on `[1, ∞)` and `f h > 0`, gives `W₂(h) < f h` for every `h ≥ 1`. -/
private theorem sum_norm_sum_range_pow_four_lt_of_forall (hχ : χ ≠ 1) {f : ℝ → ℝ}
    (hf : ∀ S : Finset (ZMod p), S.Nonempty → ∑ x, ‖∑ s ∈ S, χ (x + s)‖ ^ 4 < f #S)
    (hmono : MonotoneOn f (Set.Ici 1)) {h : ℕ} (hh : 1 ≤ h) (hpos : 0 < f h) :
    ∑ x : ZMod p, ‖∑ m ∈ range h, χ (x + m)‖ ^ 4 < f h := by
  simp_rw [sum_range_apply_add_eq_sum_image hχ]
  set S := (range (h % p)).image (fun k : ℕ ↦ (k : ZMod p))
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hpos
  refine (hf S hS).trans_le (hmono (Nat.one_le_cast.mpr hS.card_pos) (Nat.one_le_cast.mpr hh) ?_)
  rw [card_image_of_injOn (injOn_natCast_range_mod h), card_range]
  exact Nat.cast_le.mpr (Nat.mod_le _ _)

/-- **McGown and Trudgian's fourth moment modulo `p`, order greater than `2`.** For a character `χ`
of order greater than `2` modulo a prime `p` and every `h ≥ 1`,
`W₂(h) = ∑_{x mod p} ‖∑_{0 ≤ m < h} χ (x + m)‖⁴ < (2h² - h) p + 3 (h⁴ - 2h² + h) √p`. -/
theorem sum_norm_sum_range_pow_four_lt_of_two_lt_orderOf (hχ : 2 < orderOf χ) {h : ℕ}
    (hh : 1 ≤ h) :
    ∑ x : ZMod p, ‖∑ m ∈ range h, χ (x + m)‖ ^ 4 <
      (2 * h ^ 2 - h) * p + 3 * ((h : ℝ) ^ 4 - 2 * h ^ 2 + h) * √p := by
  have hχ1 : χ ≠ 1 := by rintro rfl; simp at hχ
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine sum_norm_sum_range_pow_four_lt_of_forall hχ1
    (f := fun t ↦ (2 * t ^ 2 - t) * p + 3 * (t ^ 4 - 2 * t ^ 2 + t) * √p)
    (fun S hS ↦ by simpa using MulChar.sum_norm_sum_apply_add_pow_four_lt_of_two_lt_orderOf hχ S hS)
    ?_ hh ?_
  · intro t (ht : 1 ≤ t) u (hu : 1 ≤ u) htu
    -- both coefficients increase on `[1, ∞)`
    have hA : 2 * t ^ 2 - t ≤ 2 * u ^ 2 - u := by nlinarith
    have hB : t ^ 4 - 2 * t ^ 2 + t ≤ u ^ 4 - 2 * u ^ 2 + u := by
      rw [← sub_nonneg, show u ^ 4 - 2 * u ^ 2 + u - (t ^ 4 - 2 * t ^ 2 + t) =
          (u - t) * ((u - 1) * (u ^ 2 + u - 1) + t * (u ^ 2 + u * t + t ^ 2 - 2)) by ring]
      exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by nlinarith))
        (mul_nonneg (by linarith) (by nlinarith)))
    dsimp only
    gcongr
  · have hh1 : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr hh
    have hB : 0 ≤ (h : ℝ) ^ 4 - 2 * h ^ 2 + h := by
      have e : (h : ℝ) ^ 4 - 2 * h ^ 2 + h = h * ((h - 1) * (h ^ 2 + h - 1)) := by ring
      rw [e]
      exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by nlinarith))
    have hA : 0 < (2 * (h : ℝ) ^ 2 - h) * p := mul_pos (by nlinarith) hp
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hB) (Real.sqrt_nonneg (p : ℝ))
    linarith

/-- **McGown and Trudgian's fourth moment modulo `p`, order `2`.** For the character `χ` of
order `2` modulo a prime `p` and every `h ≥ 1`,
`W₂(h) = ∑_{x mod p} ‖∑_{0 ≤ m < h} χ (x + m)‖⁴ < (3h² - 2h) p + 2 (h⁴ - 3h² + 2h) √p`. -/
theorem sum_norm_sum_range_pow_four_lt_of_orderOf_eq_two (hχ : orderOf χ = 2) {h : ℕ}
    (hh : 1 ≤ h) :
    ∑ x : ZMod p, ‖∑ m ∈ range h, χ (x + m)‖ ^ 4 <
      (3 * h ^ 2 - 2 * h) * p + 2 * ((h : ℝ) ^ 4 - 3 * h ^ 2 + 2 * h) * √p := by
  have hχ1 : χ ≠ 1 := by rintro rfl; simp at hχ
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine sum_norm_sum_range_pow_four_lt_of_forall hχ1
    (f := fun t ↦ (3 * t ^ 2 - 2 * t) * p + 2 * (t ^ 4 - 3 * t ^ 2 + 2 * t) * √p)
    (fun S hS ↦ by simpa using MulChar.sum_norm_sum_apply_add_pow_four_lt_of_orderOf_eq_two hχ S hS)
    ?_ hh ?_
  · intro t (ht : 1 ≤ t) u (hu : 1 ≤ u) htu
    -- both coefficients increase on `[1, ∞)`
    have hA : 3 * t ^ 2 - 2 * t ≤ 3 * u ^ 2 - 2 * u := by nlinarith
    have hB : t ^ 4 - 3 * t ^ 2 + 2 * t ≤ u ^ 4 - 3 * u ^ 2 + 2 * u := by
      rw [← sub_nonneg, show u ^ 4 - 3 * u ^ 2 + 2 * u - (t ^ 4 - 3 * t ^ 2 + 2 * t) =
          (u - t) * ((u - 1) ^ 2 * (u + 2) + t * (u ^ 2 + u * t + t ^ 2 - 3)) by ring]
      exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
        (mul_nonneg (by linarith) (by nlinarith)))
    dsimp only
    gcongr
  · have hh1 : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr hh
    have hB : 0 ≤ (h : ℝ) ^ 4 - 3 * h ^ 2 + 2 * h := by
      have e : (h : ℝ) ^ 4 - 3 * h ^ 2 + 2 * h = h * ((h - 1) ^ 2 * (h + 2)) := by ring
      rw [e]
      exact mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (by linarith))
    have hA : 0 < (3 * (h : ℝ) ^ 2 - 2 * h) * p := mul_pos (by nlinarith) hp
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB) (Real.sqrt_nonneg (p : ℝ))
    linarith

end DirichletCharacter
