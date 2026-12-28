/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Padics.Basic

/-!
# The distance from `1` of `p`-power powers in a `p`-adic algebra

Let `R` be an ultrametric seminormed algebra over `ℚ_[p]`. Raising an element `x` to the `p`-th
power moves it to distance `‖x ^ p - 1‖ ≤ max (‖x - 1‖ ^ p) (p⁻¹ ‖x - 1‖)` from `1`: in
`(1 + t) ^ p - 1 = t ^ p + p S`, every term of `S` is a natural multiple of `t ^ k` with
`0 < k < p`. Written additively, with
`‖x - 1‖ ≤ p ^ (-a)`, the exponent `a` passes to at least `min (p a) (a + 1)`.

Iterating, `‖x ^ p ^ k - 1‖ ≤ p ^ (-c)` as soon as `c ≤ p ^ j a + (k - j)` for every `j ≤ k`
(`TauCeti.norm_pow_prime_pow_sub_one_le_rpow`), and the strict form holds when all these
inequalities are strict (`TauCeti.norm_pow_prime_pow_sub_one_lt_rpow`). The case `j = k` is the
pure power growth, and the case `j = 0` is the growth by one per step. The bound needs no
condition on `‖(1 : R)‖` and no multiplicativity of the norm. This is the estimate behind the
power `p ^ κ` that Yu raises a principal unit to before taking its logarithm, as in Lemma 1.1 of
Yu's *Linear forms in p-adic logarithms II*.

## Main results

* `TauCeti.norm_pow_prime_sub_one_le`: `‖x ^ p - 1‖ ≤ max (‖x - 1‖ ^ p) (p⁻¹ ‖x - 1‖)`.
* `TauCeti.norm_pow_prime_pow_sub_one_le_rpow`: if `‖x - 1‖ ≤ p ^ (-a)`, then
  `‖x ^ p ^ k - 1‖ ≤ p ^ (-c)` whenever `c ≤ p ^ j a + (k - j)` for all `j ≤ k`.
* `TauCeti.norm_pow_prime_pow_sub_one_lt_rpow`: the strict form.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1,
  Lemma 1.1.
-/

public section

open Finset

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [SeminormedRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]

/-- **The `p`-th power step.** In an ultrametric seminormed `ℚ_[p]`-algebra,
`‖x ^ p - 1‖ ≤ max (‖x - 1‖ ^ p) (p⁻¹ ‖x - 1‖)`. -/
theorem norm_pow_prime_sub_one_le (x : R) :
    ‖x ^ p - 1‖ ≤ max (‖x - 1‖ ^ p) ((p : ℝ)⁻¹ * ‖x - 1‖) := by
  set t := x - 1
  have hxt : x = t + 1 := (sub_add_cancel x 1).symm
  -- Each middle term `C(p, k) tᵏ` is `p` times a natural multiple of `tᵏ`, `0 < k < p`.
  have hS : ‖∑ k ∈ Ioo 0 p, t ^ k * 1 ^ (p - k) * ((p.choose k / p : ℕ) : R)‖ ≤
      max ‖t‖ (‖t‖ ^ p) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      ((norm_nonneg t).trans (le_max_left _ _)) fun k hk ↦ ?_
    obtain ⟨hk0, hkp⟩ := mem_Ioo.1 hk
    rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul]
    refine (IsUltrametricDist.norm_nsmul_le _ _).trans ((norm_pow_le' t hk0).trans ?_)
    rcases le_total ‖t‖ 1 with ht | ht
    · exact (pow_le_of_le_one (norm_nonneg t) ht hk0.ne').trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ ht hkp.le).trans (le_max_right _ _)
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le)
  rw [hxt, (Commute.one_right t).add_pow_prime_eq' hp.out, one_pow, add_assoc, add_sub_assoc,
    add_sub_cancel_left]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((norm_pow_le' t hp.out.pos).trans (le_max_left _ _)) ?_)
  rw [norm_natCast_mul (p := p), Padic.norm_p]
  refine (mul_le_mul_of_nonneg_left hS hp0).trans ?_
  rw [mul_max_of_nonneg _ _ hp0, max_comm]
  exact max_le_max_right _ (mul_le_of_le_one_left (by positivity) hp1)

/-- **Iterated `p`-th powers.** If `‖x - 1‖ ≤ p ^ (-a)`, then
`‖x ^ p ^ k - 1‖ ≤ p ^ (-c)` for every `c` with `c ≤ p ^ j a + (k - j)` for all `j ≤ k`. Each
`p`-th power multiplies the exponent by `p` or adds `1` to it, and `p ^ j a + (k - j)` is the
exponent after `j` multiplications and `k - j` additions. -/
theorem norm_pow_prime_pow_sub_one_le_rpow {x : R} {a : ℝ}
    (hx : ‖x - 1‖ ≤ (p : ℝ) ^ (-a)) (k : ℕ) {c : ℝ}
    (hc : ∀ j ≤ k, c ≤ (p : ℝ) ^ j * a + ((k : ℝ) - j)) :
    ‖x ^ p ^ k - 1‖ ≤ (p : ℝ) ^ (-c) := by
  have hp1 : (1 : ℝ) < p := one_lt_natCast_p
  have hp0 : (0 : ℝ) < p := natCast_p_pos
  induction k generalizing c with
  | zero =>
    have := hc 0 le_rfl
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, sub_zero, add_zero, pow_one] at this ⊢
    exact hx.trans (Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg this))
  | succ k ih =>
    -- The two bounds from the induction hypothesis, at `c - 1` and at `c / p`.
    have hsub : ‖x ^ p ^ k - 1‖ ≤ (p : ℝ) ^ (-(c - 1)) := ih fun j hj ↦ by
      have := hc j (by omega)
      push_cast at this
      linarith
    have hdiv : ‖x ^ p ^ k - 1‖ ≤ (p : ℝ) ^ (-(c / p)) := ih fun j hj ↦ by
      have h := hc (j + 1) (by omega)
      push_cast at h
      have hkj : (0 : ℝ) ≤ k - j := sub_nonneg.2 (by exact_mod_cast hj)
      rw [div_le_iff₀ hp0, add_mul, show (p : ℝ) ^ j * a * p = p ^ (j + 1) * a by ring]
      have := mul_le_mul_of_nonneg_left hp1.le hkj
      linarith
    rw [pow_succ, pow_mul]
    refine (norm_pow_prime_sub_one_le _).trans (max_le ?_ ?_)
    · calc ‖x ^ p ^ k - 1‖ ^ p ≤ ((p : ℝ) ^ (-(c / p))) ^ p :=
            pow_le_pow_left₀ (norm_nonneg _) hdiv p
        _ = (p : ℝ) ^ (-c) := by
            rw [← Real.rpow_mul_natCast hp0.le]
            congr 1
            field_simp
    · calc (p : ℝ)⁻¹ * ‖x ^ p ^ k - 1‖ ≤ (p : ℝ)⁻¹ * (p : ℝ) ^ (-(c - 1)) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (p : ℝ) ^ (-c) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hp0]
            congr 1
            ring

/-- **Iterated `p`-th powers, strict form.** If `‖x - 1‖ ≤ p ^ (-a)`, then
`‖x ^ p ^ k - 1‖ < p ^ (-c)` for every `c` with `c < p ^ j a + (k - j)` for all `j ≤ k`. -/
theorem norm_pow_prime_pow_sub_one_lt_rpow {x : R} {a : ℝ}
    (hx : ‖x - 1‖ ≤ (p : ℝ) ^ (-a)) (k : ℕ) {c : ℝ}
    (hc : ∀ j ≤ k, c < (p : ℝ) ^ j * a + ((k : ℝ) - j)) :
    ‖x ^ p ^ k - 1‖ < (p : ℝ) ^ (-c) := by
  set m := (range (k + 1)).inf' nonempty_range_add_one
    fun j ↦ (p : ℝ) ^ j * a + ((k : ℝ) - j)
  have hm : c < m := (lt_inf'_iff _).2 fun j hj ↦ hc j (Nat.lt_succ_iff.1 (mem_range.1 hj))
  refine (norm_pow_prime_pow_sub_one_le_rpow hx k (c := m) fun j hj ↦
    inf'_le _ (mem_range.2 (Nat.lt_succ_of_le hj))).trans_lt ?_
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_natCast_p (neg_lt_neg hm)

end TauCeti
