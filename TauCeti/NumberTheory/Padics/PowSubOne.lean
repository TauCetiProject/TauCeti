/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Padics.Basic

/-!
# The distance from `1` of `p`-power powers in a normed ring over `ℚ_[p]`

Let `R` be an ultrametric seminormed ring with a bounded action of `ℚ_[p]`. Raising an element `x`
to the `p`-th power moves it to distance `‖x ^ p - 1‖ ≤ max (‖x - 1‖ ^ p) (p⁻¹ ‖x - 1‖)` from
`1`: in `(1 + t) ^ p - 1 = t ^ p + ∑_{0 < i < p} (p choose i) tⁱ`, every middle coefficient is
divisible by `p`, so each middle term has norm at most `p⁻¹ ‖t‖ⁱ`. Written additively, with
`‖x - 1‖ ≤ p ^ (-a)`, the exponent `a` passes to at least `min (p a) (a + 1)`.

Iterating, `‖x ^ p ^ k - 1‖ ≤ p ^ (-c)` as soon as `c ≤ p ^ j a + (k - j)` for every `j ≤ k`
(`TauCeti.norm_pow_prime_pow_sub_one_le_rpow`), and the strict form holds when all these
inequalities are strict (`TauCeti.norm_pow_prime_pow_sub_one_lt_rpow`). The case `j = k` is the
pure power growth, and the case `j = 0` is the growth by one per step. The bound needs no
condition on `‖(1 : R)‖` and no multiplicativity of the norm. This is the estimate behind the
power `p ^ κ` that Yu raises a principal unit to before taking its logarithm, as in Lemma 1.1 of
Yu's *Linear forms in p-adic logarithms II*.

## Main results

* `TauCeti.one_add_pow_prime_sub_one_sub_pow`: the middle binomial terms,
  `(1 + t) ^ p - 1 - t ^ p = ∑_{0 < i < p} (p choose i) tⁱ`.
* `TauCeti.norm_choose_smul_pow_le`: each middle term has norm at most `p⁻¹ ‖t‖ⁱ`.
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

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*}

section Ring

variable [Ring R] [Module ℚ_[p] R]

/-- The middle binomial terms: `(1 + t) ^ p - 1 - t ^ p = ∑_{0 < i < p} (p choose i) tⁱ`. -/
theorem one_add_pow_prime_sub_one_sub_pow (t : R) :
    (1 + t) ^ p - 1 - t ^ p = ∑ i ∈ Ico 1 p, ((p.choose i : ℕ) : ℚ_[p]) • t ^ i := by
  rw [add_comm, (Commute.one_right t).add_pow, sum_range_succ, sum_range_eq_add_Ico _ hp.out.pos]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
  abel

end Ring

variable [SeminormedRing R] [Module ℚ_[p] R] [IsBoundedSMul ℚ_[p] R]

/-- Each middle binomial term has norm at most `p⁻¹ ‖t‖ⁱ`, since `p` divides `p choose i`. -/
theorem norm_choose_smul_pow_le {i : ℕ} (hi : i ∈ Ico 1 p) (t : R) :
    ‖((p.choose i : ℕ) : ℚ_[p]) • t ^ i‖ ≤ (p : ℝ)⁻¹ * ‖t‖ ^ i := by
  rw [mem_Ico] at hi
  obtain ⟨m, hm⟩ := hp.out.dvd_choose_self (by omega) hi.2
  have hnorm : ‖((p.choose i : ℕ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [hm, Nat.cast_mul, norm_mul, Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (by simpa using Padic.norm_int_le_one m)
  exact (norm_smul_le _ _).trans
    (mul_le_mul hnorm (norm_pow_le' t hi.1) (norm_nonneg _) (by positivity))

variable [IsUltrametricDist R]

/-- **The `p`-th power step.** In an ultrametric seminormed ring with a bounded `ℚ_[p]`-action,
`‖x ^ p - 1‖ ≤ max (‖x - 1‖ ^ p) (p⁻¹ ‖x - 1‖)`. -/
theorem norm_pow_prime_sub_one_le (x : R) :
    ‖x ^ p - 1‖ ≤ max (‖x - 1‖ ^ p) ((p : ℝ)⁻¹ * ‖x - 1‖) := by
  obtain ⟨t, rfl⟩ : ∃ t, x = 1 + t := ⟨x - 1, (add_sub_cancel 1 x).symm⟩
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le)
  rw [add_sub_cancel_left, ← sub_add_cancel ((1 + t) ^ p - 1) (t ^ p)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ?_ ((norm_pow_le' t hp.out.pos).trans (le_max_left _ _)))
  rw [one_add_pow_prime_sub_one_sub_pow]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦
    (norm_choose_smul_pow_le hi t).trans ?_
  -- `p⁻¹ ‖t‖ⁱ ≤ p⁻¹ ‖t‖` when `‖t‖ ≤ 1`, and `p⁻¹ ‖t‖ⁱ ≤ ‖t‖ ^ p` when `1 ≤ ‖t‖`.
  obtain ⟨hi1, hip⟩ := mem_Ico.1 hi
  rcases le_total ‖t‖ 1 with ht | ht
  · exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg t) ht (by omega))
      (by positivity)).trans (le_max_right _ _)
  · exact ((mul_le_of_le_one_left (by positivity) hp1).trans
      (pow_le_pow_right₀ ht hip.le)).trans (le_max_left _ _)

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
