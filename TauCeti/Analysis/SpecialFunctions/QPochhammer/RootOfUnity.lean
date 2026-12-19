/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Ring.QPochhammer.Basic
import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Ring.QPochhammer.CyclicHypergeom
import TauCeti.Algebra.Ring.QPochhammer.Order
import TauCeti.Analysis.Complex.RootsOfUnity.NormOneSub

/-!
# A lower bound for finite Euler products near a root of unity

Let `ζ` be a primitive `m`-th root of unity and let `x` be a real number in `[0, 1]`. The finite
Euler product `(ζ x; ζ x)_n = ∏_{j = 1}^n (1 - ζ ^ j x ^ j)` is small only through its factors with
`m ∣ j`. The main result compares it with a real product over blocks of length `m`:

`exp(-m²) / m ^ m * (x ^ m²; x ^ m²)_{⌊n / m⌋} ≤ ‖(ζ x; ζ x)_n‖`.

The constant depends only on `m`. For `m = 1` and `m = 2` the same bound holds with the constant
`1`. The bound of `TauCeti.qPochhammer_le_norm_of_norm_le` has the
product `(x; x)_n` on the left side, which has about `m` times as many small factors.

For the proof, let `u = x ^ (m k)` and `v = u x ^ m`. In the block `m k < j ≤ m (k + 1)`, replace
each `x ^ j` by `v`. This gives the product `(ζ v; ζ)_m = 1 - v ^ m`. The norms of the factors
change by at most `exp(m (u - v))`, because a factor `1 - z y` with `z ^ m = 1`, `z ≠ 1` and
`y ≥ 0` has norm at least `1 / m`. The differences `u - v` of all blocks have a sum of at most `1`.

## Main results

* `IsPrimitiveRoot.exp_neg_div_mul_qPochhammer_le_norm`: the lower bound for every `m`.
* `IsPrimitiveRoot.qPochhammer_le_norm_of_le_two`: the lower bound with the constant `1` for
  `m ≤ 2`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, arXiv:1812.07690,
  §4.1, the proof of Lemma 2.1.
-/

public section

open Finset

namespace TauCeti

variable {m : ℕ} {ζ : ℂ} {x : ℝ}

/-- If `ζ ^ m = 1`, then the power of `ζ x` at a multiple of `m` is real. -/
private theorem mul_ofReal_pow_mul (hζ : ζ ^ m = 1) (k : ℕ) :
    (ζ * (x : ℂ)) ^ (m * k) = ((x ^ (m * k) : ℝ) : ℂ) := by
  simp [mul_pow, pow_mul ζ, hζ]

/-- The norm of the finite product at real parameters is its absolute value. -/
private theorem norm_qPochhammer_ofReal (y : ℝ) (n : ℕ) :
    ‖qPochhammer (y : ℂ) y n‖ = |qPochhammer y y n| := by
  have h := map_qPochhammer Complex.ofRealHom y y n
  rw [Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe] at h
  rw [← h, Complex.norm_real, Real.norm_eq_abs]

/-- The lower bound for one block of `m` consecutive factors. -/
private theorem one_sub_pow_le_norm_qPochhammer_mul_exp (hζ : IsPrimitiveRoot ζ m)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) {u : ℝ} (hu₀ : 0 ≤ u) :
    1 - (u * x ^ m) ^ m ≤
      ‖qPochhammer (ζ * x * u) (ζ * x) m‖ * Real.exp (m ^ 2 * (u - u * x ^ m)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hv₀ : 0 ≤ u * x ^ m := by positivity
  have hvu : u * x ^ m ≤ u := mul_le_of_le_one_right hu₀ (pow_le_one₀ hx₀ hx₁)
  have hprod : qPochhammer (ζ * ((u * x ^ m : ℝ) : ℂ)) ζ m =
      ((1 - (u * x ^ m) ^ m : ℝ) : ℂ) := by
    rw [hζ.qPochhammer_eq_one_sub_pow (Nat.pos_of_ne_zero hm), mul_pow, hζ.pow_eq_one, one_mul]
    push_cast
    ring
  have hexp : Real.exp (m ^ 2 * (u - u * x ^ m)) =
      ∏ _i ∈ range m, Real.exp (m * (u - u * x ^ m)) := by
    rw [prod_const, card_range, ← Real.exp_natCast_mul]
    congr 1
    ring
  calc 1 - (u * x ^ m) ^ m ≤ ‖((1 - (u * x ^ m) ^ m : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]
        exact Real.le_norm_self _
    _ = ∏ i ∈ range m, ‖1 - ζ ^ (i + 1) * ((u * x ^ m : ℝ) : ℂ)‖ := by
        rw [← hprod, qPochhammer_def, norm_prod]
        exact prod_congr rfl fun i _ ↦ by rw [pow_succ', mul_right_comm]
    _ ≤ ∏ i ∈ range m, ‖1 - ζ ^ (i + 1) * ((u * x ^ (i + 1) : ℝ) : ℂ)‖ *
          Real.exp (m * (u - u * x ^ m)) := by
        refine prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i hi ↦ ?_
        have him : i + 1 ≤ m := mem_range.1 hi
        have hyu : u * x ^ (i + 1) ≤ u := mul_le_of_le_one_right hu₀ (pow_le_one₀ hx₀ hx₁)
        rcases him.eq_or_lt with h | h
        · rw [h]
          exact le_mul_of_one_le_right (norm_nonneg _)
            (Real.one_le_exp (mul_nonneg m.cast_nonneg (sub_nonneg.2 hvu)))
        · have hvy : u * x ^ m ≤ u * x ^ (i + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx₀ hx₁ him) hu₀
          refine (Complex.norm_one_sub_mul_le_mul_exp hm ?_
            (hζ.pow_ne_one_of_pos_of_lt i.succ_ne_zero h) (hv₀.trans hvy) hvy).trans ?_
          · rw [pow_right_comm, hζ.pow_eq_one, one_pow]
          · gcongr
    _ = ‖qPochhammer (ζ * x * u) (ζ * x) m‖ * Real.exp (m ^ 2 * (u - u * x ^ m)) := by
        rw [prod_mul_distrib, hexp, qPochhammer_def, norm_prod]
        congr 1
        refine prod_congr rfl fun i _ ↦ ?_
        congr 2
        push_cast
        ring

/-- The lower bound for a whole number of blocks. -/
private theorem qPochhammer_le_norm_qPochhammer_mul_exp (hζ : IsPrimitiveRoot ζ m)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (k : ℕ) :
    qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) k ≤
      ‖qPochhammer (ζ * x) (ζ * x) (m * k)‖ * Real.exp (m ^ 2 * (1 - x ^ (m * k))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu₀ : 0 ≤ x ^ (m * k) := pow_nonneg hx₀ _
    have hu₁ : x ^ (m * k) ≤ 1 := pow_le_one₀ hx₀ hx₁
    have hlast : 1 - x ^ m ^ 2 * (x ^ m ^ 2) ^ k = 1 - (x ^ (m * k) * x ^ m) ^ m := by ring
    have hblock := one_sub_pow_le_norm_qPochhammer_mul_exp hζ hx₀ hx₁ hu₀
    have hnonneg : 0 ≤ 1 - (x ^ (m * k) * x ^ m) ^ m :=
      sub_nonneg.2 (pow_le_one₀ (by positivity)
        ((mul_le_of_le_one_right hu₀ (pow_le_one₀ hx₀ hx₁)).trans hu₁))
    rw [qPochhammer_succ, hlast, mul_add_one, qPochhammer_add,
      mul_ofReal_pow_mul hζ.pow_eq_one, norm_mul]
    refine (mul_le_mul ih hblock hnonneg (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    ring

/-- **The block lower bound for finite Euler products.** Let `ζ` be a primitive `m`-th root of unity
and `x ∈ [0, 1]`. Then `(ζ x; ζ x)_n` is bounded below by `(x ^ m²; x ^ m²)_{⌊n / m⌋}`, up to the
constant `exp(-m²) / m ^ m`, which depends only on `m`. -/
theorem _root_.IsPrimitiveRoot.exp_neg_div_mul_qPochhammer_le_norm (hζ : IsPrimitiveRoot ζ m)
    (hm : m ≠ 0) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    Real.exp (-m ^ 2) / m ^ m * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) ≤
      ‖qPochhammer (ζ * x) (ζ * x) n‖ := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hm)
  have hr : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm)
  have hu₀ : 0 ≤ x ^ (m * (n / m)) := pow_nonneg hx₀ _
  -- The factors after the last whole block.
  have hrest : ((m : ℝ) ^ m)⁻¹ ≤
      ‖qPochhammer (ζ * x * ((x ^ (m * (n / m)) : ℝ) : ℂ)) (ζ * x) (n % m)‖ := by
    calc ((m : ℝ) ^ m)⁻¹ ≤ ((m : ℝ) ^ (n % m))⁻¹ := by gcongr
      _ = ∏ _i ∈ range (n % m), (m : ℝ)⁻¹ := by rw [prod_const, card_range, inv_pow]
      _ ≤ _ := by
        rw [qPochhammer_def, norm_prod]
        refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
        have hy₀ : 0 ≤ x ^ (m * (n / m)) * x ^ (i + 1) := by positivity
        have hroot : (ζ ^ (i + 1)) ^ m = 1 := by
          rw [pow_right_comm, hζ.pow_eq_one, one_pow]
        have hinv : (m : ℝ)⁻¹ ≤ 2 / m := by
          rw [inv_eq_one_div]
          gcongr
          exact one_le_two
        refine (hinv.trans <| Complex.two_div_natCast_le_norm_one_sub_mul hroot
          (hζ.pow_ne_one_of_pos_of_lt i.succ_ne_zero
            ((Nat.succ_le_of_lt (mem_range.1 hi)).trans_lt hr)) hy₀).trans_eq ?_
        congr 2
        push_cast
        ring
  have hblocks : Real.exp (-m ^ 2) * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) ≤
      ‖qPochhammer (ζ * x) (ζ * x) (m * (n / m))‖ := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    refine (qPochhammer_le_norm_qPochhammer_mul_exp hζ hx₀ hx₁ (n / m)).trans ?_
    gcongr
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ hu₀)
  calc Real.exp (-m ^ 2) / m ^ m * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m)
      = Real.exp (-m ^ 2) * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) * ((m : ℝ) ^ m)⁻¹ := by
        rw [div_eq_mul_inv, mul_right_comm]
    _ ≤ ‖qPochhammer (ζ * x) (ζ * x) (m * (n / m))‖ *
        ‖qPochhammer (ζ * x * ((x ^ (m * (n / m)) : ℝ) : ℂ)) (ζ * x) (n % m)‖ := by
        gcongr
    _ = ‖qPochhammer (ζ * x) (ζ * x) n‖ := by
        rw [← norm_mul, ← mul_ofReal_pow_mul hζ.pow_eq_one, ← qPochhammer_add, Nat.div_add_mod]

/-- The lower bound for `ζ = -1`. Two consecutive factors have the product
`(1 + a) (1 - b) ≥ 1 - b ^ 2` with `a = x ^ (2 k + 1)` and `b = x ^ (2 k + 2)`. -/
private theorem qPochhammer_pow_four_le (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    qPochhammer (x ^ 4) (x ^ 4) (n / 2) ≤ qPochhammer (-x) (-x) n := by
  have hP (k : ℕ) : 0 ≤ qPochhammer (x ^ 4) (x ^ 4) k :=
    qPochhammer_nonneg (pow_le_one₀ hx₀ hx₁) (pow_nonneg hx₀ 4) (pow_le_one₀ hx₀ hx₁) k
  have hodd (k : ℕ) : -x * (-x) ^ (2 * k) = -x ^ (2 * k + 1) := by
    rw [← pow_succ', Odd.neg_pow (odd_two_mul_add_one k)]
  have heven (k : ℕ) : qPochhammer (x ^ 4) (x ^ 4) k ≤ qPochhammer (-x) (-x) (2 * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hab : x ^ (2 * k + 2) ≤ x ^ (2 * k + 1) := pow_le_pow_of_le_one hx₀ hx₁ (by omega)
      have hb : -x * (-x) ^ (2 * k + 1) = x ^ (2 * k + 2) := by
        rw [← pow_succ', Even.neg_pow ⟨k + 1, by omega⟩]
      have hstep : 1 - x ^ 4 * (x ^ 4) ^ k ≤
          (1 - -x * (-x) ^ (2 * k)) * (1 - -x * (-x) ^ (2 * k + 1)) := by
        rw [hodd, hb, sub_neg_eq_add]
        calc 1 - x ^ 4 * (x ^ 4) ^ k = (1 + x ^ (2 * k + 2)) * (1 - x ^ (2 * k + 2)) := by ring
          _ ≤ (1 + x ^ (2 * k + 1)) * (1 - x ^ (2 * k + 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 (pow_le_one₀ hx₀ hx₁))
      have hnonneg : 0 ≤ 1 - x ^ 4 * (x ^ 4) ^ k := by
        rw [← pow_succ', sub_nonneg]
        exact pow_le_one₀ (pow_nonneg hx₀ 4) (pow_le_one₀ hx₀ hx₁)
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, qPochhammer_succ, qPochhammer_succ,
        qPochhammer_succ, mul_assoc]
      exact mul_le_mul ih hstep hnonneg ((hP k).trans ih)
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Nat.mul_div_cancel_left k two_pos]
    exact heven k
  · rw [show (2 * k + 1) / 2 = k by omega, qPochhammer_succ, hodd, sub_neg_eq_add]
    exact (heven k).trans (le_mul_of_one_le_right ((hP k).trans (heven k))
      (le_add_of_nonneg_right (pow_nonneg hx₀ _)))

/-- **The block lower bound for `m ≤ 2`.** For `ζ = 1` and for `ζ = -1`, the lower bound
`(x ^ m²; x ^ m²)_{⌊n / m⌋} ≤ ‖(ζ x; ζ x)_n‖` holds with the constant `1`. -/
theorem _root_.IsPrimitiveRoot.qPochhammer_le_norm_of_le_two (hζ : IsPrimitiveRoot ζ m)
    (hm : m ≠ 0) (hm₂ : m ≤ 2) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) ≤ ‖qPochhammer (ζ * x) (ζ * x) n‖ := by
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · simpa [IsPrimitiveRoot.one_right_iff.1 hζ, norm_qPochhammer_ofReal] using
      le_abs_self (qPochhammer x x n)
  · have h : ζ * (x : ℂ) = ((-x : ℝ) : ℂ) := by simp [hζ.eq_neg_one_of_two_right]
    rw [h, norm_qPochhammer_ofReal, show 2 ^ 2 = 4 by norm_num]
    exact (qPochhammer_pow_four_le hx₀ hx₁ n).trans (le_abs_self _)

end TauCeti
