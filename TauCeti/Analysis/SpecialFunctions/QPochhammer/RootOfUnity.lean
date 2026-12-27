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
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Complex

/-!
# Bounds for finite Euler products near a root of unity

Let `ζ` be a primitive `m`-th root of unity and let `x` be a real number in `[0, 1]`. The finite
Euler product `(ζ x; ζ x)_n = ∏_{j = 1}^n (1 - ζ ^ j x ^ j)` is small only through its factors with
`m ∣ j`. The main result compares it with a real product over blocks of length `m`:

`exp(-m²) / m ^ m * (x ^ m²; x ^ m²)_{⌊n / m⌋} ≤ ‖(ζ x; ζ x)_n‖`.

The constant depends only on `m`. For `m = 1` and `m = 2` the same bound holds with the constant
`1`. The bound of `TauCeti.qPochhammer_le_norm_of_norm_le` has the
product `(x; x)_n` on the left side, which has about `m` times as many small factors.

In the other direction, `‖(ζ x; ζ x)_n‖ ≤ 2 ^ m exp(m²) (x ^ m²; x ^ m²)_{⌊n / m⌋}`. So the real
product determines the norm of the product at a root of unity of order `m` up to constants.

For the proof, let `u = x ^ (m k)` and `v = u x ^ m`. In the block `m k < j ≤ m (k + 1)`, replace
each `x ^ j` by `v`. This gives the product `(ζ v; ζ)_m = 1 - v ^ m`. The norm of each factor
changes by at most the factor `exp(m (u - v))` in either direction, because a factor `1 - z y` with
`z ^ m = 1`, `z ≠ 1` and `y ≥ 0` has norm at least `1 / m`. The differences `u - v` of all blocks
have a sum of at most `1`.

## Main results

* `IsPrimitiveRoot.exp_neg_div_mul_qPochhammer_le_norm`: the lower bound for every `m`.
* `IsPrimitiveRoot.norm_qPochhammer_le_mul_qPochhammer`: the upper bound for every `m`.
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

/-- The norm of a block of `m` consecutive factors as a product. -/
private theorem norm_qPochhammer_mul_eq_prod (u : ℝ) (n : ℕ) :
    ‖qPochhammer (ζ * x * u) (ζ * x) n‖ =
      ∏ i ∈ range n, ‖1 - ζ ^ (i + 1) * ((u * x ^ (i + 1) : ℝ) : ℂ)‖ := by
  rw [qPochhammer_def, norm_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  congr 2
  push_cast
  ring

/-- If the coefficients `a i` and `b i ≥ 0` differ by at most `d`, and agree in the factor with
`ζ ^ (i + 1) = 1`, then the products of `‖1 - ζ ^ (i + 1) a i‖` and `‖1 - ζ ^ (i + 1) b i‖` over
`i < m` differ at most by the factor `exp(m² d)`. -/
private theorem prod_norm_one_sub_le_mul_exp (hζ : IsPrimitiveRoot ζ m) {a b : ℕ → ℝ} {d : ℝ}
    (hb : ∀ i < m, 0 ≤ b i) (hd : ∀ i < m, |b i - a i| ≤ d) (h : ∀ i, i + 1 = m → a i = b i) :
    ∏ i ∈ range m, ‖1 - ζ ^ (i + 1) * (a i : ℂ)‖ ≤
      (∏ i ∈ range m, ‖1 - ζ ^ (i + 1) * (b i : ℂ)‖) * Real.exp (m ^ 2 * d) := by
  have hexp : Real.exp (m ^ 2 * d) = ∏ _i ∈ range m, Real.exp (m * d) := by
    rw [prod_const, card_range, ← Real.exp_natCast_mul]
    ring_nf
  rw [hexp, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i hi ↦ ?_
  have him : i < m := mem_range.1 hi
  rcases (Nat.succ_le_of_lt him).eq_or_lt with h' | h'
  · rw [h i h']
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg m.cast_nonneg ((abs_nonneg _).trans (hd i him))))
  · refine (Complex.norm_one_sub_mul_le_mul_exp (Nat.ne_zero_of_lt him) ?_
      (hζ.pow_ne_one_of_pos_of_lt i.succ_ne_zero h') (a i) (hb i him)).trans ?_
    · rw [pow_right_comm, hζ.pow_eq_one, one_pow]
    · gcongr
      exact hd i him

/-- One block of `m` consecutive factors agrees with `1 - (u x ^ m) ^ m` up to the factor
`exp(m² (u - u x ^ m))`. -/
private theorem norm_qPochhammer_block (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (hx₀ : 0 ≤ x)
    (hx₁ : x ≤ 1) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    1 - (u * x ^ m) ^ m ≤
        ‖qPochhammer (ζ * x * u) (ζ * x) m‖ * Real.exp (m ^ 2 * (u - u * x ^ m)) ∧
      ‖qPochhammer (ζ * x * u) (ζ * x) m‖ ≤
        (1 - (u * x ^ m) ^ m) * Real.exp (m ^ 2 * (u - u * x ^ m)) := by
  have hv₀ : 0 ≤ u * x ^ m := by positivity
  have hv₁ : u * x ^ m ≤ 1 := (mul_le_of_le_one_right hu₀ (pow_le_one₀ hx₀ hx₁)).trans hu₁
  -- Replacing every `u x ^ (i + 1)` by `v = u x ^ m` gives the product `(ζ v; ζ)_m = 1 - v ^ m`.
  have hprod : 1 - (u * x ^ m) ^ m =
      ∏ i ∈ range m, ‖1 - ζ ^ (i + 1) * ((u * x ^ m : ℝ) : ℂ)‖ := by
    calc 1 - (u * x ^ m) ^ m = ‖((1 - (u * x ^ m) ^ m : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ hv₀ hv₁))]
      _ = ‖qPochhammer (ζ * ((u * x ^ m : ℝ) : ℂ)) ζ m‖ := by
          rw [hζ.qPochhammer_eq_one_sub_pow (Nat.pos_of_ne_zero hm), mul_pow ζ, hζ.pow_eq_one,
            one_mul]
          norm_cast
      _ = _ := by
          rw [qPochhammer_def, norm_prod]
          exact prod_congr rfl fun i _ ↦ by rw [pow_succ', mul_right_comm]
  have hd (i : ℕ) (hi : i < m) : |u * x ^ (i + 1) - u * x ^ m| ≤ u - u * x ^ m := by
    have h₁ : u * x ^ m ≤ u * x ^ (i + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx₀ hx₁ hi) hu₀
    have h₂ : u * x ^ (i + 1) ≤ u := mul_le_of_le_one_right hu₀ (pow_le_one₀ hx₀ hx₁)
    rw [abs_of_nonneg (sub_nonneg.2 h₁)]
    linarith
  rw [hprod, norm_qPochhammer_mul_eq_prod]
  exact ⟨prod_norm_one_sub_le_mul_exp hζ (fun _ _ ↦ by positivity) hd fun i hi ↦ by rw [hi],
    prod_norm_one_sub_le_mul_exp hζ (fun _ _ ↦ hv₀)
      (fun i hi ↦ (abs_sub_comm _ _).trans_le (hd i hi)) fun i hi ↦ by rw [hi]⟩

/-- A whole number of blocks agrees with `(x ^ m²; x ^ m²)_k` up to the factor
`exp(m² (1 - x ^ (m k)))`. -/
private theorem norm_qPochhammer_blocks (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (hx₀ : 0 ≤ x)
    (hx₁ : x ≤ 1) (k : ℕ) :
    qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) k ≤
        ‖qPochhammer (ζ * x) (ζ * x) (m * k)‖ * Real.exp (m ^ 2 * (1 - x ^ (m * k))) ∧
      ‖qPochhammer (ζ * x) (ζ * x) (m * k)‖ ≤
        qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) k * Real.exp (m ^ 2 * (1 - x ^ (m * k))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu₀ : 0 ≤ x ^ (m * k) := pow_nonneg hx₀ _
    have hu₁ : x ^ (m * k) ≤ 1 := pow_le_one₀ hx₀ hx₁
    have hblock := norm_qPochhammer_block hζ hm hx₀ hx₁ hu₀ hu₁
    have hP : 0 ≤ qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) k :=
      qPochhammer_nonneg (pow_le_one₀ hx₀ hx₁) (pow_nonneg hx₀ _) (pow_le_one₀ hx₀ hx₁) k
    have hlast : 1 - x ^ m ^ 2 * (x ^ m ^ 2) ^ k = 1 - (x ^ (m * k) * x ^ m) ^ m := by ring
    have hnonneg : 0 ≤ 1 - (x ^ (m * k) * x ^ m) ^ m :=
      sub_nonneg.2 (pow_le_one₀ (by positivity)
        ((mul_le_of_le_one_right hu₀ (pow_le_one₀ hx₀ hx₁)).trans hu₁))
    have hexp : Real.exp (m ^ 2 * (1 - x ^ (m * (k + 1)))) = Real.exp (m ^ 2 * (1 - x ^ (m * k))) *
        Real.exp (m ^ 2 * (x ^ (m * k) - x ^ (m * k) * x ^ m)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp, qPochhammer_succ, hlast, mul_add_one, qPochhammer_add,
      mul_ofReal_pow_mul hζ.pow_eq_one, norm_mul]
    exact ⟨(mul_le_mul ih.1 hblock.1 hnonneg (by positivity)).trans_eq (mul_mul_mul_comm ..),
      (mul_le_mul ih.2 hblock.2 (norm_nonneg _) (by positivity)).trans_eq (mul_mul_mul_comm ..)⟩

/-- Splitting off the factors after the last whole block. -/
private theorem norm_qPochhammer_eq_mul (hζ : ζ ^ m = 1) (n : ℕ) :
    ‖qPochhammer (ζ * x) (ζ * x) n‖ = ‖qPochhammer (ζ * x) (ζ * x) (m * (n / m))‖ *
      ‖qPochhammer (ζ * x * ((x ^ (m * (n / m)) : ℝ) : ℂ)) (ζ * x) (n % m)‖ := by
  rw [← norm_mul, ← mul_ofReal_pow_mul hζ, ← qPochhammer_add, Nat.div_add_mod]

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
        rw [norm_qPochhammer_mul_eq_prod]
        refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
        have hroot : (ζ ^ (i + 1)) ^ m = 1 := by
          rw [pow_right_comm, hζ.pow_eq_one, one_pow]
        have hinv : (m : ℝ)⁻¹ ≤ 2 / m := by
          rw [inv_eq_one_div]
          gcongr
          exact one_le_two
        exact hinv.trans <| Complex.two_div_natCast_le_norm_one_sub_mul hroot
          (hζ.pow_ne_one_of_pos_of_lt i.succ_ne_zero
            ((Nat.succ_le_of_lt (mem_range.1 hi)).trans_lt hr)) (by positivity)
  have hblocks : Real.exp (-m ^ 2) * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) ≤
      ‖qPochhammer (ζ * x) (ζ * x) (m * (n / m))‖ := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    refine (norm_qPochhammer_blocks hζ hm hx₀ hx₁ (n / m)).1.trans ?_
    gcongr
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ hu₀)
  calc Real.exp (-m ^ 2) / m ^ m * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m)
      = Real.exp (-m ^ 2) * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) * ((m : ℝ) ^ m)⁻¹ := by
        rw [div_eq_mul_inv, mul_right_comm]
    _ ≤ ‖qPochhammer (ζ * x) (ζ * x) (m * (n / m))‖ *
        ‖qPochhammer (ζ * x * ((x ^ (m * (n / m)) : ℝ) : ℂ)) (ζ * x) (n % m)‖ := by
        gcongr
    _ = ‖qPochhammer (ζ * x) (ζ * x) n‖ := (norm_qPochhammer_eq_mul hζ.pow_eq_one n).symm

/-- **The block upper bound for finite Euler products.** Let `ζ` be a primitive `m`-th root of unity
and `x ∈ [0, 1]`. Then `(ζ x; ζ x)_n` is bounded above by `(x ^ m²; x ^ m²)_{⌊n / m⌋}`, up to the
constant `2 ^ m exp(m²)`, which depends only on `m`. -/
theorem _root_.IsPrimitiveRoot.norm_qPochhammer_le_mul_qPochhammer (hζ : IsPrimitiveRoot ζ m)
    (hm : m ≠ 0) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    ‖qPochhammer (ζ * x) (ζ * x) n‖ ≤
      2 ^ m * Real.exp (m ^ 2) * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) := by
  have hu₀ : 0 ≤ x ^ (m * (n / m)) := pow_nonneg hx₀ _
  have hP : 0 ≤ qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) :=
    qPochhammer_nonneg (pow_le_one₀ hx₀ hx₁) (pow_nonneg hx₀ _) (pow_le_one₀ hx₀ hx₁) _
  -- The factors after the last whole block.
  have hrest : ‖qPochhammer (ζ * x * ((x ^ (m * (n / m)) : ℝ) : ℂ)) (ζ * x) (n % m)‖ ≤ 2 ^ m := by
    refine le_trans ?_ (pow_le_pow_right₀ one_le_two (Nat.mod_lt n (Nat.pos_of_ne_zero hm)).le)
    rw [norm_qPochhammer_mul_eq_prod]
    refine (prod_le_prod₀ (g := fun _ ↦ (2 : ℝ)) (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans_eq
      (by rw [prod_const, card_range])
    have h : x ^ (m * (n / m)) * x ^ (i + 1) ≤ 1 :=
      (mul_le_of_le_one_right hu₀ (pow_le_one₀ hx₀ hx₁)).trans (pow_le_one₀ hx₀ hx₁)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hm, one_pow,
      one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hblocks : ‖qPochhammer (ζ * x) (ζ * x) (m * (n / m))‖ ≤
      qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) * Real.exp (m ^ 2) := by
    refine (norm_qPochhammer_blocks hζ hm hx₀ hx₁ (n / m)).2.trans ?_
    gcongr
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ hu₀)
  rw [norm_qPochhammer_eq_mul hζ.pow_eq_one]
  exact (mul_le_mul hblocks hrest (norm_nonneg _) (by positivity)).trans_eq (by ring)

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
  · simpa [IsPrimitiveRoot.one_right_iff.1 hζ, Complex.norm_qPochhammer_ofReal] using
      le_abs_self (qPochhammer x x n)
  · have h : ζ * (x : ℂ) = ((-x : ℝ) : ℂ) := by simp [hζ.eq_neg_one_of_two_right]
    rw [h, Complex.norm_qPochhammer_ofReal, show 2 ^ 2 = 4 by norm_num]
    exact (qPochhammer_pow_four_le hx₀ hx₁ n).trans (le_abs_self _)

end TauCeti
