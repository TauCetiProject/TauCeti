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

/-!
# A lower bound for finite Euler products near a root of unity

Let `ζ` be a primitive `m`-th root of unity and let `x` be a real number in `[0, 1]`. The finite
Euler product `(ζ x; ζ x)_n = ∏_{j = 1}^n (1 - ζ ^ j x ^ j)` is small only through its factors with
`m ∣ j`. The main result compares it with a real product over blocks of length `m`:

`exp(-m²) / m ^ m * (x ^ m²; x ^ m²)_{⌊n / m⌋} ≤ ‖(ζ x; ζ x)_n‖`.

The constant depends only on `m`. The bound of `TauCeti.qPochhammer_le_norm_of_norm_le` has the
product `(x; x)_n` on the left side, which has about `m` times as many small factors.

For the proof, let `u = x ^ (m k)` and `v = u x ^ m`. In the block `m k < j ≤ m (k + 1)`, replace
each `x ^ j` by `v`. This gives the product `(ζ v; ζ)_m = 1 - v ^ m`. The norms of the factors
change by at most `exp(m (u - v))`, because a factor `1 - z y` with `z ^ m = 1`, `z ≠ 1` and
`y ≥ 0` has norm at least `1 / m`. The differences `u - v` of all blocks have a sum of at most `1`.

## Main results

* `TauCeti.inv_natCast_le_norm_one_sub_mul`: `1 / m ≤ ‖1 - z y‖` for an `m`-th root of unity
  `z ≠ 1` and `y ≥ 0`.
* `TauCeti.norm_one_sub_mul_le_mul_exp`: the comparison of two such factors.
* `TauCeti.exp_neg_div_mul_qPochhammer_le_norm`: the lower bound for finite Euler products.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, arXiv:1712.04887, §7.
-/

public section

open Finset

namespace TauCeti

variable {m : ℕ}

/-- An `m`-th root of unity `z ≠ 1` satisfies `1 / m ≤ ‖1 - z y‖` for every real `y ≥ 0`. -/
theorem inv_natCast_le_norm_one_sub_mul {z : ℂ} (hz : z ^ m = 1) (hz₁ : z ≠ 1) {y : ℝ}
    (hy : 0 ≤ y) : (m : ℝ)⁻¹ ≤ ‖1 - z * y‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hm
  have hgeom : ∑ k ∈ range m, z ^ k = 0 := by
    have h := geom_sum_mul z m
    rw [hz, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hz₁)
  have hpow (k : ℕ) : ‖1 - z ^ k‖ ≤ k * ‖1 - z‖ := by
    rw [← mul_neg_geom_sum z k, norm_mul, mul_comm]
    gcongr
    exact (norm_sum_le _ _).trans (by simp [hnorm])
  have hgauss (n : ℕ) : (∑ k ∈ range n, (k : ℝ)) * 2 = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih]
      push_cast
      ring
  -- The sum of all `1 - z ^ k` with `k < m` is `m`, so `1 - z` is not small.
  have hsum : (m : ℝ) ≤ (∑ k ∈ range m, (k : ℝ)) * ‖1 - z‖ := by
    calc (m : ℝ) = ‖∑ k ∈ range m, (1 - z ^ k)‖ := by simp [sum_sub_distrib, hgeom]
      _ ≤ ∑ k ∈ range m, (k : ℝ) * ‖1 - z‖ := norm_sum_le_of_le _ fun k _ ↦ hpow k
      _ = (∑ k ∈ range m, (k : ℝ)) * ‖1 - z‖ := (sum_mul _ _ _).symm
  have hone : 2 ≤ (m : ℝ) * ‖1 - z‖ := by
    have h : (m : ℝ) * 2 ≤ m * ((m - 1) * ‖1 - z‖) := by
      calc (m : ℝ) * 2 ≤ (∑ k ∈ range m, (k : ℝ)) * ‖1 - z‖ * 2 := by gcongr
        _ = (∑ k ∈ range m, (k : ℝ)) * 2 * ‖1 - z‖ := by ring
        _ = m * ((m - 1) * ‖1 - z‖) := by rw [hgauss, mul_assoc]
    linarith [le_of_mul_le_mul_left h hm', norm_nonneg (1 - z)]
  have hreal : |1 - y| ≤ ‖1 - z * y‖ := by
    simpa [hnorm, abs_of_nonneg hy] using abs_norm_sub_norm_le (1 : ℂ) (z * y)
  have htwo : ‖1 - z‖ ≤ 2 * ‖1 - z * y‖ := by
    calc ‖1 - z‖ = ‖(1 - z * y) - z * ((1 - y : ℝ) : ℂ)‖ := by
          congr 1
          push_cast
          ring
      _ ≤ ‖1 - z * y‖ + ‖z * ((1 - y : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖1 - z * y‖ + |1 - y| := by
          rw [norm_mul, hnorm, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * ‖1 - z * y‖ := by linarith
  rw [inv_le_iff_one_le_mul₀ hm']
  linarith [mul_le_mul_of_nonneg_left htwo hm'.le]

/-- Let `z ≠ 1` be an `m`-th root of unity and let `v ≤ y` be real numbers with `0 ≤ y`. Then the
norm of `1 - z v` is at most `exp(m (y - v))` times the norm of `1 - z y`. -/
theorem norm_one_sub_mul_le_mul_exp {z : ℂ} (hm : m ≠ 0) (hz : z ^ m = 1) (hz₁ : z ≠ 1) {v y : ℝ}
    (hy : 0 ≤ y) (hvy : v ≤ y) :
    ‖1 - z * v‖ ≤ ‖1 - z * y‖ * Real.exp (m * (y - v)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hone : 1 ≤ ‖1 - z * y‖ * m :=
    (inv_le_iff_one_le_mul₀ hm').1 (inv_natCast_le_norm_one_sub_mul hz hz₁ hy)
  calc ‖1 - z * v‖ = ‖(1 - z * y) + z * ((y - v : ℝ) : ℂ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ ‖1 - z * y‖ + 1 * (y - v) := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hz hm, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 hvy)]
    _ ≤ ‖1 - z * y‖ + ‖1 - z * y‖ * m * (y - v) := by
        gcongr
    _ = ‖1 - z * y‖ * (m * (y - v) + 1) := by ring
    _ ≤ ‖1 - z * y‖ * Real.exp (m * (y - v)) := by
        gcongr
        exact Real.add_one_le_exp _

section PrimitiveRoot

variable {ζ : ℂ} {x : ℝ}

/-- The lower bound for one block of `m` consecutive factors. -/
private theorem one_sub_pow_le_norm_qPochhammer_mul_exp (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) {u : ℝ} (hu₀ : 0 ≤ u) :
    1 - (u * x ^ m) ^ m ≤
      ‖qPochhammer (ζ * x * u) (ζ * x) m‖ * Real.exp (m ^ 2 * (u - u * x ^ m)) := by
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
    ring_nf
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
          refine (norm_one_sub_mul_le_mul_exp hm ?_
            (hζ.pow_ne_one_of_pos_of_lt i.succ_ne_zero h) (hv₀.trans hvy) hvy).trans ?_
          · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          · gcongr
    _ = ‖qPochhammer (ζ * x * u) (ζ * x) m‖ * Real.exp (m ^ 2 * (u - u * x ^ m)) := by
        rw [prod_mul_distrib, hexp, qPochhammer_def, norm_prod]
        congr 1
        refine prod_congr rfl fun i _ ↦ ?_
        congr 2
        push_cast
        ring

/-- The lower bound for a whole number of blocks. -/
private theorem qPochhammer_le_norm_qPochhammer_mul_exp (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (k : ℕ) :
    qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) k ≤
      ‖qPochhammer (ζ * x) (ζ * x) (m * k)‖ * Real.exp (m ^ 2 * (1 - x ^ (m * k))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu₀ : 0 ≤ x ^ (m * k) := pow_nonneg hx₀ _
    have hu₁ : x ^ (m * k) ≤ 1 := pow_le_one₀ hx₀ hx₁
    have hpow : (ζ * (x : ℂ)) ^ (m * k) = ((x ^ (m * k) : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul ζ, hζ.pow_eq_one, one_pow, one_mul, Complex.ofReal_pow]
    have hlast : 1 - x ^ m ^ 2 * (x ^ m ^ 2) ^ k = 1 - (x ^ (m * k) * x ^ m) ^ m := by ring
    have hblock := one_sub_pow_le_norm_qPochhammer_mul_exp hζ hm hx₀ hx₁ hu₀
    have hnonneg : 0 ≤ 1 - (x ^ (m * k) * x ^ m) ^ m :=
      sub_nonneg.2 (pow_le_one₀ (by positivity)
        ((mul_le_of_le_one_right hu₀ (pow_le_one₀ hx₀ hx₁)).trans hu₁))
    rw [qPochhammer_succ, hlast, mul_add_one, qPochhammer_add, hpow, norm_mul]
    refine (mul_le_mul ih hblock hnonneg (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    ring_nf

/-- **The block lower bound for finite Euler products.** Let `ζ` be a primitive `m`-th root of unity
and `x ∈ [0, 1]`. Then `(ζ x; ζ x)_n` is bounded below by `(x ^ m²; x ^ m²)_{⌊n / m⌋}`, up to the
constant `exp(-m²) / m ^ m`, which depends only on `m`. -/
theorem exp_neg_div_mul_qPochhammer_le_norm (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    Real.exp (-m ^ 2) / m ^ m * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) ≤
      ‖qPochhammer (ζ * x) (ζ * x) n‖ := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hm)
  have hr : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm)
  have hu₀ : 0 ≤ x ^ (m * (n / m)) := pow_nonneg hx₀ _
  have hpow : (ζ * (x : ℂ)) ^ (m * (n / m)) = ((x ^ (m * (n / m)) : ℝ) : ℂ) := by
    rw [mul_pow, pow_mul ζ, hζ.pow_eq_one, one_pow, one_mul, Complex.ofReal_pow]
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
          rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        refine (inv_natCast_le_norm_one_sub_mul hroot (hζ.pow_ne_one_of_pos_of_lt i.succ_ne_zero
          ((Nat.succ_le_of_lt (mem_range.1 hi)).trans_lt hr)) hy₀).trans_eq ?_
        congr 2
        push_cast
        ring
  have hblocks : Real.exp (-m ^ 2) * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) ≤
      ‖qPochhammer (ζ * x) (ζ * x) (m * (n / m))‖ := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    refine (qPochhammer_le_norm_qPochhammer_mul_exp hζ hm hx₀ hx₁ (n / m)).trans ?_
    gcongr
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ hu₀)
  calc Real.exp (-m ^ 2) / m ^ m * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m)
      = Real.exp (-m ^ 2) * qPochhammer (x ^ m ^ 2) (x ^ m ^ 2) (n / m) * ((m : ℝ) ^ m)⁻¹ := by
        rw [div_eq_mul_inv, mul_right_comm]
    _ ≤ ‖qPochhammer (ζ * x) (ζ * x) (m * (n / m))‖ *
        ‖qPochhammer (ζ * x * ((x ^ (m * (n / m)) : ℝ) : ℂ)) (ζ * x) (n % m)‖ := by
        gcongr
    _ = ‖qPochhammer (ζ * x) (ζ * x) n‖ := by
        rw [← norm_mul, ← hpow, ← qPochhammer_add, Nat.div_add_mod]

end PrimitiveRoot

end TauCeti
