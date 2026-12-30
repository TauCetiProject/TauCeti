/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import TauCeti.Algebra.Group.Action.SemiconjBy
import TauCeti.LinearAlgebra.End.LocallyNilpotent.SMul
import Mathlib.Tactic.Ring

/-!
# Twisted commutator strings in quantum divided powers

For `z w` in an algebra `A` over a field `K`, `q : K` and `a : ℤ`, the string
`qCommString q a z w r = ∑_{t ≤ r} (-1)^t q^(t(a + r - 1)) z^(r-t) w z^(t)` (in `q`-divided powers
of `z`) satisfies `s₀ = w` and the raising identity `z sᵣ - q^(a + 2r) sᵣ z = [r + 1]_q sᵣ₊₁`
(`mul_qCommString_sub`, for `[r + 1]_q! ≠ 0`). So when `[r]_q! ≠ 0` it is `[r]_q!⁻¹` times the
`r`-fold twisted commutator of `z` with `w`, the `s`-th one taken with twist `q^(a + 2s)`. In a
quantized enveloping algebra, with `z = Eᵢ`, `w = Eⱼ` and `a = aᵢⱼ`, the string of length
`1 - aᵢⱼ` is the quantum Serre element up to sign, and the string of length `-aᵢⱼ` is the value
of Lusztig's braid operator `Tᵢ` on `Eⱼ`.

## Main definitions and results

* `TauCeti.qCommString`: the string.
* `TauCeti.mul_qCommString_sub`: `z sᵣ - q^(a + 2r) sᵣ z = [r + 1]_q sᵣ₊₁` for `[r + 1]_q! ≠ 0`,
  and `TauCeti.qCommString_succ`, the same identity solved for `sᵣ₊₁`.
* `TauCeti.mul_qCommString_of_mul_eq_smul_mul`: if `x z = c z x` and `x w = d w x`, then
  `x sᵣ = cʳ d sᵣ x`.
* `TauCeti.mul_quantumDividedPower_eq_sum_qCommString`: for `[m]_q! ≠ 0`,
  `w z^(m) = ∑_{r ≤ m} (-1)^r q^(-m a - r(m - 1)) z^(m - r) sᵣ`, which moves a divided power to the
  left across `w`.
* `TauCeti.qCommString_mul`: the twisted Leibniz rule for the term of length `r` of the string of a
  product, for `[r]_q! ≠ 0`.
* `TauCeti.qCommString_mul_eq_zero`, `TauCeti.qCommString_pow_eq_zero`,
  `TauCeti.qCommString_quantumDividedPower_eq_zero`: if the string of `w` vanishes at length
  `m + 1`, those of `w ^ n` and of the divided power `w^(n)` vanish at every length `r > n m` with
  `[r]_q! ≠ 0`, and similarly for a product.
* `TauCeti.qCommString_quantumDividedPower`: if `[n m]_q! ≠ 0` and the string of `w` in weight `-n`
  is `0` at length `n + 1` and `s` at length `n`, then that of `w^(m)` in weight `-(n m)` is `s^(m)`
  at length `n m`.
* `TauCeti.commutator_twistedComm_left`, `TauCeti.commutator_twistedComm_right`: twisted
  Leibniz rules for commutators with a twisted commutator.
* `TauCeti.unop_qCommString_op_eq_smul`: read backwards, a string in the parameter `q ≠ 0` is a
  multiple of the string in the parameter `q⁻¹`.
* `TauCeti.neg_one_pow_mul_zpow_neg_mul_neg_pow`: `(-1)ⁿ u⁻ⁿ (-u)ⁿ = 1` for `u ≠ 0`. With
  `u = q` this cancels the factor in `TauCeti.unop_qCommString_op_eq_smul` when it is `(-1)ⁿ q⁻ⁿ`.
* `TauCeti.quantumDividedPower_mul_eq_sum_qCommString`: `z^(c) w` as a sum of the products
  `sₜ z^(c-t)`, for `[c]_q! ≠ 0`.
* `TauCeti.qCommString_qCommString`: for `[t + r]_q! ≠ 0`, the term of length `r` of the string of
  `sₜ`, in weight `a + 2t`, is `[t + r choose r]_q sₜ₊ᵣ`. With it,
  `TauCeti.quantumDividedPower_mul_qCommString_eq_sum` writes `z^(c) sₜ` as a sum of multiples of
  the products `sₜ₊ᵣ z^(c-r)`, for `[t + c]_q! ≠ 0`.
* `TauCeti.qCommString_mem_graded`: the degree of `sᵣ` in a graded algebra, for homogeneous `z`
  and `w`.
* `TauCeti.exists_pow_smul_smul_eq_zero_of_qCommString_eq_zero`: for `A` acting on `M`, if
  `qCommString q a z w N = 0` and `[N]_q! ≠ 0`, then `w` maps vectors killed by a power of `z` to
  vectors killed by a power of `z`. In a quantized enveloping algebra, the quantum Serre relation
  for `i ≠ j` gives such a string: with parameter `qᵢ = q^dᵢ`, `a = aᵢⱼ`, `z = Fᵢ`, `w = Fⱼ` and
  `N = 1 - aᵢⱼ`, it vanishes when `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` (`qCommString_serreLength`,
  `serreF_eq_zero`).

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5 (the braid operators on integrable modules) and Chapter 37 (the braid automorphisms,
  whose values on the generators and their divided powers are such strings).
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Finset

namespace TauCeti

section QCommString

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The string `∑_{t ≤ r} (-1)^t q^(t(a + r - 1)) z^(r - t) w z^(t)` in `q`-divided powers of `z`.
When `[r]_q! ≠ 0` it is `[r]_q!⁻¹` times the `r`-fold twisted commutator of `z` with `w`, where
the `s`-th commutator is taken with twist `q^(a + 2s)` (`mul_qCommString_sub`). -/
noncomputable def qCommString (q : K) (a : ℤ) (z w : A) (r : ℕ) : A :=
  ∑ t ∈ range (r + 1), ((-1 : K) ^ t * q ^ ((t : ℤ) * (a + r - 1))) •
    (quantumDividedPower q z (r - t) * w * quantumDividedPower q z t)

theorem qCommString_def (q : K) (a : ℤ) (z w : A) (r : ℕ) :
    qCommString q a z w r = ∑ t ∈ range (r + 1), ((-1 : K) ^ t * q ^ ((t : ℤ) * (a + r - 1))) •
      (quantumDividedPower q z (r - t) * w * quantumDividedPower q z t) := (rfl)

@[simp] theorem qCommString_zero (q : K) (a : ℤ) (z w : A) : qCommString q a z w 0 = w := by
  simp [qCommString_def]

/-- The coefficient identity behind `mul_qCommString_sub`. -/
private theorem qCommString_coeff {q : K} (hq : q ≠ 0) (a : ℤ) (r t : ℕ) (ht : t ≤ r) :
    (-1 : K) ^ (t + 1) * q ^ (((t + 1 : ℕ) : ℤ) * (a + r - 1)) * quantumInteger q ((r - t : ℕ) : ℤ)
      - q ^ (a + 2 * r) * ((-1 : K) ^ t * q ^ ((t : ℤ) * (a + r - 1)) *
          quantumInteger q ((t : ℤ) + 1)) =
      quantumInteger q ((r : ℤ) + 1) *
        ((-1 : K) ^ (t + 1) * q ^ (((t + 1 : ℕ) : ℤ) * (a + ((r + 1 : ℕ) : ℤ) - 1))) := by
  have h := quantumInteger_add q ((r - t : ℕ) : ℤ) ((t : ℤ) + 1)
  have hrt : ((r - t : ℕ) : ℤ) + ((t : ℤ) + 1) = (r : ℤ) + 1 := by omega
  rw [hrt] at h
  have e1 : q ^ (((t + 1 : ℕ) : ℤ) * (a + ((r + 1 : ℕ) : ℤ) - 1)) * q ^ ((r - t : ℕ) : ℤ) =
      q ^ (a + 2 * r) * q ^ ((t : ℤ) * (a + r - 1)) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast [Nat.cast_sub ht]; ring
  have e2 : q ^ (((t + 1 : ℕ) : ℤ) * (a + ((r + 1 : ℕ) : ℤ) - 1)) * q ^ (-((t : ℤ) + 1)) =
      q ^ (((t + 1 : ℕ) : ℤ) * (a + r - 1)) := by
    rw [← zpow_add₀ hq]; congr 1; push_cast; ring
  rw [h, pow_succ]
  linear_combination (-1 : K) ^ t * quantumInteger q ((t : ℤ) + 1) * e1 +
    (-1 : K) ^ t * quantumInteger q ((r - t : ℕ) : ℤ) * e2

/-- Raising a `q`-commutator string: `z s_r - q^(a + 2r) s_r z = [r + 1]_q s_(r+1)`. -/
theorem mul_qCommString_sub {q : K} {a : ℤ} (z w : A) {r : ℕ}
    (hr : quantumFactorial q (r + 1) ≠ 0) :
    z * qCommString q a z w r - q ^ (a + 2 * r) • (qCommString q a z w r * z) =
      quantumInteger q ((r : ℤ) + 1) • qCommString q a z w (r + 1) := by
  have hq : q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero r) hr
  let c : ℕ → ℕ → K := fun r t => (-1 : K) ^ t * q ^ ((t : ℤ) * (a + r - 1))
  let X : ℕ → ℕ → A := fun u t => quantumDividedPower q z u * w * quantumDividedPower q z t
  have hfac : ∀ m ≤ r + 1, quantumFactorial q m ≠ 0 := fun m hm =>
    quantumFactorial_ne_zero_of_le hm hr
  have hL : z * qCommString q a z w r = ∑ t ∈ range (r + 2),
      (c r t * quantumInteger q ((r + 1 - t : ℕ) : ℤ)) • X (r + 1 - t) t := by
    rw [qCommString_def, mul_sum, sum_range_succ _ (r + 1)]
    simp only [Nat.sub_self, Nat.cast_zero, quantumInteger_zero, mul_zero, zero_smul, add_zero]
    refine sum_congr rfl fun t ht => ?_
    have ht : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_quantumDividedPower_self z
      (hfac _ (by omega)), smul_mul_assoc, smul_mul_assoc, smul_smul, mul_comm,
      show r - t + 1 = r + 1 - t by omega]
    simp only [c, X]
    push_cast [Nat.cast_sub ht, Nat.cast_sub (by omega : t ≤ r + 1)]
    ring_nf
  have hR : qCommString q a z w r * z = ∑ t ∈ range (r + 2),
      (c r (t - 1) * quantumInteger q (t : ℤ)) • X (r + 1 - t) t := by
    rw [qCommString_def, sum_mul, sum_range_succ' _ (r + 1)]
    simp only [Nat.cast_zero, quantumInteger_zero, mul_zero, zero_smul, add_zero]
    refine sum_congr rfl fun t ht => ?_
    have ht : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [smul_mul_assoc, mul_assoc, quantumDividedPower_mul_self z (hfac _ (by omega)),
      mul_smul_comm, smul_smul]
    simp only [c, X, show r + 1 - (t + 1) = r - t by omega, Nat.add_sub_cancel, mul_assoc]
    push_cast; ring_nf
  rw [hL, hR, smul_sum, ← sum_sub_distrib, qCommString_def, smul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [smul_smul, smul_smul, ← sub_smul]
  congr 1
  rcases t with _ | t
  · simp [c]
  · have ht : t ≤ r := by have := mem_range.mp ht; omega
    simp only [c, Nat.add_sub_cancel, show r + 1 - (t + 1) = r - t by omega]
    have h := qCommString_coeff hq a r t ht
    push_cast at h ⊢
    linear_combination h

/-- If `x` moves past `z` with factor `c` and past `w` with factor `d`, then it moves past the term
`s_r` of the string of `w` under `z` with factor `c^r d`. -/
theorem mul_qCommString_of_mul_eq_smul_mul (q : K) (a : ℤ) {c d : K} {x z w : A}
    (hz : x * z = c • (z * x)) (hw : x * w = d • (w * x)) (r : ℕ) :
    x * qCommString q a z w r = (c ^ r * d) • (qCommString q a z w r * x) := by
  rw [qCommString_def, mul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hc : c ^ (r - t) * d * c ^ t = c ^ r * d := by
    rw [mul_right_comm, pow_sub_mul_pow c (Nat.lt_succ_iff.mp (mem_range.mp ht))]
  rw [mul_smul_comm, smul_mul_assoc, smul_comm (c ^ r * d), ← hc,
    mul_mul_eq_smul_of_mul_eq_smul_right (mul_mul_eq_smul_of_mul_eq_smul_right
      (mul_quantumDividedPower_of_mul_eq_smul_mul q hz (r - t)) hw)
      (mul_quantumDividedPower_of_mul_eq_smul_mul q hz t)]

/-- The raising identity `mul_qCommString_sub`, solved for the longer string. -/
theorem qCommString_succ {q : K} {a : ℤ} (z w : A) {r : ℕ}
    (hr : quantumFactorial q (r + 1) ≠ 0) :
    qCommString q a z w (r + 1) = (quantumInteger q ((r : ℤ) + 1))⁻¹ •
      (z * qCommString q a z w r - q ^ (a + 2 * r) • (qCommString q a z w r * z)) := by
  rw [mul_qCommString_sub z w hr,
    inv_smul_smul₀ (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr)]

/-- `[m + 1] = q⁻ʳ [m + 1 - r] + q^(m + 1 - r) [r]`, multiplied by the coefficient of the
expansion of `w z^(m + 1)`. -/
private theorem stringCoeff_succ {q : K} (hq : q ≠ 0) (a : ℤ) (m r : ℕ) :
    quantumInteger q ((m : ℤ) + 1) * ((-1) ^ r * q ^ (-((m + 1 : ℕ) * a) - r * ((m + 1 : ℕ) - 1))) =
      (-1) ^ r * q ^ (-(m * a) - r * (m - 1)) * q ^ (-(a + 2 * r)) *
          quantumInteger q ((m : ℤ) + 1 - r) +
        (-1) ^ r * q ^ (-(m * a) - (r - 1) * (m - 1)) * q ^ (-(a + 2 * (r - 1))) *
          quantumInteger q r := by
  have h := quantumInteger_add q ((m : ℤ) + 1 - r) r
  rw [sub_add_cancel] at h
  rw [h]
  have h1 : q ^ (-(r : ℤ)) * q ^ (-(((m + 1 : ℕ) : ℤ) * a) - r * ((m + 1 : ℕ) - 1)) =
      q ^ (-(m * a) - r * (m - 1)) * q ^ (-(a + 2 * r)) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    push_cast
    ring
  have h2 : q ^ ((m : ℤ) + 1 - r) * q ^ (-(((m + 1 : ℕ) : ℤ) * a) - r * ((m + 1 : ℕ) - 1)) =
      q ^ (-(m * a) - (r - 1) * (m - 1)) * q ^ (-(a + 2 * (r - 1))) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    push_cast
    ring
  linear_combination (-1) ^ r * quantumInteger q ((m : ℤ) + 1 - r) * h1 +
    (-1) ^ r * quantumInteger q r * h2

/-- **Moving a divided power to the left**: if `[m]_q! ≠ 0`, then `w z^(m)` is the combination
`∑_{r ≤ m} (-1)^r q^(-m a - r(m - 1)) z^(m - r) sᵣ` of the strings `sᵣ = qCommString q a z w r`,
where `sᵣ` is `[r]_q!⁻¹` times the `r`-fold twisted commutator of `z` with `w`. -/
theorem mul_quantumDividedPower_eq_sum_qCommString {q : K} (a : ℤ) (z w : A) {m : ℕ}
    (hm : quantumFactorial q m ≠ 0) :
    w * quantumDividedPower q z m = ∑ r ∈ range (m + 1),
      ((-1) ^ r * q ^ (-(m * a) - r * (m - 1)) : K) •
        (quantumDividedPower q z (m - r) * qCommString q a z w r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hq := ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero m) hm
    have hm0 := quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hm
    have hterm : ∀ r ∈ range (m + 1), quantumDividedPower q z (m - r) * qCommString q a z w r * z =
        q ^ (-(a + 2 * r)) • (quantumInteger q ((m : ℤ) + 1 - r) •
          (quantumDividedPower q z (m + 1 - r) * qCommString q a z w r) -
            quantumInteger q ((r : ℤ) + 1) •
              (quantumDividedPower q z (m - r) * qCommString q a z w (r + 1))) := fun r hr => by
      have hr' : r ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hr)
      have hC := mul_qCommString_sub (a := a) z w
        (quantumFactorial_ne_zero_of_le (Nat.succ_le_succ hr') hm)
      have hz := quantumDividedPower_mul_self z
        (quantumFactorial_ne_zero_of_le (show m - r + 1 ≤ m + 1 by omega) hm)
      rw [Nat.cast_sub hr', sub_add_eq_add_sub, ← Nat.sub_add_comm hr'] at hz
      have hcomm : quantumInteger q ((m : ℤ) + 1 - r) •
            (quantumDividedPower q z (m + 1 - r) * qCommString q a z w r) -
          quantumInteger q ((r : ℤ) + 1) •
            (quantumDividedPower q z (m - r) * qCommString q a z w (r + 1)) =
          q ^ (a + 2 * r) • (quantumDividedPower q z (m - r) * qCommString q a z w r * z) := by
        rw [← smul_mul_assoc, ← hz, ← mul_smul_comm, ← hC, mul_sub, mul_smul_comm]
        simp only [mul_assoc, sub_sub_cancel]
      rw [hcomm, smul_smul, zpow_neg_mul_zpow_self _ hq, one_smul]
    apply smul_right_injective A hm0
    simp only
    rw [← mul_smul_comm, ← quantumDividedPower_mul_self z hm, ← mul_assoc,
      ih (quantumFactorial_ne_zero_of_le (Nat.le_succ m) hm), sum_mul, smul_sum]
    simp only [smul_smul, stringCoeff_succ hq, add_smul, sum_add_distrib]
    rw [sum_range_succ _ (m + 1), sum_range_succ' _ (m + 1)]
    simp only [Nat.cast_add, Nat.cast_one, sub_self, quantumInteger_zero, mul_zero, zero_smul,
      add_zero, Nat.cast_zero, add_sub_cancel_right, Nat.add_sub_add_right, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [smul_mul_assoc, hterm r hr]
    simp only [smul_sub, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2 <;> ring

/-- A `q`-commutator string vanishes from its first zero on, as long as the quantum factorials do
not vanish: if `s_r = 0`, `r ≤ m` and `[m]_q! ≠ 0`, then `s_m = 0`. -/
theorem qCommString_eq_zero_of_le {q : K} {a : ℤ} {z w : A} {r m : ℕ} (hrm : r ≤ m)
    (hm : quantumFactorial q m ≠ 0) (h : qCommString q a z w r = 0) :
    qCommString q a z w m = 0 := by
  induction m, hrm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    have hs := mul_qCommString_sub (a := a) z w hm
    rw [ih (quantumFactorial_ne_zero_of_le m.le_succ hm), mul_zero, zero_mul, smul_zero, sub_zero,
      ← Nat.cast_succ] at hs
    exact (smul_eq_zero.mp hs.symm).resolve_left
      (quantumInteger_ne_zero_of_quantumFactorial_ne_zero hm (by simp) le_rfl)

/-- The twisted commutator of `z` with a product of two string terms. -/
private theorem qCommString_mul_step {q : K} (a b : ℤ) (z w w' : A) {k l : ℕ}
    (hk : quantumFactorial q (k + 1) ≠ 0) (hl : quantumFactorial q (l + 1) ≠ 0) :
    z * (qCommString q a z w k * qCommString q b z w' l) -
        q ^ (a + b + 2 * ((k + l : ℕ) : ℤ)) • (qCommString q a z w k * qCommString q b z w' l * z) =
      quantumInteger q ((k : ℤ) + 1) • (qCommString q a z w (k + 1) * qCommString q b z w' l) +
        (q ^ (a + 2 * k) * quantumInteger q ((l : ℤ) + 1)) •
          (qCommString q a z w k * qCommString q b z w' (l + 1)) := by
  have hq : q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero k.succ_ne_zero hk
  rw [mul_smul, ← smul_mul_assoc (quantumInteger _ _), ← mul_qCommString_sub _ _ hk,
    ← mul_smul_comm (quantumInteger _ _), ← mul_qCommString_sub _ _ hl,
    show a + b + 2 * ((k + l : ℕ) : ℤ) = (a + 2 * k) + (b + 2 * l) by push_cast; ring,
    zpow_add₀ hq]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
  abel

/-- The twisted commutator of `z` with one summand of the twisted Leibniz rule, as the sum of two
terms of the rule for the next length. -/
private theorem qCommString_mul_term {q : K} (a b : ℤ) (z w w' : A) {k l : ℕ}
    (hr : quantumFactorial q (k + l + 1) ≠ 0) :
    z * q ^ ((l : ℤ) * (a + k)) • (qCommString q a z w k * qCommString q b z w' l) -
        q ^ (a + b + 2 * ((k + l : ℕ) : ℤ)) •
          (q ^ ((l : ℤ) * (a + k)) • (qCommString q a z w k * qCommString q b z w' l) * z) =
      (q ^ ((l : ℤ) * (a + (k + 1 : ℕ) - 1)) * quantumInteger q ((k + 1 : ℕ) : ℤ)) •
          (qCommString q a z w (k + 1) * qCommString q b z w' l) +
        (q ^ (((l + 1 : ℕ) : ℤ) * (a + k) + k) * quantumInteger q ((l + 1 : ℕ) : ℤ)) •
          (qCommString q a z w k * qCommString q b z w' (l + 1)) := by
  have hq : q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero (k + l).succ_ne_zero hr
  have h := qCommString_mul_step a b z w w'
    (quantumFactorial_ne_zero_of_le (by omega : k + 1 ≤ k + l + 1) hr)
    (quantumFactorial_ne_zero_of_le (by omega : l + 1 ≤ k + l + 1) hr)
  have hk : a + ((k + 1 : ℕ) : ℤ) - 1 = a + k := by push_cast; ring
  have hl : q ^ ((l : ℤ) * (a + k)) * q ^ (a + 2 * (k : ℤ)) =
      q ^ (((l + 1 : ℕ) : ℤ) * (a + k) + k) := by
    rw [← zpow_add₀ hq]
    congr 1
    push_cast
    ring
  -- factor out the common scalar and apply the step
  rw [mul_smul_comm, smul_mul_assoc, smul_comm _ (q ^ ((l : ℤ) * (a + k))), ← smul_sub, h]
  -- compare the coefficients
  rw [hk, ← hl]
  simp only [smul_add, smul_smul, mul_assoc, Nat.cast_succ]

/-- The coefficient identity behind `qCommString_mul`, from
`[k + l]_q = q^(-l) [k]_q + q^k [l]_q`. -/
private theorem qCommString_mul_coeff {q : K} (hq : q ≠ 0) (a : ℤ) (y : A) {r : ℕ} {x : ℕ × ℕ}
    (hx : x.1 + x.2 = r + 1) :
    quantumInteger q ((r : ℤ) + 1) • q ^ ((x.2 : ℤ) * (a + x.1)) • y =
      (q ^ ((x.2 : ℤ) * (a + x.1 - 1)) * quantumInteger q (x.1 : ℤ)) • y +
        (q ^ ((x.2 : ℤ) * (a + x.1) + x.1) * quantumInteger q (x.2 : ℤ)) • y := by
  have hx : (r : ℤ) + 1 = x.1 + x.2 := by exact_mod_cast hx.symm
  rw [smul_smul, ← add_smul, hx, quantumInteger_add, zpow_add₀ hq,
    show (x.2 : ℤ) * (a + x.1 - 1) = x.2 * (a + x.1) + -x.2 by ring, zpow_add₀ hq]
  congr 1
  ring

/-- **The twisted Leibniz rule for `q`-commutator strings**: when `[r]_q! ≠ 0`, the string of a
product is `s_r^(a+b)(w w') = ∑_(k + l = r) q^(l(a + k)) s_k^a(w) s_l^b(w')`. -/
theorem qCommString_mul {q : K} (a b : ℤ) (z w w' : A) {r : ℕ} (hr : quantumFactorial q r ≠ 0) :
    qCommString q (a + b) z (w * w') r = ∑ x ∈ antidiagonal r,
      q ^ ((x.2 : ℤ) * (a + x.1)) • (qCommString q a z w x.1 * qCommString q b z w' x.2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hq : q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero r.succ_ne_zero hr
    have hr1 : quantumInteger q ((r : ℤ) + 1) ≠ 0 :=
      quantumInteger_ne_zero_of_quantumFactorial_ne_zero hr (by simp) (by simp)
    let S := qCommString q a z w
    let S' := qCommString q b z w'
    let c : ℕ × ℕ → K := fun x => q ^ ((x.2 : ℤ) * (a + x.1))
    let f : ℕ × ℕ → A := fun x =>
      (q ^ ((x.2 : ℤ) * (a + x.1 - 1)) * quantumInteger q (x.1 : ℤ)) • (S x.1 * S' x.2)
    let g : ℕ × ℕ → A := fun x =>
      (q ^ ((x.2 : ℤ) * (a + x.1) + x.1) * quantumInteger q (x.2 : ℤ)) • (S x.1 * S' x.2)
    -- the right-hand side for `r + 1`, split and reindexed over `antidiagonal r`
    have hsum : ∑ x ∈ antidiagonal (r + 1), quantumInteger q ((r : ℤ) + 1) • c x • (S x.1 * S' x.2)
        = ∑ x ∈ antidiagonal r, (f (x.1 + 1, x.2) + g (x.1, x.2 + 1)) := by
      have hf : ∑ x ∈ antidiagonal (r + 1), f x = ∑ x ∈ antidiagonal r, f (x.1 + 1, x.2) := by
        simp [Nat.sum_antidiagonal_succ, f]
      have hg : ∑ x ∈ antidiagonal (r + 1), g x = ∑ x ∈ antidiagonal r, g (x.1, x.2 + 1) := by
        simp [Nat.sum_antidiagonal_succ', g]
      rw [sum_add_distrib, ← hf, ← hg, ← sum_add_distrib]
      exact sum_congr rfl fun x hx => qCommString_mul_coeff hq a _ (mem_antidiagonal.mp hx)
    have hterm (x : ℕ × ℕ) (hx : x ∈ antidiagonal r) :
        z * c x • (S x.1 * S' x.2) - q ^ (a + b + 2 * (r : ℤ)) • (c x • (S x.1 * S' x.2) * z) =
          f (x.1 + 1, x.2) + g (x.1, x.2 + 1) := by
      obtain rfl : x.1 + x.2 = r := mem_antidiagonal.mp hx
      exact qCommString_mul_term a b z w w' hr
    refine smul_right_injective A hr1 ?_
    calc quantumInteger q ((r : ℤ) + 1) • qCommString q (a + b) z (w * w') (r + 1)
        = z * qCommString q (a + b) z (w * w') r -
            q ^ (a + b + 2 * (r : ℤ)) • (qCommString q (a + b) z (w * w') r * z) :=
          (mul_qCommString_sub _ _ hr).symm
      _ = ∑ x ∈ antidiagonal r, (f (x.1 + 1, x.2) + g (x.1, x.2 + 1)) := by
          rw [ih (quantumFactorial_ne_zero_of_le r.le_succ hr), mul_sum, sum_mul, smul_sum,
            ← sum_sub_distrib]
          exact sum_congr rfl hterm
      _ = _ := by rw [← hsum, ← smul_sum]

/-- If the string of `w` vanishes at length `m + 1` and that of `w'` at length `n + 1`, then the
string of `w * w'` vanishes at every length `r > m + n` with `[r]_q! ≠ 0`. -/
theorem qCommString_mul_eq_zero {q : K} {a b : ℤ} {z w w' : A} {m n r : ℕ}
    (hw : qCommString q a z w (m + 1) = 0) (hw' : qCommString q b z w' (n + 1) = 0)
    (hr : quantumFactorial q r ≠ 0) (hmn : m + n < r) :
    qCommString q (a + b) z (w * w') r = 0 := by
  rw [qCommString_mul a b z w w' hr]
  refine sum_eq_zero fun p hp => ?_
  have hp' := mem_antidiagonal.1 hp
  obtain h | h : m + 1 ≤ p.1 ∨ n + 1 ≤ p.2 := by omega
  · rw [qCommString_eq_zero_of_le h (quantumFactorial_ne_zero_of_le (by omega) hr) hw, zero_mul,
      smul_zero]
  · rw [qCommString_eq_zero_of_le h (quantumFactorial_ne_zero_of_le (by omega) hr) hw', mul_zero,
      smul_zero]

/-- If the string of `w` vanishes at length `m + 1`, then the string of `w ^ n` vanishes at every
length `r > n * m` with `[r]_q! ≠ 0`. -/
theorem qCommString_pow_eq_zero {q : K} {a : ℤ} {z w : A} {m : ℕ}
    (hw : qCommString q a z w (m + 1) = 0) (n : ℕ) {r : ℕ} (hr : quantumFactorial q r ≠ 0)
    (hmn : n * m < r) : qCommString q (n * a) z (w ^ n) r = 0 := by
  induction n generalizing r with
  | zero =>
    refine qCommString_eq_zero_of_le (r := 1) (by omega) hr ?_
    simp [qCommString_def, sum_range_succ]
  | succ n ih =>
    rw [Nat.succ_mul] at hmn
    have hn : qCommString q (n * a) z (w ^ n) (n * m + 1) = 0 :=
      ih (quantumFactorial_ne_zero_of_le (by omega) hr) (by omega)
    have h := qCommString_mul_eq_zero hn hw hr hmn
    rwa [← pow_succ, show (n : ℤ) * a + a = ((n + 1 : ℕ) : ℤ) * a by push_cast; ring] at h

/-- Commutator of a twisted commutator `E x - c x E` with `F`: a twisted Leibniz rule,
`[E x - c x E, F] = [E, F] x - c x [E, F] + (E [x, F] - c [x, F] E)`. -/
theorem commutator_twistedComm_left (c : K) (E F x : A) :
    (E * x - c • (x * E)) * F - F * (E * x - c • (x * E)) =
      (E * F - F * E) * x - c • (x * (E * F - F * E)) +
        (E * (x * F - F * x) - c • ((x * F - F * x) * E)) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, mul_assoc]
  abel

/-- Commutator of `x` with a twisted commutator `F y - c y F`: a twisted Leibniz rule,
`[x, F y - c y F] = F [x, y] - c [x, y] F + ([x, F] y - c y [x, F])`. -/
theorem commutator_twistedComm_right (c : K) (x F y : A) :
    x * (F * y - c • (y * F)) - (F * y - c • (y * F)) * x =
      F * (x * y - y * x) - c • ((x * y - y * x) * F) +
        ((x * F - F * x) * y - c • (y * (x * F - F * x))) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, mul_assoc]
  abel

@[simp] theorem map_qCommString {B F : Type*} [Ring B] [Algebra K B] [FunLike F A B]
    [AlgHomClass F K A B] (φ : F) (q : K) (a : ℤ) (z w : A) (r : ℕ) :
    φ (qCommString q a z w r) = qCommString q a (φ z) (φ w) r := by
  simp [qCommString_def]

/-- Scaling `z` by `c` and `w` by `d` scales the string of length `r` by `c^r d`. -/
@[simp]
theorem qCommString_smul (q : K) (a : ℤ) (c d : K) (z w : A) (r : ℕ) :
    qCommString q a (c • z) (d • w) r = (c ^ r * d) • qCommString q a z w r := by
  rw [qCommString_def, qCommString_def, smul_sum]
  refine sum_congr rfl fun t ht => ?_
  have ht : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
  simp only [quantumDividedPower_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [← Nat.sub_add_cancel ht, pow_add, Nat.add_sub_cancel]
  ring

/-- If the string of `w` vanishes at length `m + 1`, then the string of the divided power `w^(n)`,
taken in any parameter `p`, vanishes at every length `r > n * m` with `[r]_q! ≠ 0`. -/
theorem qCommString_quantumDividedPower_eq_zero {q : K} (p : K) {a : ℤ} {z w : A} {m : ℕ}
    (hw : qCommString q a z w (m + 1) = 0) (n : ℕ) {r : ℕ} (hr : quantumFactorial q r ≠ 0)
    (hmn : n * m < r) : qCommString q (n * a) z (quantumDividedPower p w n) r = 0 := by
  have h := qCommString_smul q (n * a) 1 (quantumFactorial p n)⁻¹ z (w ^ n) r
  rwa [qCommString_pow_eq_zero hw n hr hmn, smul_zero, one_smul, ← quantumDividedPower_def] at h

/-- Let `[n m]_q! ≠ 0`. If the term of length `n + 1` of the string of `w` in weight `-n` is `0`,
then the term of length `n m` of the string of `w ^ m` in weight `-(n m)` is the `m`-th power of the
term of length `n` of the string of `w`. -/
private theorem qCommString_pow_aux {q : K} {n m : ℕ} {z w : A}
    (hq : quantumFactorial q (n * m) ≠ 0) (h : qCommString q (-n) z w (n + 1) = 0) :
    qCommString q (-(n * m : ℕ)) z (w ^ m) (n * m) = qCommString q (-n) z w n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (-(n * (m + 1) : ℕ) : ℤ) = -(n * m : ℕ) + -n := by push_cast; ring
    have hfac {r : ℕ} (hr : r ≤ n * (m + 1)) := quantumFactorial_ne_zero_of_le hr hq
    rw [pow_succ, e, qCommString_mul _ _ z _ w hq,
      sum_eq_single_of_mem (n * m, n) (by simp [mul_add_one]) fun x hx hne => ?_]
    · rw [ih (hfac (by rw [mul_add_one]; omega)), pow_succ]
      simp
    · have hx := mem_antidiagonal.mp hx
      obtain h1 | h1 : n * m < x.1 ∨ n < x.2 := by
        by_contra! hc
        rw [mul_add_one] at hx
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      · have h2 := qCommString_pow_eq_zero h m (hfac (by omega : x.1 ≤ _))
          (by rwa [mul_comm] at h1)
        rw [show (m : ℤ) * -n = -(n * m : ℕ) by push_cast; ring] at h2
        rw [h2, zero_mul, smul_zero]
      · rw [qCommString_eq_zero_of_le h1 (hfac (by omega)) h, mul_zero, smul_zero]

/-- Let `[n m]_q! ≠ 0`. If the term of length `n + 1` of the string of `w` in weight `-n` is `0`,
then the term of length `n m` of the string of `w^(m)` in weight `-(n m)` is the `m`-th divided
power of the term of length `n` of the string of `w`. The divided powers of `w` may be taken in any
parameter `p`. -/
theorem qCommString_quantumDividedPower {q : K} (p : K) {n m : ℕ} {z w : A}
    (hq : quantumFactorial q (n * m) ≠ 0) (h : qCommString q (-n) z w (n + 1) = 0) :
    qCommString q (-(n * m : ℕ)) z (quantumDividedPower p w m) (n * m) =
      quantumDividedPower p (qCommString q (-n) z w n) m := by
  rw [quantumDividedPower_def, quantumDividedPower_def, ← qCommString_pow_aux hq h]
  simpa using qCommString_smul q (-(n * m : ℕ)) 1 (quantumFactorial p m)⁻¹ z (w ^ m) (n * m)

/-- A subalgebra contains the `q`-commutator strings of its elements. -/
theorem _root_.Subalgebra.qCommString_mem (S : Subalgebra K A) {z w : A} (hz : z ∈ S) (hw : w ∈ S)
    (q : K) (a : ℤ) (r : ℕ) : qCommString q a z w r ∈ S := by
  rw [qCommString_def]
  exact S.sum_mem fun t _ => S.smul_mem (S.mul_mem (S.mul_mem
    (S.quantumDividedPower_mem hz _ _) hw) (S.quantumDividedPower_mem hz _ _)) _

/-- In a graded algebra, if `z` has degree `d` and `w` has degree `c`, then the term of length `r`
of the string of `w` under `z` has degree `c + r d`. -/
theorem qCommString_mem_graded {Γ S : Type*} [AddCommMonoid Γ] [SetLike S A]
    [AddSubmonoidClass S A] [SMulMemClass S K A] {𝒜 : Γ → S} [SetLike.GradedMonoid 𝒜] {c d : Γ}
    {z w : A} (hz : z ∈ 𝒜 d) (hw : w ∈ 𝒜 c) (q : K) (a : ℤ) (r : ℕ) :
    qCommString q a z w r ∈ 𝒜 (c + r • d) := by
  rw [qCommString_def]
  refine sum_mem fun t ht ↦ SMulMemClass.smul_mem _ ?_
  have ht : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (quantumDividedPower_mem_graded q hz (r - t)) hw) (quantumDividedPower_mem_graded q hz t)
  rwa [add_comm (_ • _), add_assoc, ← add_smul, Nat.sub_add_cancel ht] at h

/-- An element commuting with `z` and `w` commutes with every `q`-commutator string of `z` and
`w`. -/
theorem _root_.Commute.qCommString_right {x z w : A} (hz : Commute x z) (hw : Commute x w)
    (q : K) (a : ℤ) (r : ℕ) : Commute x (qCommString q a z w r) := by
  rw [qCommString_def]
  exact Commute.sum_right _ _ _ fun t _ => (((hz.symm.quantumDividedPower_left _ _).symm.mul_right
    hw).mul_right (hz.symm.quantumDividedPower_left _ _).symm).smul_right _

open MulOpposite in
/-- Reading a `q`-commutator string backwards: the string of `op z` and `op w` in `Aᵐᵒᵖ` is the sum
`∑_{t ≤ r} (-1)^t q^(t(a + r - 1)) z^(t) w z^(r - t)` in `A`. -/
theorem unop_qCommString_op (q : K) (a : ℤ) (z w : A) (r : ℕ) :
    unop (qCommString q a (op z) (op w) r) = ∑ t ∈ range (r + 1),
      ((-1 : K) ^ t * q ^ ((t : ℤ) * (a + r - 1))) •
        (quantumDividedPower q z t * w * quantumDividedPower q z (r - t)) := by
  simp [qCommString_def, ← op_quantumDividedPower, mul_assoc]

open MulOpposite in
/-- For `q ≠ 0`, reading a `q`-commutator string backwards gives, up to the factor
`(-1)^r q^(r(a + r - 1))`, the string in the parameter `q⁻¹`. -/
theorem unop_qCommString_op_eq_smul {q : K} (hq : q ≠ 0) (a : ℤ) (z w : A) (r : ℕ) :
    unop (qCommString q a (op z) (op w) r) =
      ((-1 : K) ^ r * q ^ ((r : ℤ) * (a + r - 1))) • qCommString q⁻¹ a z w r := by
  rw [unop_qCommString_op, qCommString_def, smul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun t ht => ?_
  have ht : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self ht, quantumDividedPower_inv, quantumDividedPower_inv,
    smul_smul]
  congr 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left, inv_zpow', pow_add, mul_mul_mul_comm, ← zpow_add₀ hq,
    show ((t + d : ℕ) : ℤ) * (a + (t + d : ℕ) - 1) + -((t : ℤ) * (a + (t + d : ℕ) - 1)) =
      d * (a + (t + d : ℕ) - 1) by push_cast; ring]
  rw [mul_right_comm ((-1 : K) ^ t), ← mul_pow]
  norm_num

/-- Two equal signs cancel, and two powers of `q⁻¹` combine to a power of `q`. -/
private theorem neg_one_pow_mul_inv_zpow_mul_self {q : K} (hq : q ≠ 0) (t : ℕ) {m n e : ℤ}
    (h : m + n = -e) : (-1) ^ t * q⁻¹ ^ m * ((-1) ^ t * q⁻¹ ^ n) = q ^ e := by
  have hsign : (-1 : K) ^ t * (-1) ^ t = 1 := by rw [← mul_pow]; norm_num
  have hpow : q⁻¹ ^ m * q⁻¹ ^ n = q ^ e := by
    rw [← zpow_add₀ (inv_ne_zero hq), h, inv_zpow', neg_neg]
  rw [mul_mul_mul_comm, hsign, hpow, one_mul]

open MulOpposite in
/-- Left multiplication by a divided power, in the terms of a `q`-commutator string: when
`[c]_q! ≠ 0`, `z^(c) w = ∑_t q^((c-t)(a+t)) s_t z^(c-t)`. This is
`mul_quantumDividedPower_eq_sum_qCommString` in `Aᵐᵒᵖ` for the parameter `q⁻¹`, read backwards. -/
theorem quantumDividedPower_mul_eq_sum_qCommString {q : K} (a : ℤ) (z w : A) {c : ℕ}
    (hc : quantumFactorial q c ≠ 0) :
    quantumDividedPower q z c * w = ∑ t ∈ range (c + 1),
      q ^ (((c - t : ℕ) : ℤ) * (a + t)) •
        (qCommString q a z w t * quantumDividedPower q z (c - t)) := by
  obtain rfl | hc0 := eq_or_ne c 0
  · simp
  have hq : q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero hc0 hc
  have h := congrArg unop (mul_quantumDividedPower_eq_sum_qCommString (q := q⁻¹) a (op z) (op w)
    (m := c) (by rwa [quantumFactorial_inv]))
  simp only [quantumDividedPower_inv, unop_mul, unop_quantumDividedPower, unop_op, unop_sum,
    unop_smul, unop_qCommString_op_eq_smul (inv_ne_zero hq), inv_inv, smul_mul_assoc,
    smul_smul] at h
  rw [h]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp ht))
  congr 1
  refine neg_one_pow_mul_inv_zpow_mul_self hq t ?_
  rw [Nat.add_sub_cancel_left]
  push_cast
  ring

/-- **The string of a string term.** The term `s_t` of the string of `w` in weight `a` has weight
`a + 2t`, and if `[t + r]_q! ≠ 0`, then the term of length `r` of its own string is
`[t + r choose r]_q s_(t+r)`. -/
theorem qCommString_qCommString {q : K} (a : ℤ) (z w : A) {t r : ℕ}
    (h : quantumFactorial q (t + r) ≠ 0) :
    qCommString q (a + 2 * t) z (qCommString q a z w t) r =
      quantumBinomial q (t + r) r • qCommString q a z w (t + r) := by
  have key : (quantumFactorial q r * quantumFactorial q t) •
      qCommString q (a + 2 * t) z (qCommString q a z w t) r =
        quantumFactorial q (t + r) • qCommString q a z w (t + r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hr := quantumFactorial_ne_zero_of_le (Nat.le_add_left (r + 1) t) h
      have h1 := mul_qCommString_sub (a := a + 2 * t) z (qCommString q a z w t) hr
      have h2 := mul_qCommString_sub (a := a) z w (r := t + r) h
      have ih' := ih (quantumFactorial_ne_zero_of_le (Nat.le_succ _) h)
      have hexp : a + 2 * (t : ℤ) + 2 * r = a + 2 * ((t + r : ℕ) : ℤ) := by push_cast; ring
      -- the induction hypothesis multiplied by `z` on the left and on the right
      have hl := congrArg (z * ·) ih'
      have hr' := congrArg (· * z) ih'
      simp only [mul_smul_comm, smul_mul_assoc] at hl hr'
      rw [hexp] at h1
      rw [← add_assoc, quantumFactorial_succ, quantumFactorial_succ]
      linear_combination (norm := module)
        -(quantumFactorial q r * quantumFactorial q t) • h1 + quantumFactorial q (t + r) • h2 +
          hl - q ^ (a + 2 * ((t + r : ℕ) : ℤ)) • hr'
  have hr := quantumFactorial_ne_zero_of_le (Nat.le_add_left r t) h
  have ht := quantumFactorial_ne_zero_of_le (Nat.le_add_right t r) h
  have hb := quantumBinomial_mul_quantumFactorial_mul_quantumFactorial q (Nat.le_add_left r t)
  rw [Nat.add_sub_cancel, mul_assoc, mul_comm] at hb
  refine smul_right_injective A (mul_ne_zero hr ht) ?_
  beta_reduce
  rw [key, smul_smul, hb]

/-- **Moving a divided power across a string term**: if `[t + c]_q! ≠ 0`, then
`z^(c) s_t = ∑_{r ≤ c} q^((c-r)(a+2t+r)) [t + r choose r]_q s_(t+r) z^(c-r)`. -/
theorem quantumDividedPower_mul_qCommString_eq_sum {q : K} (a : ℤ) (z w : A) {c t : ℕ}
    (h : quantumFactorial q (t + c) ≠ 0) :
    quantumDividedPower q z c * qCommString q a z w t = ∑ r ∈ range (c + 1),
      (q ^ (((c - r : ℕ) : ℤ) * (a + 2 * t + r)) * quantumBinomial q (t + r) r) •
        (qCommString q a z w (t + r) * quantumDividedPower q z (c - r)) := by
  rw [quantumDividedPower_mul_eq_sum_qCommString (a + 2 * t) z _
    (quantumFactorial_ne_zero_of_le (Nat.le_add_left c t) h)]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrc : r ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [qCommString_qCommString a z w (quantumFactorial_ne_zero_of_le (by omega) h), smul_mul_assoc,
    smul_smul]

/-- `(-1)ⁿ u⁻ⁿ (-u)ⁿ = 1` for `u ≠ 0`. With `u = q` this cancels the sign and the power of `q`
produced by `unop_qCommString_op_eq_smul` when that factor is `(-1)ⁿ q⁻ⁿ`. -/
theorem neg_one_pow_mul_zpow_neg_mul_neg_pow {u : K} (hu : u ≠ 0) (n : ℕ) :
    (-1 : K) ^ n * u ^ (-(n : ℤ)) * (-u) ^ n = 1 := by
  rw [zpow_neg, zpow_natCast, neg_pow u, mul_mul_mul_comm, ← mul_pow,
    inv_mul_cancel₀ (pow_ne_zero n hu)]
  norm_num

end QCommString

section LocallyNilpotent

variable {K A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]

/-- If the `q`-commutator string `qCommString q a z w N` vanishes and `[N]_q! ≠ 0`, then `w`
maps a vector killed by a power of `z` to a vector killed by a power of `z`. -/
theorem exists_pow_smul_smul_eq_zero_of_qCommString_eq_zero {q : K} {a : ℤ} {z w : A} {N : ℕ}
    (hN : qCommString q a z w N = 0) (hfac : quantumFactorial q N ≠ 0) {m : M}
    (hm : ∃ n : ℕ, z ^ n • m = 0) : ∃ n : ℕ, z ^ n • w • m = 0 := by
  let V : Set M := {x | ∃ n : ℕ, z ^ n • x = 0}
  have hz {x : M} (hx : z • x ∈ V) : x ∈ V := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n + 1, by rw [pow_succ, mul_smul, hn]⟩
  -- Descending induction on the length `r = N - d` of the string `sᵣ`: `sᵣ` preserves `V`. For
  -- the step, induct on the power of `z` killing the vector, using the raising identity
  -- `z sᵣ = q^(a + 2r) sᵣ z + [r + 1]_q sᵣ₊₁`.
  have hstr (d : ℕ) (hd : d ≤ N) {x : M} (hx : x ∈ V) : qCommString q a z w (N - d) • x ∈ V := by
    induction d generalizing x with
    | zero => exact ⟨0, by simp [hN]⟩
    | succ d ih =>
      have hr : N - (d + 1) + 1 = N - d := by omega
      have hfr : quantumFactorial q (N - (d + 1) + 1) ≠ 0 :=
        quantumFactorial_ne_zero_of_le (by omega) hfac
      have hcomm := eq_add_of_sub_eq' (mul_qCommString_sub (a := a) z w hfr)
      rw [hr] at hcomm
      obtain ⟨n, hn⟩ := hx
      induction n generalizing x with
      | zero => rw [pow_zero, one_smul] at hn; subst hn; exact ⟨0, by simp⟩
      | succ n ihn =>
        refine hz ?_
        rw [← mul_smul, hcomm]
        simp only [add_smul, Algebra.smul_def, mul_smul]
        refine exists_pow_smul_add_eq_zero (exists_pow_smul_algebraMap_smul_eq_zero _ (ihn ?_))
          (exists_pow_smul_algebraMap_smul_eq_zero _ (ih (by omega) ⟨n + 1, hn⟩))
        rw [← mul_smul, ← pow_succ, hn]
  have h := hstr N le_rfl hm
  rwa [Nat.sub_self, qCommString_zero] at h

end LocallyNilpotent

end TauCeti
