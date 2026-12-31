/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.Tactic.Module

/-!
# Straightening divided powers for a pair of type `A₂`

Let `a`, `b`, `t` be elements of an algebra over a field and `u` a scalar with

`b a = u a b + t`, `t a = u⁻¹ a t`, `b t = u⁻¹ t b`.

If `u ≠ 0` and `t` is defined by the first relation, then the other two say that `a` and `b` satisfy
the quantum Serre relations of type `A₂`: `a² b - (u + u⁻¹) a b a + b a² = 0`, and the same with `a`
and `b` exchanged. For the quantum divided powers in `u` this file proves

`b^(m) a^(n) = ∑ₖ u^((m - k)(n - k)) a^(n - k) t^(k) b^(m - k)`,

if the quantum factorial of `max m n` is not zero, and deduces that

`a^(l) b^(l + n) a^(n) = b^(n) a^(l + n) b^(l)`

for all `l` and `n`, with no condition on quantum factorials.

These are the products of divided powers on which the two families
`a^(l) b^(m) a^(n)`, `m ≥ l + n`, and `b^(l) a^(m) b^(n)`, `m ≥ l + n`, of the canonical basis of
type `A₂` agree.

## Main results

* `TauCeti.sub_smul_mul_eq_iff`, `TauCeti.mul_sub_smul_eq_iff`: for `u ≠ 0`, the
  relations for `t` are the quantum Serre relations.
* `TauCeti.quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_of_le`,
  `TauCeti.quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_of_ge`: the
  straightening formula, if the quantum factorial of the larger exponent is not zero.
* `TauCeti.quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_smul`: the
  straightening formula for a scaled middle vector `c t`, in either order of the exponents.
* `TauCeti.quantumDividedPower_mul_mul_eq_sum_right_of_mul_eq_smul_mul_add_of_le`,
  `TauCeti.quantumDividedPower_mul_mul_eq_sum_left_of_mul_eq_smul_mul_add_of_le`: the products
  `a^(l) b^(m) a^(n)` and `b^(n) a^(m) b^(l)` for `n ≤ m`, if the quantum factorials of `m` and
  `l + n` are not zero. The straightened pair is on the right, respectively on the left.
* `TauCeti.quantumDividedPower_mul_mul_quantumDividedPower_of_mul_eq_smul_mul_add`: the two
  monomials that agree.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 42.
* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), Example 12.2.
-/

public section

namespace TauCeti

open Finset

variable {K A : Type*} [Field K]

section Ring

variable [Ring A] [Algebra K A] {u : K} {a b : A}

/-- For `u ≠ 0`, the elements `t = b a - u a b` and `a` satisfy `t a = u⁻¹ a t` exactly when `a` and
`b` satisfy the quantum Serre relation `a² b - (u + u⁻¹) a b a + b a² = 0`. -/
theorem sub_smul_mul_eq_iff (hu : u ≠ 0) :
    (b * a - u • (a * b)) * a = u⁻¹ • (a * (b * a - u • (a * b))) ↔
      a ^ 2 * b - (u + u⁻¹) • (a * b * a) + b * a ^ 2 = 0 := by
  have h : (b * a - u • (a * b)) * a - u⁻¹ • (a * (b * a - u • (a * b))) =
      a ^ 2 * b - (u + u⁻¹) • (a * b * a) + b * a ^ 2 := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      inv_mul_cancel₀ hu, one_smul, pow_two, mul_assoc]
    module
  rw [← sub_eq_zero, h]

/-- For `u ≠ 0`, the elements `t = b a - u a b` and `b` satisfy `b t = u⁻¹ t b` exactly when `a` and
`b` satisfy the quantum Serre relation `b² a - (u + u⁻¹) b a b + a b² = 0`. -/
theorem mul_sub_smul_eq_iff (hu : u ≠ 0) :
    b * (b * a - u • (a * b)) = u⁻¹ • ((b * a - u • (a * b)) * b) ↔
      b ^ 2 * a - (u + u⁻¹) • (b * a * b) + a * b ^ 2 = 0 := by
  have h : b * (b * a - u • (a * b)) - u⁻¹ • ((b * a - u • (a * b)) * b) =
      b ^ 2 * a - (u + u⁻¹) • (b * a * b) + a * b ^ 2 := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      inv_mul_cancel₀ hu, one_smul, pow_two, mul_assoc]
    module
  rw [← sub_eq_zero, h]

end Ring

variable [Semiring A] [Algebra K A] {u : K} {a b t : A}

/-- Moving `a` to the left past a power of `b`, for `u - u⁻¹ ≠ 0`. -/
theorem pow_succ_mul_of_mul_eq_smul_mul_add (hu : u - u⁻¹ ≠ 0) (hba : b * a = u • (a * b) + t)
    (hbt : b * t = u⁻¹ • (t * b)) (r : ℕ) :
    b ^ (r + 1) * a = u ^ (r + 1) • (a * b ^ (r + 1)) +
      quantumInteger u (r + 1) • (t * b ^ r) := by
  induction r with
  | zero => simp [hba, quantumInteger_one hu]
  | succ r ih =>
    have h : quantumInteger u ((r + 1 : ℕ) + 1) =
        u⁻¹ * quantumInteger u (r + 1) + u ^ (r + 1) := by
      simpa using quantumInteger_natCast_succ hu (r + 1)
    have ha : b * (a * b ^ (r + 1)) = u • (a * b ^ (r + 1 + 1)) + t * b ^ (r + 1) := by
      rw [← mul_assoc, hba, add_mul, smul_mul_assoc, mul_assoc, ← pow_succ']
    have ht : b * (t * b ^ r) = u⁻¹ • (t * b ^ (r + 1)) := by
      rw [← mul_assoc, hbt, smul_mul_assoc, mul_assoc, ← pow_succ']
    rw [pow_succ' b (r + 1), mul_assoc, ih, ← pow_succ' b (r + 1), h]
    simp only [mul_add, mul_smul_comm, ha, ht]
    module

/-- Moving `a` to the left past the divided power `b^(r + 1)`, if the quantum factorial of `r + 1`
is not zero. -/
theorem quantumDividedPower_succ_mul_of_mul_eq_smul_mul_add (hba : b * a = u • (a * b) + t)
    (hbt : b * t = u⁻¹ • (t * b)) {r : ℕ} (hr : quantumFactorial u (r + 1) ≠ 0) :
    quantumDividedPower u b (r + 1) * a = u ^ (r + 1) • (a * quantumDividedPower u b (r + 1)) +
      t * quantumDividedPower u b r := by
  have hu := sub_inv_ne_zero_of_quantumFactorial_ne_zero r.succ_ne_zero hr
  have h : (quantumFactorial u (r + 1))⁻¹ * quantumInteger u (r + 1) =
      (quantumFactorial u r)⁻¹ := by
    rw [quantumFactorial_succ, mul_inv, inv_mul_cancel_right₀
      (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr)]
  simp only [quantumDividedPower_def, smul_mul_assoc, mul_smul_comm]
  rw [pow_succ_mul_of_mul_eq_smul_mul_add hu hba hbt, smul_add, smul_smul, smul_smul, h,
    smul_smul, mul_comm]

/-- One step in the induction for the straightening formula. -/
private theorem smul_mul_mul_mul_eq_add (hba : b * a = u • (a * b) + t)
    (hta : t * a = u⁻¹ • (a * t)) (hbt : b * t = u⁻¹ • (t * b)) {k s r : ℕ}
    (hm : quantumFactorial u (k + s + 1 + r) ≠ 0) :
    u ^ ((s + r + 1) * s) • (quantumDividedPower u a s * quantumDividedPower u t k *
        quantumDividedPower u b (s + r + 1)) * a =
      (u ^ ((s + r + 1) * (s + 1)) * (u⁻¹ ^ k * quantumInteger u (s + 1))) •
          (quantumDividedPower u a (s + 1) * quantumDividedPower u t k *
            quantumDividedPower u b (s + r + 1)) +
        (u ^ ((s + r) * s) * (u ^ s * quantumInteger u (k + 1))) •
          (quantumDividedPower u a s * quantumDividedPower u t (k + 1) *
            quantumDividedPower u b (s + r)) := by
  have hfac {n : ℕ} (hn : n ≤ k + s + 1 + r) := quantumFactorial_ne_zero_of_le hn hm
  have ha := quantumDividedPower_mul_self a (hfac (n := s + 1) (by omega))
  have ht := quantumDividedPower_mul_self t (hfac (n := k + 1) (by omega))
  have hc := quantumDividedPower_mul_of_mul_eq_smul_mul u hta k
  rw [smul_mul_assoc, mul_assoc _ _ a, quantumDividedPower_succ_mul_of_mul_eq_smul_mul_add
    hba hbt (hfac (n := s + r + 1) (by omega)), mul_add, mul_smul_comm, smul_add]
  congr 1
  · rw [← mul_assoc, mul_assoc _ _ a, hc, mul_smul_comm, ← mul_assoc, ha]
    simp only [smul_mul_assoc, smul_smul]
    congr 1
    ring
  · rw [← mul_assoc, mul_assoc _ _ t, ht, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    ring

/-- **Straightening a product of divided powers.** If `b a = u a b + t`, `t a = u⁻¹ a t`,
`b t = u⁻¹ t b` and `n ≤ m`, and the quantum factorial of `m` is not zero, then
`b^(m) a^(n) = ∑ₖ u^((m - k)(n - k)) a^(n - k) t^(k) b^(m - k)`, where `k ≤ n`. -/
theorem quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_of_le
    (hba : b * a = u • (a * b) + t) (hta : t * a = u⁻¹ • (a * t))
    (hbt : b * t = u⁻¹ • (t * b)) {m n : ℕ} (hnm : n ≤ m)
    (hm : quantumFactorial u m ≠ 0) :
    quantumDividedPower u b m * quantumDividedPower u a n =
      ∑ k ∈ range (n + 1), u ^ ((m - k) * (n - k)) •
        (quantumDividedPower u a (n - k) * quantumDividedPower u t k *
          quantumDividedPower u b (m - k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac {r : ℕ} (hr : r ≤ m) := quantumFactorial_ne_zero_of_le hr hm
    have hn := quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero (hfac hnm)
    refine (IsUnit.mk0 _ hn).smul_left_cancel.1 ?_
    rw [← mul_smul_comm, ← quantumDividedPower_mul_self a (hfac hnm), ← mul_assoc,
      ih (by omega), sum_mul, smul_sum]
    let X (k : ℕ) : A := quantumDividedPower u a (n + 1 - k) * quantumDividedPower u t k *
      quantumDividedPower u b (m - k)
    let P (k : ℕ) : K := u ^ ((m - k) * (n + 1 - k)) *
      (u⁻¹ ^ k * quantumInteger u ((n : ℤ) + 1 - k))
    let Q (k : ℕ) : K := u ^ ((m - k) * (n + 1 - k)) * (u ^ (n + 1 - k) * quantumInteger u k)
    have hL (k : ℕ) (hk : k ∈ range (n + 1)) :
        u ^ ((m - k) * (n - k)) • (quantumDividedPower u a (n - k) * quantumDividedPower u t k *
          quantumDividedPower u b (m - k)) * a = P k • X k + Q (k + 1) • X (k + 1) := by
      rw [mem_range] at hk
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hk)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have h := smul_mul_mul_mul_eq_add hba hta hbt hm
      simp only [X, P, Q, show k + s + 1 + r - k = s + r + 1 by omega,
        show k + s - k = s by omega, show k + s + 1 - k = s + 1 by omega,
        show k + s + 1 + r - (k + 1) = s + r by omega, show k + s + 1 - (k + 1) = s by omega]
      rw [h, show ((k + s : ℕ) : ℤ) + 1 - k = s + 1 by push_cast; ring]
      push_cast
      rfl
    have hR (k : ℕ) (hk : k ∈ range (n + 2)) :
        quantumInteger u ((n : ℤ) + 1) • (u ^ ((m - k) * (n + 1 - k)) • X k) =
          P k • X k + Q k • X k := by
      rw [mem_range] at hk
      rw [← add_smul, smul_smul]
      congr 1
      have h := quantumInteger_add u ((n : ℤ) + 1 - k) k
      rw [sub_add_cancel, show (n : ℤ) + 1 - k = ((n + 1 - k : ℕ) : ℤ) by
        push_cast [Nat.lt_succ_iff.1 hk]; ring, zpow_natCast, zpow_neg, zpow_natCast] at h
      simp only [P, Q]
      rw [h, show (n : ℤ) + 1 - k = ((n + 1 - k : ℕ) : ℤ) by
        push_cast [Nat.lt_succ_iff.1 hk]; ring, inv_pow]
      ring
    rw [sum_congr rfl hL, sum_congr rfl hR, sum_add_distrib, sum_add_distrib,
      sum_range_succ (fun k => P k • X k) (n + 1), sum_range_succ' (fun k => Q k • X k) (n + 1)]
    simp [P, Q, quantumInteger_def]

/-- **Straightening a product of divided powers**, when the exponent on the left is the smaller. If
`b a = u a b + t`, `t a = u⁻¹ a t`, `b t = u⁻¹ t b` and `m ≤ n`, and the quantum factorial of `n` is
not zero, then `b^(m) a^(n) = ∑ₖ u^((m - k)(n - k)) a^(n - k) t^(k) b^(m - k)`, where `k ≤ m`. -/
theorem quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_of_ge
    (hba : b * a = u • (a * b) + t) (hta : t * a = u⁻¹ • (a * t))
    (hbt : b * t = u⁻¹ • (t * b)) {m n : ℕ} (hmn : m ≤ n)
    (hn : quantumFactorial u n ≠ 0) :
    quantumDividedPower u b m * quantumDividedPower u a n =
      ∑ k ∈ range (m + 1), u ^ ((m - k) * (n - k)) •
        (quantumDividedPower u a (n - k) * quantumDividedPower u t k *
          quantumDividedPower u b (m - k)) := by
  apply MulOpposite.op_injective
  have h := quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_of_le (u := u)
    (a := MulOpposite.op b) (b := MulOpposite.op a) (t := MulOpposite.op t)
    (by rw [← MulOpposite.op_mul, hba]; simp) (by rw [← MulOpposite.op_mul, hbt]; simp)
    (by rw [← MulOpposite.op_mul, hta]; simp) hmn hn
  simp only [← op_quantumDividedPower, ← MulOpposite.op_mul] at h
  rw [h, Finset.op_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [MulOpposite.op_smul, mul_comm (n - k), mul_assoc]

/-- Straightening with a scaled middle vector. If `b a = u a b + c t`, `t a = u⁻¹ a t`,
`b t = u⁻¹ t b` and the quantum factorial of `max m n` is nonzero, then
`b^(m) a^(n) = ∑ₖ u^((m - k)(n - k)) c^k a^(n - k) t^(k) b^(m - k)`,
where `0 ≤ k ≤ min m n`. -/
theorem quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_smul
    {c : K} (hba : b * a = u • (a * b) + c • t) (hta : t * a = u⁻¹ • (a * t))
    (hbt : b * t = u⁻¹ • (t * b)) {m n : ℕ} (hmn : quantumFactorial u (max m n) ≠ 0) :
    quantumDividedPower u b m * quantumDividedPower u a n =
      ∑ k ∈ range (min m n + 1), (u ^ ((m - k) * (n - k)) * c ^ k) •
        (quantumDividedPower u a (n - k) * quantumDividedPower u t k *
          quantumDividedPower u b (m - k)) := by
  have ha : (c • t) * a = u⁻¹ • (a * (c • t)) := by
    rw [smul_mul_assoc, hta, mul_smul_comm, smul_comm]
  have hb : b * (c • t) = u⁻¹ • ((c • t) * b) := by
    rw [mul_smul_comm, hbt, smul_mul_assoc, smul_comm]
  rcases le_total n m with h | h
  · rw [max_eq_left h] at hmn
    rw [min_eq_right h, quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_of_le
      hba ha hb h hmn]
    simp only [quantumDividedPower_smul, mul_smul_comm, smul_mul_assoc, smul_smul]
  · rw [max_eq_right h] at hmn
    rw [min_eq_left h, quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_of_ge
      hba ha hb h hmn]
    simp only [quantumDividedPower_smul, mul_smul_comm, smul_mul_assoc, smul_smul]

/-- Suppose `b a = u a b + t`, `t a = u⁻¹ a t`, `b t = u⁻¹ t b` and `n ≤ m`, and the quantum
factorials of `m` and `l + n` are not zero. Then `a^(l) b^(m) a^(n) =
∑ₖ u^((m - k)(n - k)) [l + n - k choose l] a^(l + n - k) t^(k) b^(m - k)`, where `k ≤ n`. -/
theorem quantumDividedPower_mul_mul_eq_sum_right_of_mul_eq_smul_mul_add_of_le
    (hba : b * a = u • (a * b) + t) (hta : t * a = u⁻¹ • (a * t))
    (hbt : b * t = u⁻¹ • (t * b)) {l m n : ℕ} (hnm : n ≤ m)
    (hm : quantumFactorial u m ≠ 0) (hln : quantumFactorial u (l + n) ≠ 0) :
    quantumDividedPower u a l * quantumDividedPower u b m * quantumDividedPower u a n =
      ∑ k ∈ range (n + 1), (u ^ ((m - k) * (n - k)) * quantumBinomial u (l + (n - k)) l) •
        (quantumDividedPower u a (l + (n - k)) * quantumDividedPower u t k *
          quantumDividedPower u b (m - k)) := by
  rw [mul_assoc, quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_of_le
    hba hta hbt hnm hm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, quantumDividedPower_mul_quantumDividedPower a
    (quantumFactorial_ne_zero_of_le (by omega) hln), smul_mul_assoc, smul_mul_assoc, smul_smul]

/-- Suppose `b a = u a b + t`, `t a = u⁻¹ a t`, `b t = u⁻¹ t b` and `n ≤ m`, and the quantum
factorials of `m` and `l + n` are not zero. Then `b^(n) a^(m) b^(l) =
∑ₖ u^((m - k)(n - k)) [l + n - k choose l] a^(m - k) t^(k) b^(l + n - k)`, where `k ≤ n`. -/
theorem quantumDividedPower_mul_mul_eq_sum_left_of_mul_eq_smul_mul_add_of_le
    (hba : b * a = u • (a * b) + t) (hta : t * a = u⁻¹ • (a * t))
    (hbt : b * t = u⁻¹ • (t * b)) {l m n : ℕ} (hnm : n ≤ m)
    (hm : quantumFactorial u m ≠ 0) (hln : quantumFactorial u (l + n) ≠ 0) :
    quantumDividedPower u b n * quantumDividedPower u a m * quantumDividedPower u b l =
      ∑ k ∈ range (n + 1), (u ^ ((m - k) * (n - k)) * quantumBinomial u (l + (n - k)) l) •
        (quantumDividedPower u a (m - k) * quantumDividedPower u t k *
          quantumDividedPower u b (l + (n - k))) := by
  rw [quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_of_ge
    hba hta hbt hnm hm, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have hb := quantumDividedPower_mul_quantumDividedPower (a := n - k) (b := l) b
    (quantumFactorial_ne_zero_of_le (by omega) hln)
  rw [smul_mul_assoc, mul_assoc _ _ (quantumDividedPower u b l), hb, mul_smul_comm, smul_smul,
    add_comm (n - k) l, mul_comm (n - k),
    ← quantumBinomial_symm u (Nat.le_add_right l (n - k)), Nat.add_sub_cancel_left]

/-- **The two monomials that agree.** If `b a = u a b + t`, `t a = u⁻¹ a t` and `b t = u⁻¹ t b`,
then `a^(l) b^(l + n) a^(n) = b^(n) a^(l + n) b^(l)`. If the quantum factorial of `l + n` is
zero, both sides are zero. -/
theorem quantumDividedPower_mul_mul_quantumDividedPower_of_mul_eq_smul_mul_add
    (hba : b * a = u • (a * b) + t) (hta : t * a = u⁻¹ • (a * t))
    (hbt : b * t = u⁻¹ • (t * b)) (l n : ℕ) :
    quantumDividedPower u a l * quantumDividedPower u b (l + n) * quantumDividedPower u a n =
      quantumDividedPower u b n * quantumDividedPower u a (l + n) * quantumDividedPower u b l := by
  by_cases h : quantumFactorial u (l + n) = 0
  · simp [quantumDividedPower_def _ _ (l + n), h]
  rw [quantumDividedPower_mul_mul_eq_sum_right_of_mul_eq_smul_mul_add_of_le
      hba hta hbt (by omega) h h,
    quantumDividedPower_mul_mul_eq_sum_left_of_mul_eq_smul_mul_add_of_le
      hba hta hbt (by omega) h h]
  refine sum_congr rfl fun k hk => ?_
  rw [show l + n - k = l + (n - k) by have := mem_range.1 hk; omega]

end TauCeti
