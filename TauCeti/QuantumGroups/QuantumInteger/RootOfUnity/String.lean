/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString

import TauCeti.QuantumGroups.QuantumInteger.Lucas
import TauCeti.QuantumGroups.QuantumInteger.RootOfUnity

/-!
# `q`-commutator strings of products, and Serre relations at a root of unity

Let `S_r^a(w)` be the `q`-commutator string `qCommString q a z w r`, that is
`∑_(t ≤ r) (-1)^t q^(t(a + r - 1)) z^(r-t) w z^(t)` in divided powers.

The first result is the Leibniz rule
`S_r^(a+b)(w w') = ∑_(i+j=r) q^(j(a+i)) S_i^a(w) S_j^b(w')`, for `[r]_q! ≠ 0`. Consequently, if the
string of `w` of length `m + 1` and that of `w'` of length `n + 1` vanish, those of `w w'` of length
`r > m + n` vanish when `[r]_q! ≠ 0`. For the quantized
enveloping algebra this turns the Serre relation of `Eᵢ` and `Eⱼ` into the relations
`S_r(Eⱼ^(m)) = 0`, `r > -aᵢⱼ m`.

The second result concerns a root of unity, `q²` of order `ℓ`. Let `x 0, x 1, …` multiply like
divided powers in `q`. If

  `∑_(s ≤ n) (-1)^s q^(s(n - 1 - ℓc)) x(n - s) y x(s) = 0`

for all `n > ℓc`, then

  `∑_(s ≤ c + 1) (-1)^s x(ℓ(c + 1 - s)) y x(ℓ s) = 0`.

This is the Serre relation satisfied by the elements `Eᵢ^(ℓᵢ)` at a root of unity. It holds with the
same signs whether `q^ℓ` is `1` or `-1`.

## Main results

* `TauCeti.qCommString_mul_eq_zero`, `TauCeti.qCommString_pow_eq_zero`: vanishing for products and
  powers.
* `TauCeti.sum_neg_one_pow_smul_mul_mul_eq_zero_of_isPrimitiveRoot`: the relation at a root of
  unity.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 7 and 35.
-/

public section

open Finset

namespace TauCeti

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Moving `z` through a product of two strings. -/
private theorem mul_qCommString_mul_sub {q : K} (hq : q ≠ 0) (a b : ℤ) (z w w' : A) {i j : ℕ}
    (hi : quantumFactorial q (i + 1) ≠ 0) (hj : quantumFactorial q (j + 1) ≠ 0) :
    z * (qCommString q a z w i * qCommString q b z w' j) -
        q ^ (a + b + 2 * (i + j : ℕ)) • (qCommString q a z w i * qCommString q b z w' j * z) =
      quantumInteger q ((i : ℤ) + 1) • (qCommString q a z w (i + 1) * qCommString q b z w' j) +
        (q ^ (a + 2 * i) * quantumInteger q ((j : ℤ) + 1)) •
          (qCommString q a z w i * qCommString q b z w' (j + 1)) := by
  have hP := mul_qCommString_sub (a := a) z w hi
  have hQ := mul_qCommString_sub (a := b) z w' hj
  rw [sub_eq_iff_eq_add] at hP hQ
  have he : q ^ (a + b + 2 * (i + j : ℕ)) = q ^ (a + 2 * (i : ℤ)) * q ^ (b + 2 * (j : ℤ)) := by
    rw [← zpow_add₀ hq]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, hP, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc _ z, hQ, he]
  simp only [mul_add, mul_smul_comm, mul_assoc]
  module

-- Public versions of `string_mul` and `string_eq_zero_of_le`
-- are in https://github.com/TauCetiProject/TauCeti/pull/65140
/-- **The Leibniz rule** for `q`-commutator strings of length `r`, when `[r]_q! ≠ 0`. -/
private theorem string_mul {q : K} (a b : ℤ) (z w w' : A) {r : ℕ} (hr : quantumFactorial q r ≠ 0) :
    qCommString q (a + b) z (w * w') r = ∑ p ∈ antidiagonal r,
      q ^ ((p.2 : ℤ) * (a + p.1)) • (qCommString q a z w p.1 * qCommString q b z w' p.2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hq : q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero r) hr
    have hle {m : ℕ} (hm : m ≤ r + 1) := quantumFactorial_ne_zero_of_le hm hr
    refine smul_right_injective A (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr) ?_
    simp only
    rw [← mul_qCommString_sub z (w * w') hr, ih (hle r.le_succ), mul_sum, sum_mul, smul_sum,
      ← sum_sub_distrib, smul_sum]
    set P := qCommString q a z w
    set Q := qCommString q b z w'
    -- Split `[i + j]` as `q^(-j) [i] + q^i [j]` on the right.
    have h2 : ∀ p ∈ antidiagonal (r + 1), quantumInteger q ((r : ℤ) + 1) •
        q ^ ((p.2 : ℤ) * (a + p.1)) • (P p.1 * Q p.2) =
        (q ^ ((p.2 : ℤ) * (a + p.1) - p.2) * quantumInteger q p.1) • (P p.1 * Q p.2) +
        (q ^ ((p.2 : ℤ) * (a + p.1) + p.1) * quantumInteger q p.2) • (P p.1 * Q p.2) := by
      rintro ⟨i, j⟩ hij
      have hr' : (r : ℤ) + 1 = i + j := by exact_mod_cast (mem_antidiagonal.1 hij).symm
      rw [hr', quantumInteger_add, smul_smul, ← add_smul, sub_eq_add_neg, zpow_add₀ hq,
        zpow_add₀ hq]
      congr 1
      ring
    rw [sum_congr rfl h2, sum_add_distrib, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, quantumInteger_zero, mul_zero, zero_smul, zero_add, add_zero]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp := mem_antidiagonal.1 hp
    rw [mul_smul_comm, smul_mul_assoc, smul_comm (q ^ (a + b + 2 * (r : ℤ))), ← smul_sub, ← hp,
      mul_qCommString_mul_sub hq a b z w w' (hle (by omega)) (hle (by omega)), smul_add, smul_smul,
      smul_smul, ← mul_assoc, ← zpow_add₀ hq]
    congr 4 <;> · push_cast; ring

/-- If the string of length `m` vanishes, so do all longer ones of length `r` with `[r]_q! ≠ 0`. -/
private theorem string_eq_zero_of_le {q : K} {a : ℤ} {z w : A} {m r : ℕ}
    (h : qCommString q a z w m = 0) (hmr : m ≤ r) (hr : quantumFactorial q r ≠ 0) :
    qCommString q a z w r = 0 := by
  induction r, hmr using Nat.le_induction with
  | base => exact h
  | succ r _ ih =>
    have h1 := mul_qCommString_sub (a := a) z w hr
    rw [ih (quantumFactorial_ne_zero_of_le r.le_succ hr), mul_zero, zero_mul, smul_zero,
      sub_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left
      (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr)

/-- If the string of `w` of length `m + 1` and that of `w'` of length `n + 1` vanish, then those of
`w * w'` of length `r > m + n` vanish when `[r]_q! ≠ 0`. -/
theorem qCommString_mul_eq_zero {q : K} {a b : ℤ} {z w w' : A} {m n r : ℕ}
    (hw : qCommString q a z w (m + 1) = 0) (hw' : qCommString q b z w' (n + 1) = 0)
    (hr : quantumFactorial q r ≠ 0) (hmn : m + n < r) :
    qCommString q (a + b) z (w * w') r = 0 := by
  rw [string_mul a b z w w' hr]
  refine sum_eq_zero fun p hp => ?_
  have hp' := mem_antidiagonal.1 hp
  obtain h | h : m + 1 ≤ p.1 ∨ n + 1 ≤ p.2 := by omega
  · rw [string_eq_zero_of_le hw h (quantumFactorial_ne_zero_of_le (by omega) hr), zero_mul,
      smul_zero]
  · rw [string_eq_zero_of_le hw' h (quantumFactorial_ne_zero_of_le (by omega) hr), mul_zero,
      smul_zero]

/-- If the string of `w` of length `m + 1` vanishes, then those of `w ^ n` of length `r > n * m`
vanish when `[r]_q! ≠ 0`. -/
theorem qCommString_pow_eq_zero {q : K} {a : ℤ} {z w : A} {m : ℕ}
    (hw : qCommString q a z w (m + 1) = 0) (n : ℕ) {r : ℕ} (hr : quantumFactorial q r ≠ 0)
    (hmn : n * m < r) : qCommString q (n * a) z (w ^ n) r = 0 := by
  induction n generalizing r with
  | zero =>
    have h1 : quantumFactorial q 1 ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) hr
    refine string_eq_zero_of_le (m := 1) ?_ (by omega) hr
    have h := mul_qCommString_sub (a := 0) z (1 : A) (r := 0) h1
    have h2 := quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero (n := 0) h1
    simp only [qCommString_zero, mul_one, one_mul, Nat.cast_zero, mul_zero, add_zero, zpow_zero,
      one_smul, sub_self] at h
    simpa using (smul_eq_zero.1 h.symm).resolve_left (by simpa using h2)
  | succ n ih =>
    rw [Nat.succ_mul] at hmn
    have hn : qCommString q (n * a) z (w ^ n) (n * m + 1) = 0 :=
      ih (quantumFactorial_ne_zero_of_le (by omega) hr) (by omega)
    have h := qCommString_mul_eq_zero hn hw hr hmn
    rwa [← pow_succ, show (n : ℤ) * a + a = ((n + 1 : ℕ) : ℤ) * a by push_cast; ring] at h

/-! ### Serre relations at a root of unity -/

section RootOfUnity

variable {q : K} {l : ℕ}

/-- `(-1)^l q^(l(l-1)) = -1` when `q²` has order `l`. -/
private theorem neg_one_pow_mul_zpow_eq_neg_one (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) :
    (-1 : K) ^ l * q ^ ((l : ℤ) * (l - 1)) = -1 := by
  have hq₀ : q ≠ 0 := ne_zero_pow two_ne_zero (hq.ne_zero hl.ne')
  have h := sum_neg_one_pow_mul_zpow_mul_quantumBinomial hq₀ hl.ne'
  rw [sum_range_succ, sum_eq_single_of_mem 0 (mem_range.2 hl)] at h
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zpow_zero, quantumBinomial_zero_right, mul_one,
      quantumBinomial_self] at h
    exact (neg_eq_of_add_eq_zero_right h).symm
  · intro b hb hb0
    rw [quantumBinomial_eq_zero_of_dvd_of_not_dvd hq dvd_rfl
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) (mem_range.1 hb)), mul_zero]

/-- The coefficient of `x (N - s) * y * x s` in the proof of
`sum_neg_one_pow_smul_mul_mul_eq_zero_of_isPrimitiveRoot`. -/
private theorem sum_coeff (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) (s : ℕ) :
    ∑ b ∈ range l,
        (-1 : K) ^ (s + b) * q ^ ((s : ℤ) * (l - 1) - s * b + b) * quantumBinomial q s b =
      if l ∣ s then (-1) ^ (s / l) else 0 := by
  have hq₀ : q ≠ 0 := ne_zero_pow two_ne_zero (hq.ne_zero hl.ne')
  have h2l : q ^ (2 * l : ℤ) = 1 := by rw [zpow_mul, zpow_ofNat, zpow_natCast, hq.pow_eq_one]
  have hs := Nat.div_add_mod' s l
  set m := s / l
  set t := s % l
  have ht : t < l := Nat.mod_lt _ hl
  -- By the quantum Lucas theorem only the remainder `t` enters.
  have h1 : ∀ b ∈ range l,
      (-1 : K) ^ (s + b) * q ^ ((s : ℤ) * (l - 1) - s * b + b) * quantumBinomial q s b =
      ((-1 : K) ^ s * q ^ ((s : ℤ) * (l - 1))) *
        ((-1 : K) ^ b * q ^ ((b : ℤ) * (1 - t)) * quantumBinomial q t b) := by
    intro b hb
    have h := quantumBinomial_mul_add_mul_add hq m 0 ht (mem_range.1 hb)
    rw [hs, zero_mul, zero_add] at h
    have he : q ^ ((s : ℤ) * (l - 1) - s * b + b) *
        q ^ ((l : ℤ) * ((0 : ℕ) * t - m * b) + (m + 1) * (0 : ℕ) * l ^ 2) =
        q ^ ((s : ℤ) * (l - 1)) * q ^ ((b : ℤ) * (1 - t)) := by
      rw [← zpow_add₀ hq₀, ← zpow_add₀ hq₀,
        show (s : ℤ) * (l - 1) - s * b + b + ((l : ℤ) * ((0 : ℕ) * t - m * b) +
          (m + 1) * (0 : ℕ) * l ^ 2) =
          2 * l * (-(m * b)) + ((s : ℤ) * (l - 1) + (b : ℤ) * (1 - t)) by
            rw [← hs]; push_cast; ring,
        zpow_add₀ hq₀, zpow_mul, h2l, one_zpow, one_mul]
    rw [h, pow_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    linear_combination (-1 : K) ^ s * (-1) ^ b * quantumBinomial q t b * he
  rw [sum_congr rfl h1, ← mul_sum, ← sum_subset (range_subset_range.2 ht) fun b _ hb => by
    rw [quantumBinomial_eq_zero_of_lt q (by simpa [Nat.lt_succ_iff] using hb), mul_zero]]
  by_cases ht0 : t = 0
  · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero ht0), ht0]
    have h3 : (s : ℤ) * (l - 1) = l * (l - 1) * (m : ℕ) := by
      rw [← hs, ht0]; push_cast; ring
    have h4 : (-1 : K) ^ s = ((-1) ^ l) ^ m := by rw [← pow_mul, mul_comm l m, ← hs, ht0, add_zero]
    rw [h3, h4, zpow_mul, zpow_natCast, ← mul_pow, neg_one_pow_mul_zpow_eq_neg_one hq hl]
    simp
  · rw [ite_eq_right fun h => ht0 (Nat.mod_eq_zero_of_dvd h),
      sum_neg_one_pow_mul_zpow_one_sub_mul_quantumBinomial hq₀ ht0, mul_zero]

/-- The relation for `n = N - b`, multiplied by `x b` on the right. -/
private theorem sum_mul_apply_eq_zero (hq₀ : q ≠ 0) {x : ℕ → A}
    (hx : ∀ m n, x m * x n = quantumBinomial q (m + n) n • x (m + n)) {y : A} {c N b : ℕ}
    (hN' : N = l * c + l) (hb : b < l)
    (hy : ∑ s ∈ range (N - b + 1), ((-1 : K) ^ s * q ^ ((s : ℤ) * ((N - b : ℕ) - 1 - l * c))) •
      (x (N - b - s) * y * x s) = 0) :
    ∑ s ∈ range (N + 1),
      ((-1 : K) ^ (s + b) * q ^ ((s : ℤ) * (l - 1) - s * b + b) * quantumBinomial q s b) •
        (x (N - s) * y * x s) = 0 := by
  have h := congrArg (fun u => q ^ ((b : ℤ) * l - b ^ 2) • (u * x b)) hy
  simp only [zero_mul, smul_zero, sum_mul, smul_sum] at h
  rw [show N + 1 = b + (N - b + 1) by omega, sum_range_add, sum_eq_zero, zero_add, ← h]
  · refine sum_congr rfl fun u _ => ?_
    have hc : ((N - b : ℕ) : ℤ) - 1 - l * c = l - b - 1 := by
      rw [Nat.cast_sub (by omega), hN']; push_cast; ring
    rw [smul_mul_assoc, mul_assoc _ (x u), hx, mul_smul_comm, smul_smul, smul_smul, hc,
      add_comm u b, show N - b - u = N - (b + u) by omega]
    congr 1
    have hs : (-1 : K) ^ (b + u + b) = (-1) ^ u := by
      rw [show b + u + b = u + 2 * b by ring, pow_add, pow_mul]; simp
    have hz : q ^ ((b : ℤ) * l - b ^ 2) * q ^ ((u : ℤ) * (l - b - 1)) =
        q ^ (((b + u : ℕ) : ℤ) * (l - 1) - (b + u : ℕ) * b + b) := by
      rw [← zpow_add₀ hq₀]
      congr 1
      push_cast
      ring
    rw [hs]
    linear_combination -(-1 : K) ^ u * quantumBinomial q (b + u) b * hz
  · intro s hs
    rw [quantumBinomial_eq_zero_of_lt q (mem_range.1 hs), mul_zero, zero_smul]

/-- **Serre relations at a root of unity.** Let `q²` have order `l`, let `x 0, x 1, …` multiply like
divided powers in `q`, and suppose that
`∑ s ≤ n, (-1)^s q^(s(n - 1 - lc)) x(n - s) y x(s) = 0` for every `n > lc`. Then
`∑ s ≤ c + 1, (-1)^s x(l(c + 1 - s)) y x(ls) = 0`. -/
theorem sum_neg_one_pow_smul_mul_mul_eq_zero_of_isPrimitiveRoot (hq : IsPrimitiveRoot (q ^ 2) l)
    (hl : 0 < l) {x : ℕ → A} (hx : ∀ m n, x m * x n = quantumBinomial q (m + n) n • x (m + n))
    {y : A} {c : ℕ}
    (hy : ∀ n, l * c < n → ∑ s ∈ range (n + 1),
      ((-1 : K) ^ s * q ^ ((s : ℤ) * (n - 1 - l * c))) • (x (n - s) * y * x s) = 0) :
    ∑ s ∈ range (c + 2), (-1 : K) ^ s • (x (l * (c + 1 - s)) * y * x (l * s)) = 0 := by
  have hq₀ : q ≠ 0 := ne_zero_pow two_ne_zero (hq.ne_zero hl.ne')
  set N := l * (c + 1) with hN
  have hN' : N = l * c + l := by rw [hN]; ring
  have h1 : ∀ b ∈ range l, ∑ s ∈ range (N + 1),
      ((-1 : K) ^ (s + b) * q ^ ((s : ℤ) * (l - 1) - s * b + b) * quantumBinomial q s b) •
        (x (N - s) * y * x s) = 0 := fun b hb =>
    have hb := mem_range.1 hb
    sum_mul_apply_eq_zero hq₀ hx hN' hb (hy (N - b) (by omega))
  have h2 := sum_eq_zero h1
  rw [sum_comm] at h2
  simp only [← sum_smul, sum_coeff hq hl] at h2
  -- Only the multiples of `l` remain.
  refine Eq.trans ?_ ((sum_subset (s₁ := (range (c + 2)).image (l * ·)) ?_ ?_).trans h2)
  · rw [sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hl h]
    refine sum_congr rfl fun s _ => ?_
    rw [ite_eq_left (dvd_mul_right l s), Nat.mul_div_cancel_left s hl, hN, Nat.mul_sub]
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
    have := Nat.mul_le_mul_left l (Nat.lt_succ_iff.1 (mem_range.1 hu))
    exact mem_range.2 (Nat.lt_succ_of_le this)
  · intro s hs hs'
    rw [ite_eq_right, zero_smul]
    rintro ⟨u, rfl⟩
    have : u ≤ c + 1 := Nat.le_of_mul_le_mul_left (Nat.lt_succ_iff.1 (mem_range.1 hs)) hl
    exact hs' (mem_image.2 ⟨u, mem_range.2 (by omega), rfl⟩)

end RootOfUnity

end TauCeti
