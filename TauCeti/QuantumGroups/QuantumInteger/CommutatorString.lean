/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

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
* `TauCeti.mul_qCommString_sub`: `z sᵣ - q^(a + 2r) sᵣ z = [r + 1]_q sᵣ₊₁`.
* `TauCeti.commutator_twistedComm_left`, `TauCeti.commutator_twistedComm_right`: twisted
  Leibniz rules for commutators with a twisted commutator.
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

end QCommString

end TauCeti
