/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.AdString
import Mathlib.Tactic

/-!
# Products of divided powers with the terms of a `q`-commutator string

Let `s_t = qCommString q a z w t` be the terms of the `q`-commutator string of `w` under `z`. This
file expands `z^(c) w` in the products `s_t z^(c-t)`. In the quantized enveloping algebra, for
`z = Eᵢ` and `w` commuting with `Fᵢ` and of weight `a = -R ≤ 0` for `Kᵢ`, it also expands
`Fᵢ^(b) s_t`, `t ≤ R`, in the products `s_(t-m) Fᵢ^(b-m) Kᵢ^(-m)`. Together these describe
`s₀, …, s_R` as a string for the adjoint action of `Eᵢ` and `Fᵢ`, by products in the algebra.

## Main results

* `TauCeti.quantumDividedPower_mul_eq_sum_qCommString`: the expansion of `z^(c) w`.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_f_mul_qCommString`: the expansion of
  `Fᵢ^(b) s_t`.
-/

public section

open Finset

namespace TauCeti

section Alg

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- `z` times the term `t` of `quantumDividedPower_mul_eq_sum_qCommString`. -/
private theorem mul_qCommString_mul_quantumDividedPower {q : K} (a : ℤ) (z w : A) {c t : ℕ}
    (hc : quantumFactorial q (c + 1) ≠ 0) (ht : t ≤ c) :
    z * (q ^ (((c - t : ℕ) : ℤ) * (a + t)) •
        (qCommString q a z w t * quantumDividedPower q z (c - t))) =
      (q ^ (((c - t : ℕ) : ℤ) * (a + t) + (a + 2 * t)) * quantumInteger q ((c + 1 - t : ℕ) : ℤ)) •
          (qCommString q a z w t * quantumDividedPower q z (c + 1 - t)) +
        (q ^ (((c + 1 - (t + 1) : ℕ) : ℤ) * (a + (t + 1 : ℕ) - 1)) *
            quantumInteger q ((t + 1 : ℕ) : ℤ)) •
          (qCommString q a z w (t + 1) * quantumDividedPower q z (c + 1 - (t + 1))) := by
  have hq : q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero c.succ_ne_zero hc
  have h := mul_qCommString_sub (a := a) z w
    (quantumFactorial_ne_zero_of_le (by omega : t + 1 ≤ c + 1) hc)
  rw [sub_eq_iff_eq_add'] at h
  rw [mul_smul_comm, ← mul_assoc, h, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc _ z,
    mul_quantumDividedPower_self z (quantumFactorial_ne_zero_of_le (by omega) hc),
    mul_smul_comm, smul_add, smul_smul, smul_smul, smul_smul]
  simp only [show c + 1 - (t + 1) = c - t by omega, show c - t + 1 = c + 1 - t by omega]
  congr 2
  · rw [zpow_add₀ hq (((c - t : ℕ) : ℤ) * (a + t)) (a + 2 * t),
      show ((c + 1 - t : ℕ) : ℤ) = ((c - t : ℕ) : ℤ) + 1 by omega]
  · push_cast; ring_nf

/-- Left multiplication by a divided power, in the terms of a `q`-commutator string:
`z^(c) w = ∑_t q^((c-t)(a+t)) s_t z^(c-t)`. -/
theorem quantumDividedPower_mul_eq_sum_qCommString {q : K} (a : ℤ) (z w : A) {c : ℕ}
    (hc : quantumFactorial q c ≠ 0) :
    quantumDividedPower q z c * w = ∑ t ∈ range (c + 1),
      q ^ (((c - t : ℕ) : ℤ) * (a + t)) •
        (qCommString q a z w t * quantumDividedPower q z (c - t)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hq : q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero c.succ_ne_zero hc
    have h1 : quantumInteger q ((c : ℤ) + 1) ≠ 0 :=
      quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hc
    refine smul_right_injective A h1 ?_
    simp only
    rw [← smul_mul_assoc]
    have h2 := mul_quantumDividedPower_self z hc
    rw [← h2, mul_assoc, ih (quantumFactorial_ne_zero_of_le c.le_succ hc), mul_sum,
      sum_congr rfl fun t ht => mul_qCommString_mul_quantumDividedPower a z w hc
        (Nat.lt_succ_iff.mp (mem_range.mp ht)), sum_add_distrib, smul_sum]
    have hA := sum_range_succ (fun t => (q ^ (((c - t : ℕ) : ℤ) * (a + t) + (a + 2 * t)) *
            quantumInteger q ((c + 1 - t : ℕ) : ℤ)) •
              (qCommString q a z w t * quantumDividedPower q z (c + 1 - t))) (c + 1)
    have hB := sum_range_succ' (fun t => (q ^ (((c + 1 - t : ℕ) : ℤ) * (a + (t : ℕ) - 1)) *
            quantumInteger q ((t : ℕ) : ℤ)) •
              (qCommString q a z w t * quantumDividedPower q z (c + 1 - t))) (c + 1)
    simp only [Nat.sub_self, Nat.cast_zero, quantumInteger_zero, mul_zero, zero_smul,
      add_zero] at hA hB
    rw [← hA, ← hB, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have ht : t ≤ c + 1 := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [← add_smul, smul_smul]
    congr 1
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
    have h3 := quantumInteger_add q (t : ℤ) (d : ℤ)
    rw [show (t : ℤ) + d = (c : ℤ) + 1 by omega] at h3
    rw [show c + 1 - t = d by omega, h3]
    rcases d with _ | d
    · simp
    · rw [show c - t = d by omega,
        show (d : ℤ) * (a + t) + (a + 2 * t) = ((d + 1 : ℕ) : ℤ) * (a + t) + t by push_cast; ring,
        show ((d + 1 : ℕ) : ℤ) * (a + t - 1) = ((d + 1 : ℕ) : ℤ) * (a + t) + -((d + 1 : ℕ) : ℤ) by
          ring, zpow_add₀ hq, zpow_add₀ hq]
      ring

end Alg

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i : ι} {a : ℤ} {w : QuantizedEnvelopingAlgebra D q}

local notation "qi" => q ^ D.symmetrizer i
local notation "S" => qCommString qi a (e D q i) w

/-- `[N + 1] [N choose m] = [N + 1 choose m + 1] [m + 1]`. -/
private theorem quantumInteger_mul_quantumBinomial {p : K} (hfac : ∀ n, quantumFactorial p n ≠ 0)
    {N m : ℕ} (hm : m ≤ N) : quantumInteger p ((N + 1 : ℕ) : ℤ) * quantumBinomial p N m =
      quantumBinomial p (N + 1) (m + 1) * quantumInteger p ((m + 1 : ℕ) : ℤ) := by
  rw [quantumBinomial_eq_div (hfac _) hm, quantumBinomial_eq_div (hfac _) (by omega),
    quantumFactorial_succ, quantumFactorial_succ _ m, show N + 1 - (m + 1) = N - m by omega]
  have h2 := quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero (hfac (m + 1))
  have h3 := hfac m
  have h4 := hfac (N - m)
  push_cast
  field_simp

/-- The scalar identity adding the two halves of the recursion for
`quantumDividedPower_f_mul_qCommString`. -/
private theorem zpow_mul_quantumInteger_add {p : K} (hp : p ≠ 0) {b m : ℕ} (hm : m ≤ b) :
    p ^ ((m : ℤ) * (b - m)) * quantumInteger p ((b + 1 - m : ℕ) : ℤ) +
        p ^ (((m : ℤ) + 1) * (b + 1 - m)) * quantumInteger p (m : ℤ) =
      quantumInteger p ((b : ℤ) + 1) * p ^ ((m : ℤ) * ((b + 1 : ℕ) - m)) := by
  have hadd := quantumInteger_add p ((b + 1 - m : ℕ) : ℤ) (m : ℤ)
  have hcast : ((b + 1 - m : ℕ) : ℤ) = b + 1 - m := by omega
  rw [show ((b + 1 - m : ℕ) : ℤ) + (m : ℤ) = (b : ℤ) + 1 by omega, hcast] at hadd
  rw [hadd, hcast]
  have e1 : p ^ ((m : ℤ) * (b - m)) = p ^ (-(m : ℤ)) * p ^ ((m : ℤ) * ((b + 1 : ℕ) - m)) := by
    rw [← zpow_add₀ hp]; congr 1; push_cast; ring
  have e2 : p ^ (((m : ℤ) + 1) * (b + 1 - m)) =
      p ^ ((b : ℤ) + 1 - m) * p ^ ((m : ℤ) * ((b + 1 : ℕ) - m)) := by
    rw [← zpow_add₀ hp]; congr 1; push_cast; ring
  rw [e1, e2]
  ring

/-- The coefficients in the recursion for `quantumDividedPower_f_mul_qCommString`. -/
private theorem coeff_add {p : K} (hp : p ≠ 0) (b m : ℕ) (c : K) :
    (if m ≤ b then p ^ ((m : ℤ) * (b - m)) * c * quantumInteger p ((b + 1 - m : ℕ) : ℤ) else 0) +
        (if m ≤ b + 1 then p ^ (((m : ℤ) + 1) * (b + 1 - m)) * c * quantumInteger p (m : ℤ)
          else 0) =
      if m ≤ b + 1 then quantumInteger p ((b : ℤ) + 1) *
        (p ^ ((m : ℤ) * ((b + 1 : ℕ) - m)) * c) else 0 := by
  rcases lt_trichotomy m (b + 1) with hm | rfl | hm
  · rw [ite_eq_left (by omega), ite_eq_left hm.le, ite_eq_left hm.le, ← mul_assoc,
      ← zpow_mul_quantumInteger_add hp (by omega : m ≤ b)]
    ring
  · simp [mul_comm]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- `Fᵢ Fᵢ^(b-m) Kᵢ^(-m) = [b + 1 - m] Fᵢ^(b+1-m) Kᵢ^(-m)`. -/
private theorem f_mul_quantumDividedPower_f_mul (hfac : ∀ n, quantumFactorial qi n ≠ 0) {b m : ℕ}
    (hm : m ≤ b) :
    f D q i * (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ m) =
      quantumInteger qi ((b + 1 - m : ℕ) : ℤ) •
        (quantumDividedPower qi (f D q i) (b + 1 - m) * simpleKInv D q i ^ m) := by
  rw [← mul_assoc, mul_quantumDividedPower_self _ (hfac _), smul_mul_assoc,
    show b - m + 1 = b + 1 - m by omega]
  congr 2
  omega

/-- `Fᵢ` times the term `m < t` of `quantumDividedPower_f_mul_qCommString`, `t = m + s + 1`. -/
private theorem f_mul_qCommString_mul {R : ℕ} (hF : w * f D q i = f D q i * w)
    (hK : simpleK D q i * w = qi ^ (-R : ℤ) • (w * simpleK D q i))
    (hfac : ∀ n, quantumFactorial qi n ≠ 0) {b m s : ℕ} (hmb : m ≤ b) (hsR : m + s + 1 ≤ R) :
    f D q i * ((qi ^ ((m : ℤ) * (b - m)) * quantumBinomial qi (R - (s + 1)) m) •
        (qCommString qi (-R) (e D q i) w (s + 1) *
          (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ m))) =
      (qi ^ ((m : ℤ) * (b - m)) * quantumBinomial qi (R - (s + 1)) m *
          quantumInteger qi ((b + 1 - m : ℕ) : ℤ)) •
        (qCommString qi (-R) (e D q i) w (s + 1) *
          (quantumDividedPower qi (f D q i) (b + 1 - m) * simpleKInv D q i ^ m)) +
      (qi ^ (((m + 1 : ℕ) + 1 : ℤ) * (b + 1 - (m + 1 : ℕ))) * quantumBinomial qi (R - s) (m + 1) *
          quantumInteger qi ((m + 1 : ℕ) : ℤ)) •
        (qCommString qi (-R) (e D q i) w s *
          (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ (m + 1))) := by
  have hqi : qi ≠ 0 := ne_zero_of_quantumFactorial_ne_zero one_ne_zero (hfac 1)
  have hKF : simpleKInv D q i * quantumDividedPower qi (f D q i) (b - m) =
      qi ^ (2 * (b - m) : ℤ) • (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i) := by
    rw [mul_quantumDividedPower_of_mul_eq_smul_mul qi (simpleKInv_mul_f D q i i) _,
      D.cartan_apply_self, ← zpow_natCast, ← zpow_mul, Nat.cast_sub hmb]
  have hmove : f D q i * qCommString qi (-R) (e D q i) w (s + 1) =
      qCommString qi (-R) (e D q i) w (s + 1) * f D q i +
        quantumInteger qi ((R - s : ℕ) : ℤ) •
          (qCommString qi (-R) (e D q i) w s * simpleKInv D q i) := by
    have hstr := qCommString_succ_mul_f_sub hF hK s (hfac _)
    rw [neg_neg, neg_smul, sub_eq_iff_eq_add] at hstr
    rw [hstr, Nat.cast_sub (by omega)]
    abel
  have hbin : quantumInteger qi ((R - s : ℕ) : ℤ) * quantumBinomial qi (R - (s + 1)) m =
      quantumBinomial qi (R - s) (m + 1) * quantumInteger qi ((m + 1 : ℕ) : ℤ) := by
    rw [show R - s = R - (s + 1) + 1 by omega]
    exact quantumInteger_mul_quantumBinomial hfac (by omega)
  rw [mul_smul_comm, ← mul_assoc, hmove, add_mul, mul_assoc,
    f_mul_quantumDividedPower_f_mul hfac hmb, mul_smul_comm, smul_mul_assoc,
    mul_assoc _ (simpleKInv D q i), ← mul_assoc (simpleKInv D q i), hKF, smul_mul_assoc,
    mul_assoc _ (simpleKInv D q i), ← pow_succ', mul_smul_comm, smul_add, smul_smul, smul_smul,
    smul_smul]
  congr 2
  rw [mul_assoc (qi ^ _) (quantumBinomial _ _ _) (quantumInteger _ ((m + 1 : ℕ) : ℤ)), ← hbin,
    show (((m + 1 : ℕ) : ℤ) + 1) * (b + 1 - (m + 1 : ℕ)) =
      (m : ℤ) * (b - m) + 2 * (b - m) by push_cast; ring, zpow_add₀ hqi]
  ring

/-- `Fᵢ` times the term `m` of `quantumDividedPower_f_mul_qCommString`. -/
private theorem f_mul_term {R : ℕ} (hF : w * f D q i = f D q i * w)
    (hK : simpleK D q i * w = qi ^ (-R : ℤ) • (w * simpleK D q i))
    (hfac : ∀ n, quantumFactorial qi n ≠ 0) {b m t : ℕ} (hmb : m ≤ b) (hm : m ≤ t) (ht : t ≤ R) :
    f D q i * ((qi ^ ((m : ℤ) * (b - m)) * quantumBinomial qi (R - (t - m)) m) •
        (qCommString qi (-R) (e D q i) w (t - m) *
          (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ m))) =
      (qi ^ ((m : ℤ) * (b - m)) * quantumBinomial qi (R - (t - m)) m *
          quantumInteger qi ((b + 1 - m : ℕ) : ℤ)) •
        (qCommString qi (-R) (e D q i) w (t - m) *
          (quantumDividedPower qi (f D q i) (b + 1 - m) * simpleKInv D q i ^ m)) +
      if m < t then (qi ^ (((m + 1 : ℕ) + 1 : ℤ) * (b + 1 - (m + 1 : ℕ))) *
          quantumBinomial qi (R - (t - (m + 1))) (m + 1) * quantumInteger qi ((m + 1 : ℕ) : ℤ)) •
        (qCommString qi (-R) (e D q i) w (t - (m + 1)) *
          (quantumDividedPower qi (f D q i) (b + 1 - (m + 1)) * simpleKInv D q i ^ (m + 1)))
      else 0 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hlt
  · rw [ite_eq_right (lt_irrefl _), add_zero, Nat.sub_self, qCommString_zero, mul_smul_comm,
      ← mul_assoc, ← hF, mul_assoc, f_mul_quantumDividedPower_f_mul hfac hmb, mul_smul_comm,
      smul_smul]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [ite_eq_left hlt, show m + s + 1 - m = s + 1 by omega,
      show m + s + 1 - (m + 1) = s by omega, show b + 1 - (m + 1) = b - m by omega]
    exact f_mul_qCommString_mul hF hK hfac hmb ht

/-- Left multiplication of a string term by a divided power of `Fᵢ`, in weight `a = -R` and for
`t ≤ R`: `Fᵢ^(b) s_t = ∑_m qᵢ^(m(b-m)) [R-t+m choose m] s_(t-m) Fᵢ^(b-m) Kᵢ^(-m)`, the sum over
the `m ≤ b, t`. -/
theorem quantumDividedPower_f_mul_qCommString {R : ℕ} (hF : w * f D q i = f D q i * w)
    (hK : simpleK D q i * w = qi ^ (-R : ℤ) • (w * simpleK D q i))
    (hfac : ∀ n, quantumFactorial qi n ≠ 0) (b : ℕ) {t : ℕ} (ht : t ≤ R) :
    quantumDividedPower qi (f D q i) b * qCommString qi (-R) (e D q i) w t =
      ∑ m ∈ range (t + 1), if m ≤ b then
        (qi ^ ((m : ℤ) * (b - m)) * quantumBinomial qi (R - (t - m)) m) •
          (qCommString qi (-R) (e D q i) w (t - m) *
            (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ m)) else 0 := by
  have hqi : qi ≠ 0 := ne_zero_of_quantumFactorial_ne_zero one_ne_zero (hfac 1)
  induction b with
  | zero =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro m _ hm
      rw [ite_eq_right (by omega)]
  | succ b ih =>
    have h1 : quantumInteger qi ((b : ℤ) + 1) ≠ 0 :=
      quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero (hfac (b + 1))
    refine smul_right_injective _ h1 ?_
    simp only
    let P : ℕ → QuantizedEnvelopingAlgebra D q := fun m =>
      qCommString qi (-R) (e D q i) w (t - m) *
        (quantumDividedPower qi (f D q i) (b + 1 - m) * simpleKInv D q i ^ m)
    -- the two halves of the recursion
    let g₁ : ℕ → QuantizedEnvelopingAlgebra D q := fun m => (if m ≤ b then
      qi ^ ((m : ℤ) * (b - m)) * quantumBinomial qi (R - (t - m)) m *
        quantumInteger qi ((b + 1 - m : ℕ) : ℤ) else 0) • P m
    let g₂ : ℕ → QuantizedEnvelopingAlgebra D q := fun m => (if m ≤ b + 1 then
      qi ^ (((m : ℤ) + 1) * (b + 1 - m)) * quantumBinomial qi (R - (t - m)) m *
        quantumInteger qi (m : ℤ) else 0) • P m
    have hstep (m : ℕ) (hm : m ∈ range (t + 1)) :
        f D q i * (if m ≤ b then
          (qi ^ ((m : ℤ) * (b - m)) * quantumBinomial qi (R - (t - m)) m) •
            (qCommString qi (-R) (e D q i) w (t - m) *
              (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ m)) else 0) =
        g₁ m + if m < t then g₂ (m + 1) else 0 := by
      have hm : m ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hm)
      by_cases hmb : m ≤ b
      swap
      · simp [g₁, g₂, hmb]
      simp only [g₁, g₂, P, ite_eq_left hmb, ite_eq_left (show m + 1 ≤ b + 1 by omega)]
      exact f_mul_term hF hK hfac hmb hm ht
    have hg₂ : g₂ 0 = 0 := by simp [g₂]
    have hshift : ∑ m ∈ range (t + 1), (if m < t then g₂ (m + 1) else 0) =
        ∑ m ∈ range (t + 1), g₂ m := by
      rw [sum_range_succ, ite_eq_right (lt_irrefl _), add_zero, sum_range_succ', hg₂, add_zero]
      exact sum_congr rfl fun m hm => ite_eq_left (mem_range.mp hm)
    rw [← smul_mul_assoc, ← mul_quantumDividedPower_self _ (hfac _), mul_assoc, ih, mul_sum,
      sum_congr rfl hstep, sum_add_distrib, hshift, ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [g₁, g₂]
    rw [← add_smul, coeff_add hqi, ite_smul, zero_smul, smul_ite, smul_zero, smul_smul]

end QuantizedEnvelopingAlgebra

end TauCeti
