/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString
import Mathlib.Tactic
import TauCeti.Algebra.Algebra.Basic

/-!
# The `q`-commutator string of a weight vector under `Eᵢ`

Let `w` be an element of the quantized enveloping algebra of weight `a` for `Kᵢ`, and let
`s_t = qCommString qᵢ a Eᵢ w t` be the terms of its string under `Eᵢ`. Then `s_t` has weight
`a + 2t` for `Kᵢ`. If `w` commutes with `Fᵢ` and `[r + 1]ᵢ! ≠ 0`, then
`[s_(r+1), Fᵢ] = -[-a - r]ᵢ s_r Kᵢ⁻¹`.

Let `w` commute with `Fᵢ` and have weight `a = -R ≤ 0`. When `[b]ᵢ!` and `[t]ᵢ!` are nonzero and
`t ≤ R`, this file expands `Fᵢ^(b) s_t` in the products `s_(t-m) Fᵢ^(b-m) Kᵢ^(-m)`. The matching
expansion of `Eᵢ^(c) w` in the products
`s_t Eᵢ^(c-t)`, for `[c]ᵢ! ≠ 0`, holds in any algebra and is
`TauCeti.quantumDividedPower_mul_eq_sum_qCommString`.

The expansions describe `s_0, …, s_R` as a string for the adjoint action of `Eᵢ` and `Fᵢ`. They are
meant for Lusztig's operators on type-1 modules: with `w = Eⱼ^(m)` for `j ≠ i`, and with
`w = Fᵢ^(m)`, they are used to show that these operators intertwine the braid automorphisms.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.simpleK_mul_qCommString`,
  `TauCeti.QuantizedEnvelopingAlgebra.simpleKInv_mul_qCommString`: the weights of `s_r`.
* `TauCeti.QuantizedEnvelopingAlgebra.qCommString_succ_mul_f_sub`: the commutator of `s_(r+1)` and
  `Fᵢ`, when `[r + 1]ᵢ! ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_f_mul_qCommString`: the expansion of
  `Fᵢ^(b) s_t`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5 (the braid operators on integrable modules) and Chapter 37 (the braid automorphisms,
  whose values on the generators and their divided powers are the strings `s_R`).
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Finset

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i : ι} {a : ℤ} {w : QuantizedEnvelopingAlgebra D q}

local notation "qi" => q ^ D.symmetrizer i
local notation "S" => qCommString qi a (e D q i) w

/-! ### Weights, and the commutator with `Fᵢ` -/

/-- If `w` has weight `a` for `Kᵢ`, then `s_r` has weight `a + 2r` for `Kᵢ`. -/
theorem simpleK_mul_qCommString (hK : simpleK D q i * w = qi ^ a • (w * simpleK D q i)) (r : ℕ) :
    simpleK D q i * S r = qi ^ (a + 2 * r) • (S r * simpleK D q i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · -- For `q = 0` the relation `Kᵢ Eᵢ = qᵢ² Eᵢ Kᵢ` gives `Eᵢ = 0`, so `s_r = 0` for `r ≠ 0`.
    have he : e D (0 : K) i = 0 := by
      have h := simpleK_mul_e D (0 : K) i i
      rw [D.cartan_apply_self, zero_pow (D.symmetrizer_pos i).ne', zero_zpow _ two_ne_zero,
        zero_smul] at h
      rw [← simpleKInv_mul_simpleK_assoc D (0 : K) i (e D (0 : K) i), h, mul_zero]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simpa using hK
    · have hS : qCommString ((0 : K) ^ D.symmetrizer i) a (e D (0 : K) i) w r = 0 := by
        rw [qCommString_def, he]
        refine sum_eq_zero fun t _ => ?_
        rcases eq_or_ne t 0 with rfl | ht
        · rw [quantumDividedPower_zero_elem _ (by omega : r - 0 ≠ 0), zero_mul, zero_mul, smul_zero]
        · rw [quantumDividedPower_zero_elem _ ht, mul_zero, smul_zero]
      rw [hS, mul_zero, zero_mul, smul_zero]
  have hqi : qi ≠ 0 := pow_ne_zero _ hq
  have hE (n : ℕ) : simpleK D q i * quantumDividedPower qi (e D q i) n =
      qi ^ (2 * n : ℤ) • (quantumDividedPower qi (e D q i) n * simpleK D q i) := by
    rw [mul_quantumDividedPower_of_mul_eq_smul_mul qi (simpleK_mul_e D q i i) n,
      D.cartan_apply_self, ← zpow_natCast, ← zpow_mul]
  rw [qCommString_def, mul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun t ht => ?_
  have ht : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
  rw [mul_smul_comm, smul_mul_assoc, smul_comm (qi ^ (a + 2 * r))]
  congr 1
  rw [mul_mul_of_mul_eq_smul_mul (mul_mul_of_mul_eq_smul_mul (hE (r - t)) hK) (hE t),
    ← zpow_add₀ hqi, ← zpow_add₀ hqi]
  congr 2
  push_cast [Nat.cast_sub ht]
  ring

/-- If `w` has weight `a` for `Kᵢ`, then `s_r` has weight `-(a + 2r)` for `Kᵢ⁻¹`. -/
theorem simpleKInv_mul_qCommString (hK : simpleK D q i * w = qi ^ a • (w * simpleK D q i))
    (r : ℕ) : simpleKInv D q i * S r = qi ^ (-(a + 2 * r)) • (S r * simpleKInv D q i) := by
  have h := congrArg (simpleKInv D q i * · * simpleKInv D q i) (simpleK_mul_qCommString hK r)
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, simpleKInv_mul_simpleK_assoc,
    simpleK_mul_simpleKInv, mul_one] at h
  by_cases h0 : qi ^ (a + 2 * r) = 0
  · have hS : S r = 0 := by
      rw [← mul_one (S r), ← simpleKInv_mul_simpleK D q i, ← mul_assoc, h, h0, zero_smul, zero_mul]
    rw [hS, mul_zero, zero_mul, smul_zero]
  · rw [h, smul_smul, zpow_neg, inv_mul_cancel₀ h0, one_smul]

/-- One step of the recursion for `qCommString_succ_mul_f_sub`: if `[s_r, Fᵢ] = -[-a-r+1] y Kᵢ⁻¹`
and the twisted commutator of `Eᵢ` with `y` is `[r] s_r`, then
`[s_(r+1), Fᵢ] = -[-a-r] s_r Kᵢ⁻¹`. -/
private theorem qCommString_succ_mul_f_sub_step
    (hK : simpleK D q i * w = qi ^ a • (w * simpleK D q i)) (r : ℕ)
    (hr : quantumFactorial qi (r + 1) ≠ 0) (y : QuantizedEnvelopingAlgebra D q)
    (hδ : S r * f D q i - f D q i * S r =
      -quantumInteger qi (-a - r + 1) • (y * simpleKInv D q i))
    (hy : e D q i * y - qi ^ (a + 2 * r - 2) • (y * e D q i) = quantumInteger qi r • S r) :
    S (r + 1) * f D q i - f D q i * S (r + 1) =
      -quantumInteger qi (-a - r) • (S r * simpleKInv D q i) := by
  have hqi : qi ≠ 0 := ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero r) hr
  have hKE : simpleKInv D q i * e D q i = qi ^ (-2 : ℤ) • (e D q i * simpleKInv D q i) := by
    rw [simpleKInv_mul_e, D.cartan_apply_self]
  have hcomm : (e D q i * f D q i - f D q i * e D q i) * S r -
      qi ^ (a + 2 * r) • (S r * (e D q i * f D q i - f D q i * e D q i)) =
      quantumInteger qi (a + 2 * r) • (S r * simpleKInv D q i) := by
    rw [e_mul_f_sub_f_mul_e_self, quantumInteger_def]
    simp only [smul_mul_assoc, sub_mul, mul_sub, mul_smul_comm, simpleK_mul_qCommString hK,
      simpleKInv_mul_qCommString hK, zpow_neg]
    module
  have h1 : quantumInteger qi ((r : ℤ) + 1) ≠ 0 :=
    quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr
  have hraise := mul_qCommString_sub (a := a) (e D q i) w hr
  have hw : qi ^ (a + 2 * r) * qi ^ (-2 : ℤ) = qi ^ (a + 2 * r - 2) := by
    rw [← zpow_add₀ hqi]; ring_nf
  have hB : e D q i * (S r * f D q i - f D q i * S r) -
      qi ^ (a + 2 * r) • ((S r * f D q i - f D q i * S r) * e D q i) =
      -(quantumInteger qi (-a - r + 1) * quantumInteger qi r) • (S r * simpleKInv D q i) := by
    have hy' := congrArg (· * simpleKInv D q i) hy
    simp only [sub_mul, smul_mul_assoc, ← hw, ← smul_smul] at hy'
    rw [hδ, smul_mul_assoc, mul_smul_comm, mul_assoc y, hKE, mul_smul_comm, ← mul_assoc,
      ← mul_assoc]
    linear_combination (norm := module) (-quantumInteger qi (-a - r + 1)) • hy'
  have hsub := quantumInteger_sub qi r (-a - r)
  rw [show (r : ℤ) - (-a - r) = a + 2 * r by ring] at hsub
  refine smul_right_injective _ h1 ?_
  simp only
  rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← hraise, commutator_twistedComm_left,
    hcomm, hB, hsub, smul_smul]
  module

/-- The commutator of a string term with `Fᵢ`: if `w` commutes with `Fᵢ` and has weight `a` for
`Kᵢ`, and `[r+1]ᵢ! ≠ 0`, then `[s_(r+1), Fᵢ] = -[-a-r]ᵢ s_r Kᵢ⁻¹`. -/
theorem qCommString_succ_mul_f_sub (hF : w * f D q i = f D q i * w)
    (hK : simpleK D q i * w = qi ^ a • (w * simpleK D q i)) (r : ℕ)
    (hr : quantumFactorial qi (r + 1) ≠ 0) :
    S (r + 1) * f D q i - f D q i * S (r + 1) =
      -quantumInteger qi (-a - r) • (S r * simpleKInv D q i) := by
  induction r with
  | zero =>
    refine qCommString_succ_mul_f_sub_step hK 0 hr 0 ?_ ?_
    · rw [qCommString_zero, hF, sub_self, zero_mul, smul_zero]
    · simp
  | succ r ih =>
    refine qCommString_succ_mul_f_sub_step hK (r + 1) hr (S r) ?_ ?_
    · rw [ih (quantumFactorial_ne_zero_of_le (Nat.le_succ _) hr)]
      congr 3; push_cast; ring_nf
    · have h := mul_qCommString_sub (a := a) (e D q i) w
        (quantumFactorial_ne_zero_of_le (Nat.le_succ _) hr)
      convert h using 3
      all_goals push_cast; ring_nf

/-! ### Products with divided powers of `Fᵢ` -/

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
private theorem f_mul_quantumDividedPower_f_mul {b m : ℕ}
    (hb : quantumFactorial qi (b + 1) ≠ 0) (hm : m ≤ b) :
    f D q i * (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ m) =
      quantumInteger qi ((b + 1 - m : ℕ) : ℤ) •
        (quantumDividedPower qi (f D q i) (b + 1 - m) * simpleKInv D q i ^ m) := by
  rw [← mul_assoc, mul_quantumDividedPower_self _ (quantumFactorial_ne_zero_of_le (by omega) hb),
    smul_mul_assoc, show b - m + 1 = b + 1 - m by omega]
  congr 2
  omega

/-- `Fᵢ` times the term `m < t` of `quantumDividedPower_f_mul_qCommString`, `t = m + s + 1`. -/
private theorem f_mul_qCommString_mul {R : ℕ} (hF : w * f D q i = f D q i * w)
    (hK : simpleK D q i * w = qi ^ (-R : ℤ) • (w * simpleK D q i))
    {b m s : ℕ} (hb : quantumFactorial qi (b + 1) ≠ 0)
    (hs : quantumFactorial qi (s + 1) ≠ 0) (hmb : m ≤ b) (hsR : m + s + 1 ≤ R) :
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
  have hqi : qi ≠ 0 := ne_zero_of_quantumFactorial_ne_zero b.succ_ne_zero hb
  have hKF : simpleKInv D q i *
      (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ m) =
        qi ^ (2 * (b - m) : ℤ) •
          (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ (m + 1)) := by
    rw [← mul_assoc, mul_quantumDividedPower_of_mul_eq_smul_mul qi (simpleKInv_mul_f D q i i) _,
      D.cartan_apply_self, ← zpow_natCast, ← zpow_mul, Nat.cast_sub hmb, smul_mul_assoc, mul_assoc,
      pow_succ']
  have hmove : f D q i * qCommString qi (-R) (e D q i) w (s + 1) =
      qCommString qi (-R) (e D q i) w (s + 1) * f D q i +
        quantumInteger qi ((R - s : ℕ) : ℤ) •
          (qCommString qi (-R) (e D q i) w s * simpleKInv D q i) := by
    have hstr := qCommString_succ_mul_f_sub hF hK s hs
    rw [neg_neg, neg_smul, sub_eq_iff_eq_add] at hstr
    rw [hstr, Nat.cast_sub (by omega)]
    abel
  have hbin : quantumInteger qi ((R - s : ℕ) : ℤ) * quantumBinomial qi (R - (s + 1)) m =
      quantumBinomial qi (R - s) (m + 1) * quantumInteger qi ((m + 1 : ℕ) : ℤ) := by
    rw [show R - s = R - (s + 1) + 1 by omega]
    exact_mod_cast quantumInteger_succ_mul_quantumBinomial qi (R - (s + 1)) m
  -- move `Fᵢ` past the string term, then absorb it, or the factor `Kᵢ⁻¹` which appears
  rw [mul_smul_comm, ← mul_assoc, hmove, add_mul]
  simp only [smul_mul_assoc, mul_assoc, f_mul_quantumDividedPower_f_mul hb hmb, hKF, mul_smul_comm,
    smul_add, smul_smul]
  congr 2
  have hexp : qi ^ ((((m + 1 : ℕ) : ℤ) + 1) * (b + 1 - (m + 1 : ℕ))) =
      qi ^ ((m : ℤ) * (b - m)) * qi ^ (2 * (b - m) : ℤ) := by
    rw [← zpow_add₀ hqi]
    congr 1
    push_cast
    ring
  rw [hexp]
  linear_combination qi ^ ((m : ℤ) * (b - m)) * qi ^ (2 * (b - m) : ℤ) * hbin

/-- `Fᵢ` times the term `m` of `quantumDividedPower_f_mul_qCommString`. -/
private theorem f_mul_term {R : ℕ} (hF : w * f D q i = f D q i * w)
    (hK : simpleK D q i * w = qi ^ (-R : ℤ) • (w * simpleK D q i))
    {b m t : ℕ} (hb : quantumFactorial qi (b + 1) ≠ 0) (ht0 : quantumFactorial qi t ≠ 0)
    (hmb : m ≤ b) (hm : m ≤ t) (ht : t ≤ R) :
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
      ← mul_assoc, ← hF, mul_assoc, f_mul_quantumDividedPower_f_mul hb hmb, mul_smul_comm,
      smul_smul]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [ite_eq_left hlt, show m + s + 1 - m = s + 1 by omega,
      show m + s + 1 - (m + 1) = s by omega, show b + 1 - (m + 1) = b - m by omega]
    exact f_mul_qCommString_mul hF hK hb (quantumFactorial_ne_zero_of_le (by omega) ht0) hmb ht

/-- Left multiplication of a string term by a divided power of `Fᵢ`, in weight `a = -R`, for
`t ≤ R` and when `[b]ᵢ!` and `[t]ᵢ!` are nonzero:
`Fᵢ^(b) s_t = ∑_m qᵢ^(m(b-m)) [R-t+m choose m] s_(t-m) Fᵢ^(b-m) Kᵢ^(-m)`, the sum over the
`m ≤ b, t`. -/
theorem quantumDividedPower_f_mul_qCommString {R : ℕ} (hF : w * f D q i = f D q i * w)
    (hK : simpleK D q i * w = qi ^ (-R : ℤ) • (w * simpleK D q i))
    {b t : ℕ} (hb : quantumFactorial qi b ≠ 0) (ht0 : quantumFactorial qi t ≠ 0) (ht : t ≤ R) :
    quantumDividedPower qi (f D q i) b * qCommString qi (-R) (e D q i) w t =
      ∑ m ∈ range (t + 1), if m ≤ b then
        (qi ^ ((m : ℤ) * (b - m)) * quantumBinomial qi (R - (t - m)) m) •
          (qCommString qi (-R) (e D q i) w (t - m) *
            (quantumDividedPower qi (f D q i) (b - m) * simpleKInv D q i ^ m)) else 0 := by
  induction b with
  | zero =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro m _ hm
      rw [ite_eq_right (by omega)]
  | succ b ih =>
    have hqi : qi ≠ 0 := ne_zero_of_quantumFactorial_ne_zero b.succ_ne_zero hb
    have h1 : quantumInteger qi ((b : ℤ) + 1) ≠ 0 :=
      quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hb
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
      exact f_mul_term hF hK hb ht0 hmb hm ht
    have hg₂ : g₂ 0 = 0 := by simp [g₂]
    have hshift : ∑ m ∈ range (t + 1), (if m < t then g₂ (m + 1) else 0) =
        ∑ m ∈ range (t + 1), g₂ m := by
      rw [sum_range_succ, ite_eq_right (lt_irrefl _), add_zero, sum_range_succ', hg₂, add_zero]
      exact sum_congr rfl fun m hm => ite_eq_left (mem_range.mp hm)
    rw [← smul_mul_assoc, ← mul_quantumDividedPower_self _ hb, mul_assoc,
      ih (quantumFactorial_ne_zero_of_le b.le_succ hb), mul_sum,
      sum_congr rfl hstep, sum_add_distrib, hshift, ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [g₁, g₂]
    rw [← add_smul, coeff_add hqi, ite_smul, zero_smul, smul_ite, smul_zero, smul_smul]

end QuantizedEnvelopingAlgebra

end TauCeti
