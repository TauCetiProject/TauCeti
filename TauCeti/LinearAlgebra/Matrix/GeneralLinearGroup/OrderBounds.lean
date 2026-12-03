/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Lower bounds for the order of `GL_n(𝔽_q)` and character degree ratios

Elementary lower bounds on `∏_{i = 1}^{m} (1 - q^{-i})`, the order of `GL_n(F)` over a finite
field `F` of cardinality `q`, and the Plancherel-weight ratio `d² / |GL_n(F)|` of Green and
Deligne–Lusztig character degrees.

## Main results

* `TauCeti.sub_mul_pow_mul_prod_le_mul_prod`: `(q - m) * q ^ m * ∏ i < m, q ^ i ≤
  q * ∏ i < m, (q ^ (i + 1) - 1)` for `1 ≤ q`.
* `TauCeti.one_sub_div_le_prod_one_sub_inv_pow`: `1 - m / q ≤ ∏ i < m, (1 - (q ^ (i + 1))⁻¹)`.
* `TauCeti.one_sub_div_mul_pow_le_natCard_GL`: `(1 - |n| / q) * q ^ (|n| ^ 2) ≤ |GL n F|`.
* `TauCeti.one_sub_div_div_pow_le_sq_div_natCard_GL`: `(1 - |n| / q) / q ^ |n| ≤ d² / |GL n F|`.
* `TauCeti.one_sub_div_div_pow_le_div_natCard_GL_mul_star`: complex-order version of the above.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc.
  **80** (1955), 402–447.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic PBC), `src/Lib/LocalGL/Green/TauFunctions.lean` (`sub_mul_pow_mul_prod_le_mul_prod`
  and the degree-ratio inequality of `New.labelChar_degree_bounds`), generalized from `ℝ` and
  `1 < q` to arbitrary strictly ordered commutative rings/fields with `1 ≤ q`.
-/

public section

namespace TauCeti

/-- For `1 ≤ q` in a strictly ordered commutative ring and `m : ℕ`,
`(q - m) * q ^ m * ∏ i < m, q ^ i ≤ q * ∏ i < m, (q ^ (i + 1) - 1)`. -/
theorem sub_mul_pow_mul_prod_le_mul_prod {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {q : R} (hq : 1 ≤ q) (m : ℕ) :
    (q - m) * q ^ m * ∏ i ∈ Finset.range m, q ^ i ≤
      q * ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hq0 : 0 ≤ q := zero_le_one.trans hq
    have h_key : (q - (m + 1 : ℕ)) * q ^ (m + 1) ≤ (q - m) * (q ^ (m + 1) - 1) := by
      push_cast; nlinarith [le_self_pow₀ hq m.add_one_ne_zero, (Nat.cast_nonneg m : (0 : R) ≤ m)]
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc (q - ↑(m + 1)) * q ^ (m + 1) * ((∏ i ∈ Finset.range m, q ^ i) * q ^ m)
        ≤ (q - ↑m) * (q ^ (m + 1) - 1) * ((∏ i ∈ Finset.range m, q ^ i) * q ^ m) :=
          mul_le_mul_of_nonneg_right h_key
            (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _) (pow_nonneg hq0 m))
      _ = (q - ↑m) * q ^ m * (∏ i ∈ Finset.range m, q ^ i) * (q ^ (m + 1) - 1) := by ring
      _ ≤ q * (∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1) :=
          mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (one_le_pow₀ hq))
      _ = q * ((∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1)) := by ring

/-- For `1 ≤ q` in a strictly ordered field and `m : ℕ`,
`1 - m / q ≤ ∏ i ∈ Finset.range m, (1 - (q ^ (i + 1))⁻¹)`. -/
theorem one_sub_div_le_prod_one_sub_inv_pow {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hq : 1 ≤ q) (m : ℕ) :
    1 - (m : K) / q ≤ ∏ i ∈ Finset.range m, (1 - (q ^ (i + 1))⁻¹) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have h_eq : (∏ i ∈ Finset.range m, (1 - (q ^ (i + 1))⁻¹)) =
      (∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) / (q ^ m * ∏ i ∈ Finset.range m, q ^ i) := by
    rw [Finset.prod_congr rfl fun i _ ↦ (by rw [pow_succ']; field_simp :
          1 - (q ^ (i + 1))⁻¹ = (q ^ (i + 1) - 1) / (q * q ^ i)),
      Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [h_eq, le_div_iff₀ (mul_pos (pow_pos hq_pos m) (Finset.prod_pos fun _ _ ↦ pow_pos hq_pos _))]
  have h_lhs : (1 - (m : K) / q) * (q ^ m * ∏ i ∈ Finset.range m, q ^ i) * q =
      (q - m) * q ^ m * ∏ i ∈ Finset.range m, q ^ i := by field_simp
  exact le_of_mul_le_mul_right (by
    rw [h_lhs, mul_comm _ q]; exact sub_mul_pow_mul_prod_le_mul_prod hq m) hq_pos

/-- Lower bound for the order of `GL n F` over a finite field `F` of cardinality `q`:
`(1 - |n| / q) * q ^ (|n| ^ 2) ≤ |GL n F|`. -/
theorem one_sub_div_mul_pow_le_natCard_GL {F K n : Type*} [Field F] [Finite F]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype n] [DecidableEq n] :
    (1 - (Fintype.card n : K) / Nat.card F) * (Nat.card F : K) ^ (Fintype.card n ^ 2) ≤
      (Nat.card (GL n F) : K) := by
  set r : ℕ := Fintype.card n
  set q : K := (Nat.card F : K)
  have hq_nat : 1 < Nat.card F := Finite.one_lt_card
  have hq : 1 ≤ q := Nat.one_le_cast.mpr hq_nat.le
  have h_gl : (Nat.card (GL n F) : K) =
      q ^ r.choose 2 * ∏ i ∈ Finset.range r, (q ^ (i + 1) - 1) := by
    rw [Nat.card_congr (Units.mapEquiv
      (Matrix.reindexAlgEquiv F F (Fintype.equivFin n)).toMulEquiv).toEquiv, natCard_GL_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
      rw [Nat.cast_sub (one_le_pow₀ hq_nat.le), Nat.cast_pow, Nat.cast_one])
  have h_exp : r ^ 2 = r.choose 2 + r + r.choose 2 := by
    have h2 : 2 * r.choose 2 + r = r ^ 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd, sq]
      cases r <;> simp [Nat.mul_add, Nat.add_mul]
    omega
  have h_pow : ∏ i ∈ Finset.range r, q ^ (i + 1) = q ^ (r.choose 2 + r) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_range_id,
      Nat.choose_two_right, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  refine (mul_le_mul_of_nonneg_right (one_sub_div_le_prod_one_sub_inv_pow hq r)
    (pow_nonneg (zero_le_one.trans hq) _)).trans_eq ?_
  rw [h_gl, h_exp, pow_add _ (r.choose 2 + r), mul_comm (q ^ (r.choose 2 + r)),
    ← mul_assoc, mul_right_comm, ← h_pow, ← Finset.prod_mul_distrib, mul_comm]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by field_simp)

/-- **Degree-ratio lower bound for `GL n F`** in a strictly ordered field `K`. If `d, B : K`
satisfy `0 < B ≤ q ^ |n|` and `d * q ^ (|n|.choose 2) * B = |GL n F|`, then `0 ≤ d` and
`(1 - |n| / q) / q ^ |n| ≤ d ^ 2 / |GL n F|`. -/
theorem one_sub_div_div_pow_le_sq_div_natCard_GL {F K n : Type*} [Field F] [Finite F]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype n] [DecidableEq n]
    {d B : K} (hB_pos : 0 < B) (hB_le : B ≤ (Nat.card F : K) ^ Fintype.card n)
    (hd : d * (Nat.card F : K) ^ (Fintype.card n).choose 2 * B = Nat.card (GL n F)) :
    0 ≤ d ∧
      (1 - (Fintype.card n : K) / Nat.card F) / (Nat.card F : K) ^ Fintype.card n ≤
        d ^ 2 / Nat.card (GL n F) := by
  set r : ℕ := Fintype.card n
  set q : K := (Nat.card F : K)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (Finite.one_lt_card (α := F)).ne_bot.bot_lt
  have hG_pos : (0 : K) < Nat.card (GL n F) := Nat.cast_pos.mpr Nat.card_pos
  have hd_eq : d = (Nat.card (GL n F) : K) / (q ^ r.choose 2 * B) :=
    (eq_div_iff (mul_pos (pow_pos hq_pos _) hB_pos).ne').mpr (by linarith)
  refine ⟨by rw [hd_eq]; exact div_nonneg hG_pos.le (mul_pos (pow_pos hq_pos _) hB_pos).le, ?_⟩
  have h_exp : 2 * r.choose 2 + 2 * r = r ^ 2 + r := by
    have h2 : 2 * r.choose 2 + r = r ^ 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd, sq]
      cases r <;> simp [Nat.mul_add, Nat.add_mul]
    omega
  have h_denom : q ^ (2 * r.choose 2) * B ^ 2 ≤ q ^ (r ^ 2 + r) := by
    have h_B2 : B ^ 2 ≤ q ^ (2 * r) := by
      rw [pow_mul', sq, sq]; exact mul_le_mul hB_le hB_le hB_pos.le (pow_nonneg hq_pos.le r)
    rw [← h_exp, pow_add]; exact mul_le_mul_of_nonneg_left h_B2 (pow_nonneg hq_pos.le _)
  calc (1 - (r : K) / q) / q ^ r
      = (1 - (r : K) / q) * q ^ (r ^ 2) / q ^ (r ^ 2 + r) := by
        rw [pow_add, mul_comm (q ^ (r ^ 2)), mul_div_mul_right _ _ (pow_pos hq_pos _).ne']
    _ ≤ (Nat.card (GL n F) : K) / q ^ (r ^ 2 + r) :=
        div_le_div_of_nonneg_right one_sub_div_mul_pow_le_natCard_GL (pow_pos hq_pos _).le
    _ ≤ (Nat.card (GL n F) : K) / (q ^ (2 * r.choose 2) * B ^ 2) :=
        div_le_div_of_nonneg_left hG_pos.le (mul_pos (pow_pos hq_pos _) (pow_pos hB_pos 2)) h_denom
    _ = d ^ 2 / (Nat.card (GL n F) : K) := by rw [hd_eq, mul_comm 2, pow_mul]; field_simp

open scoped ComplexOrder in
/-- **Complex degree-ratio lower bound for `GL n F`.** If `d : ℂ` and `B : ℝ` satisfy
`0 < B ≤ q ^ |n|` and `d * q ^ (|n|.choose 2) * B = |GL n F|`, then `0 ≤ d.re` and
`((1 - |n| / q) / q ^ |n| : ℝ) ≤ d / |GL n F| * star d` in the partial order on `ℂ`. -/
theorem one_sub_div_div_pow_le_div_natCard_GL_mul_star {F n : Type*} [Field F] [Finite F]
    [Fintype n] [DecidableEq n] {d : ℂ} {B : ℝ} (hB_pos : 0 < B)
    (hB_le : B ≤ (Nat.card F : ℝ) ^ Fintype.card n)
    (hd : d * (Nat.card F : ℂ) ^ (Fintype.card n).choose 2 * (B : ℂ) = Nat.card (GL n F)) :
    0 ≤ d.re ∧
      (((1 - (Fintype.card n : ℝ) / Nat.card F) / (Nat.card F : ℝ) ^ Fintype.card n : ℝ) : ℂ) ≤
        d / Nat.card (GL n F) * star d := by
  set v : ℝ := (Nat.card (GL n F) : ℝ) / ((Nat.card F : ℝ) ^ (Fintype.card n).choose 2 * B)
  have hq_pos : (0 : ℝ) < Nat.card F := Nat.cast_pos.mpr (Finite.one_lt_card (α := F)).ne_bot.bot_lt
  have h_denom_ne : ((Nat.card F : ℂ) ^ (Fintype.card n).choose 2 * (B : ℂ)) ≠ 0 := by
    exact_mod_cast (mul_pos (pow_pos hq_pos _) hB_pos).ne'
  have hd_eq : d = (v : ℂ) := by
    simpa [v] using (eq_div_iff h_denom_ne).mpr (by simpa only [mul_assoc] using hd)
  have hv_eq : v * (Nat.card F : ℝ) ^ (Fintype.card n).choose 2 * B = Nat.card (GL n F) := by
    dsimp only [v]; field_simp
  obtain ⟨hv_nonneg, hv_bound⟩ := one_sub_div_div_pow_le_sq_div_natCard_GL hB_pos hB_le hv_eq
  have h_rhs : (v : ℂ) / (Nat.card (GL n F) : ℂ) * star (v : ℂ) =
      ((v ^ 2 / (Nat.card (GL n F) : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal, sq]; push_cast; ring
  rw [hd_eq, h_rhs]; exact ⟨by simpa using hv_nonneg, Complex.real_le_real.mpr hv_bound⟩

end TauCeti
