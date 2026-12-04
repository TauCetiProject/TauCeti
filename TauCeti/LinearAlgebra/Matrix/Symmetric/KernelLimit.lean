/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.LinearAlgebra.Matrix.Symmetric.NullityLaw
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Ring.QPochhammer.Order
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# The limit of the symmetric nullity law

Let `P_q(r, n) = TauCeti.symmetricKernelLaw F r n` be the probability that a uniformly random
symmetric `r × r` matrix over a field `F` with `q` elements has a kernel of dimension `n`. As
`r → ∞` it tends to `P_q(∞, n) = ∏_{j ≥ 0} (1 - q^{-(2j+1)}) / ∏_{i=1}^{n} (qⁱ - 1)`
(`TauCeti.tendsto_symmetricKernelLaw`), and `|P_q(r, n) - P_q(∞, n)| ≤ q ^ (n + 1 - r)` for every
`r` (`TauCeti.abs_symmetricKernelLaw_sub_le`). Over the field with two elements the limiting
masses sum to one (`TauCeti.hasSum_symmetricKernelLimit`); `P_2(∞, 0) ≈ 0.41942` is the constant of
Stevenhagen's conjecture.

By the closed form `TauCeti.symmetricKernelLaw_eq_prod`, `P_q(r, n) = (x; x)_r / ((x²; x²)_h G)`
with `x = q⁻¹`, `h = ⌊(r - n) / 2⌋` and `G = ∏_{i=1}^{n} (qⁱ - 1)`. For `N ≥ r` the ratio
`(x; x)_N / ((x²; x²)_N G)` differs from it by tails of q-Pochhammer products that lie within
`x ^ r` and `(4 / 3) x^{2(h+1)}` of one. As `N → ∞` these ratios tend to `P_q(∞, n)`, because
removing the even factors from Euler's product `∏_{i ≥ 1} (1 - xⁱ)` leaves the odd ones. The
normalization over the field with two elements uses Euler's series expansion
`TauCeti.hasSum_tprod_one_sub_mul_pow` and the complementary odd product identity
`TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd`.

## References

* P. Koymans and C. Pagano, *On Stevenhagen's conjecture*, Theorem 7.13, arXiv:2201.13424v1.
* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  Proposition 2.6(e)–(f), arXiv:1009.0287v2.
-/

public section

namespace TauCeti

open Finset Filter Topology

/-- The odd Euler product divided by `∏_{i=1}^n (2^i - 1)` gives a sequence with sum one,
including the empty denominator product at `n = 0` (Koymans–Pagano, Theorem 7.13). -/
theorem hasSum_symmetricKernelLimit :
    HasSum (fun n : ℕ ↦ (∏' j : ℕ, (1 - (2 : ℝ)⁻¹ ^ (2 * j + 1))) /
      ∏ i ∈ range n, ((2 : ℝ) ^ (i + 1) - 1)) 1 := by
  let q : ℝ := (2 : ℝ)⁻¹
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hterm (n : ℕ) :
      (-1 : ℝ) ^ n * q ^ n.choose 2 * (-q) ^ n / qPochhammer q q n =
        (∏ i ∈ range n, ((2 : ℝ) ^ (i + 1) - 1))⁻¹ := by
    have hq₀ : q ≠ 0 := by norm_num [q]
    have hsum : ∑ i ∈ range n, (i + 1) = n.choose 2 + n := by
      have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [← hchoose, Nat.choose_two_right, ← sum_range_id (n + 1), sum_range_succ', add_zero]
    have hden : qPochhammer q q n =
        (∏ i ∈ range n, ((2 : ℝ) ^ (i + 1) - 1)) * q ^ (n.choose 2 + n) := by
      rw [qPochhammer_self, ← hsum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      have hpow : (2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
      simp only [q, inv_pow, sub_mul, one_mul, mul_inv_cancel₀ hpow]
    have hsign : (-1 : ℝ) ^ n * q ^ n.choose 2 * (-q) ^ n = q ^ (n.choose 2 + n) := by
      rw [mul_comm ((-1 : ℝ) ^ n), mul_assoc, ← mul_pow]
      simp only [neg_mul, one_mul, neg_neg, pow_add]
    rw [hsign, hden, div_mul_cancel_right₀ (pow_ne_zero _ hq₀)]
  have hprod : (∏' j : ℕ, (1 - (-q) * q ^ j)) = ∏' j : ℕ, (1 + q ^ (j + 1)) :=
    tprod_congr fun j ↦ by rw [neg_mul, sub_neg_eq_add, pow_succ']
  have hseries := (hasSum_tprod_one_sub_mul_pow hq (-q)).congr_fun fun n ↦ (hterm n).symm
  have h := hseries.mul_left (∏' j : ℕ, (1 - q ^ (2 * j + 1)))
  rw [hprod, mul_comm, tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq] at h
  simpa only [div_eq_mul_inv] using h

/-- An elementary estimate behind the rate of convergence of the symmetric nullity law. Let
`P, T ∈ [0, 1]` and `U ∈ (0, 1]` with `1 - T ≤ a` and `1 - U ≤ (4 / 3) w` for some
`0 ≤ w ≤ 1 / 4`. Then `P T / U` differs from `P` by at most any `b` with `a ≤ b` and `2 w ≤ b`. -/
private theorem abs_sub_mul_div_le {P T U a w b : ℝ} (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1) (hT₀ : 0 ≤ T)
    (hT₁ : T ≤ 1) (hU₀ : 0 < U) (hU₁ : U ≤ 1) (hT : 1 - T ≤ a) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 4⁻¹)
    (hU : 1 - U ≤ 4 / 3 * w) (hab : a ≤ b) (hwb : 2 * w ≤ b) : |P - P * T / U| ≤ b := by
  have hPT : P * T ≤ P * T / U := le_div_self (mul_nonneg hP₀ hT₀) hU₀ hU₁
  have hPU : P * T / U ≤ P / U :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hP₀ hT₁) hU₀.le
  have hU' : P / U - P ≤ 2 * w := by
    rw [div_sub' hU₀.ne', div_le_iff₀ hU₀]
    nlinarith [mul_nonneg hw₀ (sub_nonneg.2 hP₁), mul_nonneg (sub_nonneg.2 hU₁) (sub_nonneg.2 hP₁)]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hP₀ (sub_nonneg.2 hT₁)]

/-- For `0 < x < 1` and `G ≠ 0`, the ratios `(x; x)_N / ((x²; x²)_N G)` tend to
`∏_{j ≥ 0} (1 - x^{2j+1}) / G`: removing the even factors from `∏_{i ≥ 1} (1 - xⁱ)` leaves the
odd ones. -/
private theorem tendsto_qPochhammer_div_qPochhammer_sq {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    {G : ℝ} (hG : G ≠ 0) :
    Tendsto (fun N ↦ qPochhammer x x N / (qPochhammer (x ^ 2) (x ^ 2) N * G)) atTop
      (𝓝 ((∏' j : ℕ, (1 - x ^ (2 * j + 1))) / G)) := by
  have hxn : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx₀.le]
  have hyn : ‖x ^ 2‖ < 1 := norm_pow_lt_one hxn two_ne_zero
  have hE : ∏' i : ℕ, (1 - x ^ 2 * (x ^ 2) ^ i) ≠ 0 := by
    simpa only [← pow_succ'] using tprod_one_sub_pow_ne_zero hyn
  have hL : (∏' j : ℕ, (1 - x ^ (2 * j + 1))) / G =
      (∏' i : ℕ, (1 - x * x ^ i)) / ((∏' i : ℕ, (1 - x ^ 2 * (x ^ 2) ^ i)) * G) := by
    simp only [← pow_succ']
    rw [tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hxn, mul_comm _ G,
      mul_div_mul_right _ _ (tprod_one_sub_pow_ne_zero hyn)]
  rw [hL]
  exact (tendsto_qPochhammer_atTop hxn x).div
    ((tendsto_qPochhammer_atTop hyn (x ^ 2)).mul_const G) (mul_ne_zero hE hG)

/-- For `0 < x ≤ 1 / 2`, `G > 0` and `h ≤ r ≤ N`, the ratio `P = (x; x)_r / ((x²; x²)_h G)`, if
at most one, differs from `(x; x)_N / ((x²; x²)_N G)` by at most any `b` with `x ^ r ≤ b` and
`2 x^{2(h+1)} ≤ b`. -/
private theorem abs_qPochhammer_div_sub_le {x G b : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 2⁻¹) (hG : 0 < G)
    {r h N : ℕ} (hhr : h ≤ r) (hrN : r ≤ N)
    (hP₁ : qPochhammer x x r / (qPochhammer (x ^ 2) (x ^ 2) h * G) ≤ 1)
    (hb₁ : x ^ r ≤ b) (hb₂ : 2 * (x ^ 2) ^ (h + 1) ≤ b) :
    |qPochhammer x x r / (qPochhammer (x ^ 2) (x ^ 2) h * G) -
      qPochhammer x x N / (qPochhammer (x ^ 2) (x ^ 2) N * G)| ≤ b := by
  set y := x ^ 2
  have hy₀ : 0 < y := by positivity
  have hy₁ : y ≤ 4⁻¹ := by nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrN
  set T := qPochhammer (x * x ^ r) x m
  set U := qPochhammer (y * y ^ h) y (r + m - h)
  have hxr : x * x ^ r ≤ 1 :=
    (mul_le_of_le_one_right hx₀.le (pow_le_one₀ hx₀.le (by linarith))).trans (by linarith)
  have hyh : y * y ^ h < 1 :=
    (mul_le_of_le_one_right hy₀.le (pow_le_one₀ hy₀.le (by linarith))).trans_lt (by linarith)
  have hEN : qPochhammer y y (r + m) = qPochhammer y y h * U := by
    rw [← qPochhammer_add, Nat.add_sub_cancel' (hhr.trans (Nat.le_add_right r m))]
  have hE₀ : 0 < qPochhammer y y h := qPochhammer_pos hy₀.le (by linarith) hy₀.le (by linarith) h
  have hU₀ : 0 < U := qPochhammer_pos (by positivity) hyh hy₀.le (by linarith) _
  -- the tails `T` and `U` of the two products are close to one
  have hT : 1 - T ≤ x ^ r := by
    have h₁ := one_sub_div_le_qPochhammer (by positivity) hxr hx₀.le (by linarith) m
    have h₂ : x * x ^ r / (1 - x) ≤ x ^ r := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_pos hx₀ r]
    linarith
  have hU : 1 - U ≤ 4 / 3 * y ^ (h + 1) := by
    have h₁ := one_sub_div_le_qPochhammer (by positivity) hyh.le hy₀.le (by linarith) (r + m - h)
    have h₂ : y * y ^ h / (1 - y) ≤ 4 / 3 * y ^ (h + 1) := by
      rw [div_le_iff₀ (by linarith), pow_succ']
      nlinarith [mul_pos hy₀ (pow_pos hy₀ h)]
    linarith
  rw [qPochhammer_add, hEN, show qPochhammer x x r * T / (qPochhammer y y h * U * G) =
    qPochhammer x x r / (qPochhammer y y h * G) * T / U by field_simp]
  exact abs_sub_mul_div_le (div_nonneg (qPochhammer_nonneg hx₀.le (by linarith) hx₀.le
    (by linarith) r) (mul_nonneg hE₀.le hG.le)) hP₁
    (qPochhammer_nonneg (by positivity) hxr hx₀.le (by linarith) m)
    (qPochhammer_le_one (by positivity) hxr hx₀.le (by linarith) m) hU₀
    (qPochhammer_le_one (by positivity) hyh.le hy₀.le (by linarith) _) hT (by positivity)
    ((pow_le_of_le_one hy₀.le (by linarith) h.succ_ne_zero).trans hy₁) hU hb₁ hb₂

variable (F : Type*) [Field F] [Finite F]

/-- **The rate of convergence of the symmetric nullity law.** Over a finite field with `q`
elements, the probability that a uniformly random symmetric `r × r` matrix has a kernel of
dimension `n` differs from `∏_{j ≥ 0} (1 - q^{-(2j+1)}) / ∏_{i=1}^{n} (qⁱ - 1)` by at most
`q ^ (n + 1 - r)`. -/
theorem abs_symmetricKernelLaw_sub_le (r n : ℕ) :
    |(symmetricKernelLaw F r n : ℝ) - (∏' j : ℕ, (1 - (Nat.card F : ℝ)⁻¹ ^ (2 * j + 1))) /
      ∏ i ∈ range n, ((Nat.card F : ℝ) ^ (i + 1) - 1)| ≤
      (Nat.card F : ℝ) ^ ((n : ℤ) + 1 - r) := by
  set q : ℝ := (Nat.card F : ℝ) with hq_def
  have hq : 2 ≤ q := by
    rw [hq_def]
    exact_mod_cast Finite.one_lt_card (α := F)
  have hq₁ : (1 : ℝ) ≤ q := by linarith
  set x : ℝ := q⁻¹ with hx_def
  have hx₀ : 0 < x := by positivity
  have hx₁ : x ≤ 2⁻¹ := inv_anti₀ two_pos hq
  set G := ∏ i ∈ range n, (q ^ (i + 1) - 1)
  have hG : 1 ≤ G := one_le_prod₀ fun i _ ↦ by
    have := one_le_pow₀ (M₀ := ℝ) (a := q) hq₁ (n := i)
    rw [pow_succ]
    nlinarith
  -- the case `r < n`, where the law vanishes and the limit lies in `[0, 1]`
  rcases lt_or_ge r n with hrn | hnr
  · have hO₀ : 0 ≤ ∏' j : ℕ, (1 - x ^ (2 * j + 1)) :=
      tprod_nonneg fun j ↦ sub_nonneg.2 (pow_le_one₀ hx₀.le (by linarith))
    have hO₁ : ∏' j : ℕ, (1 - x ^ (2 * j + 1)) ≤ 1 :=
      le_of_tendsto' (multipliable_one_sub_pow_odd (by rw [Real.norm_of_nonneg hx₀.le]; linarith)
        |>.tendsto_prod_tprod_nat) fun N ↦
        prod_le_one₀ (fun j _ ↦ sub_nonneg.2 (pow_le_one₀ hx₀.le (by linarith)))
          fun j _ ↦ sub_le_self _ (by positivity)
    rw [symmetricKernelLaw_eq_zero_of_lt F hrn, Rat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg hO₀ (by linarith))]
    calc _ ≤ (1 : ℝ) := div_le_one_of_le₀ (hO₁.trans hG) (by linarith)
      _ ≤ q ^ ((n : ℤ) + 1 - r) := one_le_zpow₀ hq₁ (by omega)
  -- the case `n ≤ r`: compare with the ratios of finite products that tend to the limit
  have hP : (symmetricKernelLaw F r n : ℝ) =
      qPochhammer x x r / (qPochhammer (x ^ 2) (x ^ 2) ((r - n) / 2) * G) := by
    rw [symmetricKernelLaw_eq_prod F hnr, qPochhammer_self, qPochhammer_self]
    push_cast
    -- the two sides agree up to the local abbreviations `q`, `x` and `G`
    rfl
  have hP₁ : (symmetricKernelLaw F r n : ℝ) ≤ 1 := by
    exact_mod_cast symmetricKernelLaw_le_one F r n
  rw [hP] at hP₁ ⊢
  refine le_of_tendsto ((tendsto_const_nhds.sub (tendsto_qPochhammer_div_qPochhammer_sq hx₀
    (by linarith) (zero_lt_one.trans_le hG).ne')).abs)
    (eventually_atTop.2 ⟨r, fun N hN ↦ abs_qPochhammer_div_sub_le hx₀ hx₁ (by linarith)
      ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) hN hP₁ ?_ ?_⟩)
  · rw [hx_def, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ hq₁ (by omega)
  · rw [hx_def, ← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg]
    calc 2 * q ^ (-((2 * ((r - n) / 2 + 1) : ℕ) : ℤ))
        ≤ q * q ^ (-((2 * ((r - n) / 2 + 1) : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
      _ = q ^ (1 - ((2 * ((r - n) / 2 + 1) : ℕ) : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ (by positivity), zpow_one]
      _ ≤ q ^ ((n : ℤ) + 1 - r) := zpow_le_zpow_right₀ hq₁ (by omega)

/-- **The limit of the symmetric nullity law.** Over a finite field with `q` elements, the
probability that a uniformly random symmetric `r × r` matrix has a kernel of dimension `n` tends,
as `r → ∞`, to `∏_{j ≥ 0} (1 - q^{-(2j+1)}) / ∏_{i=1}^{n} (qⁱ - 1)`. Over the field with two
elements these limits sum to one (`TauCeti.hasSum_symmetricKernelLimit`). -/
theorem tendsto_symmetricKernelLaw (n : ℕ) :
    Tendsto (fun r : ℕ ↦ (symmetricKernelLaw F r n : ℝ)) atTop
      (𝓝 ((∏' j : ℕ, (1 - (Nat.card F : ℝ)⁻¹ ^ (2 * j + 1))) /
        ∏ i ∈ range n, ((Nat.card F : ℝ) ^ (i + 1) - 1))) := by
  have hq : 1 < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hbound : Tendsto (fun r : ℕ ↦ (Nat.card F : ℝ) ^ ((n : ℤ) + 1 - r)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by positivity))
      (inv_lt_one_of_one_lt₀ hq)).const_mul ((Nat.card F : ℝ) ^ (n + 1))
    rw [mul_zero] at h
    refine h.congr fun r ↦ ?_
    rw [sub_eq_add_neg, zpow_add₀ (by positivity), zpow_neg, inv_pow]
    norm_cast
  exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun r ↦ (Real.norm_eq_abs _).trans_le (abs_symmetricKernelLaw_sub_le F r n)) hbound

end TauCeti
