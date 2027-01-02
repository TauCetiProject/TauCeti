/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Struve.Lommel.Basic
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Struve and Lommel functions as series in Bessel functions of half-shifted order

For `a ∉ {0, -1, -2, …}`, every complex `b` and `z ≠ 0`, the Lommel kernel
`K_{a,b}(z) = (z/2)^{a+b} 𝐅₁₂(a + 1, b + 1; -(z/2)²)` (`Complex.lommelKernel` at `σ = -1`) satisfies

  `Γ(a) K_{a,b}(z) = ∑_{k ≥ 0} (z/2)^{a+k} / (k! (k + a)) J_{k+b}(z)`.

Since `K_{a,b} = K_{b,a}` and `K_{1/2,ν+1/2} = 𝐇_ν`, this gives two series for the Struve function,
one in `J_{k+ν+1/2}` and one in `J_{k+1/2}`. With `a = (μ - ν + 1)/2` and `b = (μ + ν + 1)/2` it
gives a series for the Lommel function `s_{μ,ν}`.

## Main results

* `Complex.hasSum_besselJ_natCast_add_lommelKernel`: the series of the Lommel kernel.
* `Complex.hasSum_struveH_besselJ_natCast_add_add_half`: `𝐇_ν` in `J_{k+ν+1/2}` (DLMF 11.4.19).
* `Complex.hasSum_struveH_besselJ_natCast_add_half`: `𝐇_ν` in `J_{k+1/2}` (DLMF 11.4.20).
* `Complex.hasSum_lommelSmallS_besselJ_natCast_add`: `s_{μ,ν}` in `J_{k+(μ+ν+1)/2}` (DLMF 11.9.8).

## Proof

With the power series of `J_{k+b}` the right-hand side becomes an absolutely convergent double
series. The terms with `k + m = j` are summed by the partial fraction expansion
`∑_{k+m=j} (-1)ᵐ / (k! m! (k + a)) = (-1)ʲ Γ(a) / Γ(a + 1 + j)`, a case of the Chu–Vandermonde
identity.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/11.4.iii> and
  <https://dlmf.nist.gov/11.9.E8>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>): the files
`DLMF/Struve/HalfIntegerOrders.lean`, `DLMF/Struve/Properties.lean`, `DLMF/Struve/LommelSeries.lean`
and `DLMF/Bessel/NeumannExpansions.lean`.
-/

public section

open Filter Finset
open scoped Nat Real

namespace Complex

/-- The partial fraction expansion of `Γ(a) / Γ(a + j + 1)`, in the form
`∑_{k+m=j} (-1)ᵐ / (k! m! (k + a)) = (-1)ʲ Γ(a) / Γ(a + 1 + j)`, for `a ∉ {0, -1, -2, …}`. -/
private theorem sum_antidiagonal_neg_one_pow_div {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (j : ℕ) :
    ∑ p ∈ antidiagonal j, (-1 : ℂ) ^ p.2 / (p.1 ! * p.2 ! * (p.1 + a)) =
      (-1) ^ j * Gamma a * (Gamma (a + 1 + j))⁻¹ := by
  have h := TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer j a (a + 1)
  rw [add_sub_cancel_left, ascPochhammer_eval_one] at h
  have hf (n : ℕ) : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← mul_div_cancel_right₀ ((-1) ^ j * Gamma a * (Gamma (a + 1 + j))⁻¹) (hf j),
    mul_div_right_comm]
  nth_rewrite 2 [← h]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  -- `Γ(a + 1 + k + m) = (a + 1 + k)ₘ (k + a) (a)ₖ Γ(a)`
  have hreg (n : ℕ) : a + 1 + k ≠ -n := fun hn ↦ ha (k + 1 + n) (by
    push_cast; linear_combination hn)
  have hΓ : Gamma (a + 1 + (k + m : ℕ)) = (ascPochhammer ℂ m).eval (a + 1 + k) *
      ((k + a) * ((ascPochhammer ℂ k).eval a * Gamma a)) := by
    rw [← Gamma_add_natCast_eq_ascPochhammer_eval_mul ha, add_comm (k : ℂ) a,
      ← Gamma_add_one _ fun h ↦ ha k (by linear_combination h), add_right_comm a k,
      ← Gamma_add_natCast_eq_ascPochhammer_eval_mul hreg]
    congr 1
    push_cast
    ring
  have hΓ0 : Gamma (a + 1 + (k + m : ℕ)) ≠ 0 := Gamma_ne_zero fun n hn ↦ ha (k + m + 1 + n) (by
    push_cast at hn ⊢; linear_combination hn)
  rw [hΓ] at hΓ0 ⊢
  simp only [mul_ne_zero_iff] at hΓ0
  obtain ⟨hP, hka, hA, hG⟩ := hΓ0
  rw [Nat.add_sub_cancel_left, Nat.cast_add_choose ℂ, pow_add]
  field_simp [hf]
  rw [← pow_mul, mul_comm k, pow_mul, neg_one_sq, one_pow]

/-- The terms of the double series behind the Neumann series of the Lommel kernel. -/
private theorem summable_neumann {a : ℂ} (b w : ℂ) :
    Summable fun p : ℕ × ℕ ↦ (-1 : ℂ) ^ p.2 * (w ^ 2) ^ (p.1 + p.2) /
      (p.1 ! * p.2 ! * (p.1 + a) * Gamma (b + 1 + (p.1 + p.2 : ℕ))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_add_natCast_le (b + 1) one_lt_two
  obtain ⟨B, hB⟩ : ∃ B, ∀ k : ℕ, ‖((k : ℂ) + a)⁻¹‖ ≤ B := by
    have h : Tendsto (fun k : ℕ ↦ ‖((k : ℂ) + a)⁻¹‖) atTop (nhds 0) := by
      simpa using ((tendsto_inv₀_cobounded.comp ((tendsto_add_const_cobounded a).comp
        (tendsto_natCast_atTop_cobounded (α := ℂ)))).norm)
    obtain ⟨B, hB⟩ := h.bddAbove_range
    exact ⟨B, fun k ↦ hB ⟨k, rfl⟩⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hR := Real.summable_pow_div_factorial (2 * ‖w‖ ^ 2)
  refine ((hR.mul_of_nonneg hR (fun k ↦ by positivity) fun k ↦ by positivity).mul_left
    (B * C)).of_norm_bounded fun ⟨k, m⟩ ↦ ?_
  have hf : (1 : ℝ) ≤ (k + m)! := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  calc ‖(-1 : ℂ) ^ m * (w ^ 2) ^ (k + m) / (k ! * m ! * (k + a) * Gamma (b + 1 + (k + m : ℕ)))‖
      = (‖w‖ ^ 2) ^ (k + m) / (k ! * m !) * ‖((k : ℂ) + a)⁻¹‖ *
          ‖(Gamma (b + 1 + (k + m : ℕ)))⁻¹‖ := by
        simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_natCast, norm_inv]
        field_simp
    _ ≤ (‖w‖ ^ 2) ^ (k + m) / (k ! * m !) * B * (C * 2 ^ (k + m)) := by
        gcongr
        · exact hB k
        · exact (hC _).trans (div_le_self (by positivity) hf)
    _ = B * C * ((2 * ‖w‖ ^ 2) ^ k / k ! * ((2 * ‖w‖ ^ 2) ^ m / m !)) := by
        rw [mul_pow, mul_pow, pow_add, pow_add]
        field_simp

/-- The sum over `k + m = j` of the terms in `summable_neumann`. -/
private theorem sum_antidiagonal_neumann {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (b w c : ℂ) (j : ℕ) :
    ∑ p ∈ antidiagonal j, c * ((-1 : ℂ) ^ p.2 * (w ^ 2) ^ (p.1 + p.2) /
      (p.1 ! * p.2 ! * (p.1 + a) * Gamma (b + 1 + (p.1 + p.2 : ℕ)))) =
      c * Gamma a * ((Gamma (a + 1 + j))⁻¹ * (Gamma (b + 1 + j))⁻¹ * (-1 * w ^ 2) ^ j) := by
  have hsum : ∑ p ∈ antidiagonal j, c * ((-1 : ℂ) ^ p.2 * (w ^ 2) ^ (p.1 + p.2) /
      (p.1 ! * p.2 ! * (p.1 + a) * Gamma (b + 1 + (p.1 + p.2 : ℕ)))) =
      c * (w ^ 2) ^ j * (Gamma (b + 1 + j))⁻¹ *
        ∑ p ∈ antidiagonal j, (-1 : ℂ) ^ p.2 / (p.1 ! * p.2 ! * (p.1 + a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_antidiagonal.1 hp]
    generalize (p.1 : ℂ) + a = d
    ring
  rw [hsum, sum_antidiagonal_neg_one_pow_div ha, mul_pow]
  ring

/-- The Neumann series of the Lommel kernel `K_{a,b}(z) = (z/2)^{a+b} 𝐅₁₂(a + 1, b + 1; -(z/2)²)`:
`Γ(a) K_{a,b}(z) = ∑_{k ≥ 0} (z/2)^{a+k} / (k! (k + a)) J_{k+b}(z)` for `a ∉ {0, -1, -2, …}`, every
`b` and `z ≠ 0`, with principal powers. -/
theorem hasSum_besselJ_natCast_add_lommelKernel {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (b : ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦ (z / 2) ^ (a + k) / (k ! * (k + a)) * besselJ (k + b) z)
      (Gamma a * lommelKernel (-1) a b z) := by
  have hw : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hs := (summable_neumann (a := a) b (z / 2)).hasSum.mul_left ((z / 2) ^ (a + b))
  -- Summation over `m` for fixed `k` gives the Bessel functions.
  have h₁ := hs.prod_fiberwise fun k ↦
    ((hasSum_besselJ (k + b) z).mul_left ((z / 2) ^ (a + k) / (k ! * (k + a)))).congr_fun fun m ↦ by
      have hpow : (z / 2) ^ (a + k) * (z / 2) ^ (2 * m + (k + b)) =
          (z / 2) ^ (a + b) * ((z / 2) ^ 2) ^ (k + m) := by
        rw [← pow_mul, ← cpow_natCast, ← cpow_add _ _ hw, ← cpow_add _ _ hw]
        congr 1
        push_cast
        ring
      rw [show b + 1 + (k + m : ℕ) = m + (k + b) + 1 by push_cast; ring]
      generalize (k : ℂ) + a = c
      linear_combination -((-1) ^ m / (k ! * c) / (m ! * Gamma (m + (k + b) + 1))) * hpow
  -- Summation over `k + m = j` gives the power series of the kernel.
  have h₂ : HasSum (fun j : ℕ ↦ ∑ p ∈ antidiagonal j, (z / 2) ^ (a + b) *
      ((-1 : ℂ) ^ p.2 * ((z / 2) ^ 2) ^ (p.1 + p.2) /
        (p.1 ! * p.2 ! * (p.1 + a) * Gamma (b + 1 + (p.1 + p.2 : ℕ)))))
      ((z / 2) ^ (a + b) * ∑' p : ℕ × ℕ, (-1 : ℂ) ^ p.2 * ((z / 2) ^ 2) ^ (p.1 + p.2) /
        (p.1 ! * p.2 ! * (p.1 + a) * Gamma (b + 1 + (p.1 + p.2 : ℕ)))) := by
    refine ((HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hs).sigma
      fun j ↦ ?_
    rw [← Finset.sum_coe_sort]
    exact hasSum_fintype _
  have h₃ := (hasSum_regularizedHGFun_one_pair_inv_Gamma (a + 1) (b + 1)
    (-1 * (z / 2) ^ 2)).mul_left (Gamma a * (z / 2) ^ (a + b))
  rw [lommelKernel_def, ← mul_assoc, h₃.unique (h₂.congr_fun fun j ↦ ?_)]
  · exact h₁
  rw [sum_antidiagonal_neumann ha]
  ring

private theorem one_div_two_ne_neg_natCast (n : ℕ) : (1 / 2 : ℂ) ≠ -n := fun h ↦ by
  have h' : ((1 + 2 * n : ℕ) : ℂ) = 0 := by push_cast; linear_combination 2 * h
  exact absurd (Nat.cast_eq_zero.1 h') (by lia)

private theorem lommelKernel_one_half (ν z : ℂ) :
    lommelKernel (-1) (1 / 2) (ν + 1 / 2) z = struveH ν z := by
  rw [lommelKernel_def, struveH_def, neg_one_mul, show 1 / 2 + (ν + 1 / 2) = ν + 1 by ring,
    show (1 / 2 + 1 : ℂ) = 3 / 2 by ring, show ν + 1 / 2 + 1 = ν + 3 / 2 by ring]

/-- The series of the Struve function in Bessel functions of orders `k + ν + 1/2` (DLMF 11.4.19):
`𝐇_ν(z) = (z/(2π))^{1/2} ∑_{k ≥ 0} (z/2)ᵏ / (k! (k + 1/2)) J_{k+ν+1/2}(z)` for every complex `ν` and
`z ≠ 0`, with principal powers. -/
theorem hasSum_struveH_besselJ_natCast_add_add_half (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦ (z / (2 * π)) ^ (1 / 2 : ℂ) *
      ((z / 2) ^ k / (k ! * (k + 1 / 2)) * besselJ (k + ν + 1 / 2) z)) (struveH ν z) := by
  have hw : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hG : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero one_div_two_ne_neg_natCast
  have h := (hasSum_besselJ_natCast_add_lommelKernel one_div_two_ne_neg_natCast (ν + 1 / 2)
    hz).mul_left (Gamma (1 / 2))⁻¹
  rw [inv_mul_cancel_left₀ hG, lommelKernel_one_half] at h
  refine h.congr_fun fun k ↦ ?_
  have hpow : (z / (2 * π)) ^ (1 / 2 : ℂ) = (z / 2) ^ (1 / 2 : ℂ) * (Gamma (1 / 2))⁻¹ := by
    rw [← div_div, TauCeti.div_ofReal_cpow Real.pi_nonneg, Gamma_one_half_eq, div_eq_mul_inv]
  rw [hpow, cpow_add _ _ hw, cpow_natCast, add_assoc]
  ring

/-- The series of the Struve function in Bessel functions of orders `k + 1/2` (DLMF 11.4.20):
`𝐇_ν(z) = (z/2)^{ν+1/2} / Γ(ν + 1/2) ∑_{k ≥ 0} (z/2)ᵏ / (k! (k + ν + 1/2)) J_{k+1/2}(z)` for
`ν + 1/2 ∉ {0, -1, -2, …}` and `z ≠ 0`, with principal powers. -/
theorem hasSum_struveH_besselJ_natCast_add_half {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) {z : ℂ}
    (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦ (z / 2) ^ (ν + 1 / 2) / Gamma (ν + 1 / 2) *
      ((z / 2) ^ k / (k ! * (k + ν + 1 / 2)) * besselJ (k + 1 / 2) z)) (struveH ν z) := by
  have hw : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h := (hasSum_besselJ_natCast_add_lommelKernel hν (1 / 2) hz).mul_left
    (Gamma (ν + 1 / 2))⁻¹
  rw [inv_mul_cancel_left₀ (Gamma_ne_zero hν), lommelKernel_comm, lommelKernel_one_half] at h
  refine h.congr_fun fun k ↦ ?_
  rw [cpow_add (ν + 1 / 2) (k : ℂ) hw, cpow_natCast, add_assoc]
  ring

/-- The series of the Lommel function `s_{μ,ν}` in Bessel functions of orders `k + (μ + ν + 1)/2`
(DLMF 11.9.8): `s_{μ,ν}(z)` is `2^{(μ+ν-1)/2} Γ((μ + ν + 1)/2) z^{(μ+1-ν)/2}` times
`∑_{k ≥ 0} (z/2)ᵏ / (k! (2k + μ - ν + 1)) J_{k+(μ+ν+1)/2}(z)`,
for `μ - ν ∉ {-1, -3, -5, …}` and `z ≠ 0`, with principal powers. If `μ + ν ∈ {-1, -3, -5, …}`, both
sides vanish. -/
theorem hasSum_lommelSmallS_besselJ_natCast_add {μ ν : ℂ} (h : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦ 2 ^ ((μ + ν - 1) / 2) * Gamma ((μ + ν + 1) / 2) * z ^ ((μ + 1 - ν) / 2) *
      ((z / 2) ^ k / (k ! * (2 * k + μ - ν + 1)) * besselJ (k + (μ + ν + 1) / 2) z))
      (lommelSmallS μ ν z) := by
  have hw : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have ha (n : ℕ) : (μ - ν + 1) / 2 ≠ -n := fun hn ↦ h n (by linear_combination 2 * hn)
  have hs := (hasSum_besselJ_natCast_add_lommelKernel ha ((μ + ν + 1) / 2) hz).mul_left
    (2 ^ (μ - 1) * Gamma ((μ + ν + 1) / 2))
  have hS : lommelSmallS μ ν z = 2 ^ (μ - 1) * Gamma ((μ + ν + 1) / 2) *
      (Gamma ((μ - ν + 1) / 2) * lommelKernel (-1) ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z) := by
    rw [lommelSmallS_def, lommelKernel_def, neg_one_mul,
      show (μ - ν + 1) / 2 + (μ + ν + 1) / 2 = μ + 1 by ring,
      show (μ - ν + 1) / 2 + 1 = (μ - ν + 3) / 2 by ring,
      show (μ + ν + 1) / 2 + 1 = (μ + ν + 3) / 2 by ring]
    ring
  rw [hS]
  refine hs.congr_fun fun k ↦ ?_
  have hpow : 2 ^ (μ - 1) * (z / 2) ^ ((μ - ν + 1) / 2) * 2 =
      2 ^ ((μ + ν - 1) / 2) * z ^ ((μ + 1 - ν) / 2) := by
    have hdiv : (z / 2) ^ ((μ - ν + 1) / 2) = z ^ ((μ - ν + 1) / 2) / 2 ^ ((μ - ν + 1) / 2) := by
      simpa using TauCeti.div_ofReal_cpow (r := 2) zero_le_two z ((μ - ν + 1) / 2)
    have h2 : (2 : ℂ) ^ ((μ - ν + 1) / 2) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
    have hadd : (2 : ℂ) ^ (μ - 1) * 2 = 2 ^ ((μ + ν - 1) / 2) * 2 ^ ((μ - ν + 1) / 2) := by
      rw [← cpow_add _ _ two_ne_zero, show (μ + ν - 1) / 2 + (μ - ν + 1) / 2 = μ - 1 + 1 by ring,
        cpow_add _ _ two_ne_zero, cpow_one]
    rw [hdiv, show (μ + 1 - ν) / 2 = (μ - ν + 1) / 2 by ring]
    field_simp
    linear_combination z ^ ((μ - ν + 1) / 2) * hadd
  rw [cpow_add _ _ hw, cpow_natCast,
    show (2 * k + μ - ν + 1 : ℂ) = 2 * (k + (μ - ν + 1) / 2) by ring]
  generalize (k : ℂ) + (μ - ν + 1) / 2 = c
  linear_combination -(Gamma ((μ + ν + 1) / 2) * ((z / 2) ^ k / (2 * (k ! * c)) *
    besselJ (k + (μ + ν + 1) / 2) z)) * hpow

end Complex
