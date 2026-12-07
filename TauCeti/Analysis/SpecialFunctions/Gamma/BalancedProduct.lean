/-
Copyright (c) 2026 Bastiaan J Braams and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.ProductTaylor

/-!
# Balanced infinite products of Gamma quotients

For finitely many complex numbers `aₖ`, `bₖ` with `∑ aₖ = ∑ bₖ`,

`∏_{j ≥ 0} ∏ₖ (aₖ + j)/(bₖ + j) = ∏ₖ Γ(bₖ) / ∏ₖ Γ(aₖ)`
(DLMF 5.8.4–5.8.5, where no `bₖ` is a nonpositive integer).

The balance makes the factors `1 + O(1/j²)`, so the product converges, and its partial products
through `j = N`, for `N > 0`, are quotients of Gauss's sequences `GammaSeq`,
whose powers `N^{aₖ}`, `N^{bₖ}` cancel. When some
`aₖ` or `bₖ` lies in `{0, -1, -2, …}` some factor is `0`, and so is the right side, by
`Γ(-n) = 0` and `x / 0 = 0` in Lean. For example, `a = (1, 1)`, `b = (½, 3/2)` gives Wallis' product
`∏ (j + 1)²/((j + ½)(j + 3/2)) = Γ(½) Γ(3/2) = π/2`.

## Main results

* `TauCeti.summable_norm_prod_div_sub_one`: for `∑ aₖ = ∑ bₖ`, the factors minus `1` are
  absolutely summable.
* `TauCeti.hasProd_balanced`: the balanced product, extending DLMF 5.8.5 to poles of `bₖ`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., 1927, §12.13,
  pp. 238–239.
* *NIST Digital Library of Mathematical Functions*, 5.8.4–5.8.5.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/Gamma/Products.lean` (`summable_balanced_factor_sub_one`, `Gamma_balanced_product`).
-/

public section

open Filter Finset
open scoped Topology

noncomputable section

namespace TauCeti

open Complex

variable {ι : Type*} [Fintype ι]

/-- For `∑ aₖ = ∑ bₖ`, the series `∑_j ‖∏ₖ (aₖ + j)/(bₖ + j) - 1‖` converges. -/
theorem summable_norm_prod_div_sub_one (a b : ι → ℂ) (hab : ∑ k, a k = ∑ k, b k) :
    Summable fun j : ℕ ↦ ‖∏ k, (a k + j) / (b k + j) - 1‖ := by
  -- Balance cancels the linear term in the existing quadratic expansion.
  let c : ι ⊕ ι → ℂ := Sum.elim (fun k ↦ -a k) (fun k ↦ -b k)
  let e : ι ⊕ ι → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hbal : ∑ i, e i * c i = 0 := by
    simp [c, e, Fintype.sum_sum_type, sum_neg_distrib, hab]
  have hlim := (tendsto_prod_one_sub_mul_cpow_sub_linear_div_sq c e).comp
    (tendsto_inv₀_cobounded'.comp (tendsto_natCast_atTop_cobounded (α := ℂ)))
  simp only [hbal, zero_mul, add_zero] at hlim
  have hfac (n : ℕ) (hn : (n : ℂ) ≠ 0) :
      ∏ i, (1 - c i * (n : ℂ)⁻¹) ^ e i = ∏ k, (a k + n) / (b k + n) := by
    simp only [c, e, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      cpow_one, cpow_neg_one, neg_mul, sub_neg_eq_add,
      ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [← div_eq_mul_inv]
    field_simp
    ring
  have hlim' : Tendsto (fun n : ℕ ↦
      (∏ k, (a k + n) / (b k + n) - 1) / ((n : ℂ)⁻¹) ^ 2) atTop
      (𝓝 ((0 ^ 2 - ∑ i, e i * c i ^ 2) / 2)) :=
    hlim.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      simp only [Function.comp_apply, hfac n (by exact_mod_cast hn.ne')])
  have hO := Asymptotics.isBigO_of_div_tendsto_nhds
    ((eventually_gt_atTop 0).mono fun n hn ↦ by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [this]) _ hlim'
  apply summable_of_isBigO_nat (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa only [norm_inv, norm_pow, norm_natCast, inv_pow, one_div]
    using hO.norm_norm

/-- The partial products of a balanced product are quotients of Gauss's sequences: for
`∑ aₖ = ∑ bₖ` and `N > 0`,
`∏_{j ≤ N} ∏ₖ (aₖ + j)/(bₖ + j) = ∏ₖ GammaSeq(bₖ, N) / ∏ₖ GammaSeq(aₖ, N)`; when some
`aₖ + j` or `bₖ + j` with `j ≤ N` vanishes, both sides are `0`. -/
theorem prod_range_prod_div_eq_GammaSeq {a b : ι → ℂ} (hab : ∑ k, a k = ∑ k, b k) {N : ℕ}
    (hN : 0 < N) :
    ∏ j ∈ range (N + 1), ∏ k, (a k + j) / (b k + j) =
      (∏ k, GammaSeq (b k) N) / ∏ k, GammaSeq (a k) N := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpow : ∏ k, (N : ℂ) ^ b k = ∏ k, (N : ℂ) ^ a k := by
    rw [← cpow_sum hN', ← cpow_sum hN', hab]
  have h1 : ∏ k, (N : ℂ) ^ a k ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ cpow_ne_zero_iff.mpr (Or.inl hN')
  have h2 : ∏ _k : ι, ((N.factorial : ℕ) : ℂ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ by exact_mod_cast N.factorial_ne_zero
  have e (c : ι → ℂ) : ∏ k, GammaSeq (c k) N =
      (∏ k, (N : ℂ) ^ c k) * (∏ _k : ι, ((N.factorial : ℕ) : ℂ)) /
        ∏ k, ∏ j ∈ range (N + 1), (c k + j) := by
    simp only [GammaSeq]
    rw [prod_div_distrib, prod_mul_distrib]
  rw [prod_comm (s := range (N + 1)) (t := univ), e b, e a, hpow]
  simp only [prod_div_distrib]
  exact (div_div_div_cancel_left₀ _ _ (mul_ne_zero h1 h2)).symm

/-- **Balanced infinite products** (DLMF 5.8.4–5.8.5; Whittaker–Watson §12.13). For finitely many
`aₖ`, `bₖ` with `∑ aₖ = ∑ bₖ`, `∏_{j ≥ 0} ∏ₖ (aₖ + j)/(bₖ + j) = ∏ₖ Γ(bₖ) / ∏ₖ Γ(aₖ)`. When
some `aₖ` or `bₖ` is in `{0, -1, -2, …}`, both sides are `0` (a factor is `0`, and `Γ` vanishes
at its poles in Mathlib, and division by zero is zero). DLMF excludes poles of `bₖ`;
this statement includes them using those conventions. -/
theorem hasProd_balanced (a b : ι → ℂ) (hab : ∑ k, a k = ∑ k, b k) :
    HasProd (fun j : ℕ ↦ ∏ k, (a k + j) / (b k + j))
      ((∏ k, Gamma (b k)) * (∏ k, Gamma (a k))⁻¹) := by
  by_cases hpole : ∃ k, ∃ n : ℕ, a k = -n
  · obtain ⟨k, n, h⟩ := hpole
    have hf : ∏ k, (a k + n) / (b k + n) = 0 :=
      prod_eq_zero (mem_univ k) (by simp [h])
    rw [prod_eq_zero (f := fun k ↦ Gamma (a k)) (mem_univ k)
      (by simp only [h, Gamma_neg_nat_eq_zero]), inv_zero, mul_zero]
    exact hasProd_zero_of_exists_eq_zero ⟨n, hf⟩
  simp only [not_exists] at hpole
  have hmul : Multipliable fun j : ℕ ↦ ∏ k, (a k + j) / (b k + j) := by
    simpa using Complex.multipliable_one_add_of_summable
      (summable_norm_prod_div_sub_one a b hab).of_norm
  rw [hmul.hasProd_iff_tendsto_nat, ← div_eq_mul_inv]
  have hlim : Tendsto (fun N : ℕ ↦ (∏ k, GammaSeq (b k) N) / ∏ k, GammaSeq (a k) N) atTop
      (𝓝 ((∏ k, Gamma (b k)) / ∏ k, Gamma (a k))) :=
    (tendsto_finsetProd _ fun k _ ↦ GammaSeq_tendsto_Gamma _).div
      (tendsto_finsetProd _ fun k _ ↦ GammaSeq_tendsto_Gamma _)
      (prod_ne_zero_iff.mpr fun k _ ↦ Gamma_ne_zero fun n ↦ hpole k n)
  exact (tendsto_add_atTop_iff_nat 1).mp (hlim.congr' ((eventually_gt_atTop 0).mono
    fun N hN ↦ (prod_range_prod_div_eq_GammaSeq hab hN).symm))

end TauCeti
