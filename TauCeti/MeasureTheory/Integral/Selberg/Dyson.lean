/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Analysis.Complex.MeanValue
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.UnitCircle
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.MeasureTheory.Integral.Circle.Average

/-!
# Dyson's constant term identity and Dyson's integral

For natural exponents `a₁, …, aₙ`, the constant term of the Laurent polynomial
`∏_{j ≠ k} (1 - x_j / x_k) ^ a_j` is the multinomial coefficient `(∑ a_j)! / ∏ (a_j)!`. This was
conjectured by Dyson and proved by Gunson and by Wilson. The integral over the torus
`x_j = exp (θ_j I)`, `θ ∈ [-π, π]ⁿ`, is `(2π)ⁿ` times the constant term. If all exponents are
equal to `b`, the product is `∏_{j < k} |x_j - x_k| ^ (2 b)`, and the identity becomes Dyson's
integral, the normalization of the circular ensembles.

The proof is Good's. For `n > 0`, the products `R j = ∏_{k ≠ j} (1 - x_j / x_k)` satisfy
`∑_j ∏_{i ≠ j} R i = ∏_i R i`, by Lagrange interpolation
(`Lagrange.sum_prod_erase_prod_one_sub_div`). Hence, if `n > 0` and all exponents are positive,
the integral for `a` is the sum over `j` of the integrals with `a_j` lowered by one, and multinomial
coefficients satisfy the same recursion. If `a_k = 0`, then `x_k` occurs only in the denominators,
and integration over `θ_k` removes it by the mean value property.

## Main results

* `TauCeti.integral_prod_one_sub_exp_pow_eq_multinomial`: Dyson's constant term identity.
* `Nat.integral_prod_norm_exp_sub_exp_pow`, `Nat.integral_dyson_natCast`: Dyson's integral
  for a natural exponent, with factorials and with Gamma functions.

## References

* B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF),
  `DLMF/Gamma/Multidimensional/Dyson.lean`. We adapt the double induction from
  `sum_recip_dysonRow_one`, `dysonInt_rec`, `dysonInt_eq` and `circInt_natCast`.
* I. J. Good, *Short proof of a conjecture by Dyson*, J. Math. Phys. 11 (1970), 1884.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Theorem 8.8.1.
* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/5.14), (5.14.7).
-/

public section

open Complex Finset MeasureTheory
open scoped Real

namespace TauCeti

/-! ### The constant term identity -/

/-- The uniform measure of mass `2π` on `[-π, π]`. -/
local notation "μ" => (volume.restrict (Set.Icc (-π) π) : Measure ℝ)

private theorem continuous_dyson {n : ℕ} (a : Fin n → ℕ) :
    Continuous fun θ : Fin n → ℝ ↦
      ∏ j, (∏ k ∈ univ.erase j, (1 - exp (θ j * I) / exp (θ k * I))) ^ a j := by
  simp only [← exp_sub]
  fun_prop

private theorem integrable_dyson {n : ℕ} (a : Fin n → ℕ) :
    Integrable (fun θ : Fin n → ℝ ↦
      ∏ j, (∏ k ∈ univ.erase j, (1 - exp (θ j * I) / exp (θ k * I))) ^ a j)
        (Measure.pi fun _ ↦ μ) := by
  rw [← Measure.restrict_pi_pi]
  exact (continuous_dyson a).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Dyson's product with `a k = 0` splits off a factor with the variable `θ k`. -/
private theorem dyson_insertNth {n : ℕ} {a : Fin (n + 1) → ℕ} {k : Fin (n + 1)} (hk : a k = 0)
    (x : ℝ) (y : Fin n → ℝ) :
    ∏ j, (∏ l ∈ univ.erase j, (1 - exp ((k.insertNth x y : Fin (n + 1) → ℝ) j * I) /
        exp ((k.insertNth x y : Fin (n + 1) → ℝ) l * I))) ^ a j =
      (∏ j, (∏ l ∈ univ.erase j, (1 - exp (y j * I) / exp (y l * I))) ^ (a ∘ k.succAbove) j) *
        ∏ j, (1 - exp ((y j - x) * I)) ^ (a ∘ k.succAbove) j := by
  rw [Fin.prod_univ_succAbove _ k, hk, pow_zero, one_mul, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  have h : (univ : Finset (Fin (n + 1))).erase (k.succAbove j) =
      insert k ((univ.erase j).map k.succAboveEmb) := by
    ext i
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨i, rfl⟩
    · simp [Fin.ne_succAbove]
    · simp [Fin.succAbove_ne]
  rw [h, prod_insert (by simp [Fin.succAbove_ne]), prod_map]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.coe_succAboveEmb,
    Function.comp_apply, ← mul_pow]
  rw [← exp_sub, ← sub_mul, mul_comm]

/-- For complex parameters `y j` and natural exponents `m j`, the integral of
`∏ j, (1 - exp ((y j - x) I)) ^ m j` over `x ∈ [-π, π]` is `2π`, so its mean is `1`. -/
theorem integral_Icc_prod_one_sub_exp_pow {ι : Type*} [Fintype ι] (y : ι → ℂ) (m : ι → ℕ) :
    ∫ x in Set.Icc (-π) π, ∏ j, (1 - Complex.exp ((y j - x) * I)) ^ m j = 2 * π := by
  set f : ℂ → ℂ := fun w ↦ ∏ j, (1 - Complex.exp (y j * I) * w) ^ m j with hf
  have hfd : Differentiable ℂ f := by fun_prop
  have h₁ (x : ℝ) : ∏ j, (1 - Complex.exp ((y j - x) * I)) ^ m j = f (circleMap 0 1 (-x)) := by
    simp only [hf, circleMap, zero_add, ofReal_one, one_mul, ← Complex.exp_add]
    refine prod_congr rfl fun j _ ↦ ?_
    congr 3
    push_cast
    ring
  have h₂ : Real.circleAverage f 0 1 = 1 := by
    rw [hfd.diffContOnCl.circleAverage]
    simp [hf]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simp only [h₁]
  rw [intervalIntegral.integral_comp_neg (fun x ↦ f (circleMap 0 1 x)), neg_neg]
  rw [circleAverage_eq_integral_neg_pi_pi, inv_smul_eq_iff₀ (by positivity)] at h₂
  rw [h₂]
  simp

private theorem integral_dyson_succAbove {n : ℕ} {a : Fin (n + 1) → ℕ} {k : Fin (n + 1)}
    (hk : a k = 0) :
    ∫ θ : Fin (n + 1) → ℝ, ∏ j, (∏ l ∈ univ.erase j,
        (1 - exp (θ j * I) / exp (θ l * I))) ^ a j ∂(Measure.pi fun _ ↦ μ) =
      2 * π * ∫ θ : Fin n → ℝ, ∏ j, (∏ l ∈ univ.erase j,
        (1 - exp (θ j * I) / exp (θ l * I))) ^ (a ∘ k.succAbove) j ∂(Measure.pi fun _ ↦ μ) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) k).symm
  have hint := (e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
    (integrable_dyson a)
  rw [← e.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine (integral_prod_symm _ hint).trans ?_
  rw [mul_comm, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, dyson_insertNth hk]
  rw [integral_const_mul]
  rw [integral_Icc_prod_one_sub_exp_pow (fun j ↦ (y j : ℂ))]

private theorem integral_dyson_pi (n : ℕ) (a : Fin n → ℕ) :
    ∫ θ : Fin n → ℝ, ∏ j, (∏ l ∈ univ.erase j,
        (1 - exp (θ j * I) / exp (θ l * I))) ^ a j ∂(Measure.pi fun _ ↦ μ) =
      (2 * π) ^ n * Nat.multinomial univ a := by
  induction n with
  | zero => simp [Nat.multinomial, Measure.real]
  | succ n ih =>
    induction hS : ∑ i, a i using Nat.strong_induction_on generalizing a with
    | _ S ihS =>
      by_cases h : ∃ k, a k = 0
      · obtain ⟨k, hk⟩ := h
        rw [integral_dyson_succAbove hk, ih, Nat.multinomial_univ_eq_comp_succAbove hk]
        ring
      · have ha (i) : a i ≠ 0 := fun hi ↦ h ⟨i, hi⟩
        simp only [fun θ : Fin (n + 1) → ℝ ↦ Finset.prod_pow_eq_sum_sub_single
          (Lagrange.sum_prod_erase_prod_one_sub_div univ_nonempty fun i _ ↦
            exp_ne_zero (θ i * I)) (fun i _ ↦ ha i)]
        have hpos : 0 < ∑ i, a i := sum_pos (fun i _ ↦ Nat.pos_of_ne_zero (ha i)) univ_nonempty
        rw [integral_finsetSum _ fun j _ ↦ integrable_dyson _,
          Nat.multinomial_eq_sum_multinomial_sub_single hpos.ne',
          filter_true_of_mem (fun i _ ↦ ha i), Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun j _ ↦ ihS _ ?_ _ rfl
        rw [Nat.sum_sub_pi_single_one (mem_univ j) (ha j), ← hS]
        exact Nat.sub_lt hpos Nat.one_pos

/-- **Dyson's constant term identity** (Gunson, Wilson, Good): for natural exponents `a j`, the
integral of `∏_{j ≠ k} (1 - x j / x k) ^ a j`, `x j = exp (θ j I)`, over the torus `[-π, π]ⁿ` is
`(2π)ⁿ` times the multinomial coefficient `(∑ a j)! / ∏ (a j)!`. -/
theorem integral_prod_one_sub_exp_pow_eq_multinomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℕ) :
    ∫ θ in Set.pi Set.univ fun _ : ι ↦ Set.Icc (-π) π,
        ∏ j, ∏ k ∈ univ.erase j, (1 - exp ((θ j - θ k) * I)) ^ a j =
      (2 * π) ^ Fintype.card ι * Nat.multinomial univ a := by
  let e := (Fintype.equivFin ι).symm
  have hm : Nat.multinomial univ a = Nat.multinomial univ (a ∘ e) := by
    simp only [Nat.multinomial, ← e.sum_comp, ← e.prod_comp, Function.comp_apply]
  rw [hm, ← integral_dyson_pi, volume_pi, Measure.restrict_pi_pi,
    ← (measurePreserving_piCongrLeft (fun _ : ι ↦ μ) e).integral_comp']
  simp only [← filter_ne' univ, prod_filter, ← e.prod_comp,
    MeasurableEquiv.piCongrLeft_apply_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq,
    Function.comp_apply, prod_pow, sub_mul, exp_sub]

end TauCeti

namespace Nat

/-! ### Dyson's integral for natural exponents -/

/-- **Dyson's integral** for a natural exponent `b`, in factorial form: the integral of
`∏_{j < k} |e^{i θ j} - e^{i θ k}| ^ (2 b)` over `[-π, π]ⁿ` is `(2π)ⁿ (n b)! / (b!)ⁿ`. -/
theorem integral_prod_norm_exp_sub_exp_pow (n b : ℕ) :
    ∫ θ in Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-π) π,
        ∏ j, ∏ k, (if j < k then ‖exp (θ j * I) - exp (θ k * I)‖ ^ (2 * b) else 1) =
      (2 * π) ^ n * ((n * b).factorial / (b.factorial : ℝ) ^ n) := by
  have h := TauCeti.integral_prod_one_sub_exp_pow_eq_multinomial fun _ : Fin n ↦ b
  rw [Fintype.card_fin] at h
  have hM : ((Nat.multinomial univ fun _ : Fin n ↦ b : ℕ) : ℝ) =
      (n * b).factorial / (b.factorial : ℝ) ^ n := by
    simpa only [Fintype.card_fin] using Nat.cast_multinomial_const (K := ℝ) (κ := Fin n) b
  rw [← hM, ← ofReal_inj, ← integral_complex_ofReal]
  push_cast
  rw [← h]
  congr 1 with θ
  simp only [apply_ite Complex.ofReal, ofReal_one]
  simp_rw [← prod_filter, filter_lt_eq_Ioi, ← compl_singleton]
  rw [← prod_prod_Ioi_mul_eq_prod_prod_off_diag
    (fun k j : Fin n ↦ (1 - exp ((θ j - θ k) * I)) ^ b)]
  refine prod_congr rfl fun j _ ↦ prod_congr rfl fun k _ ↦ ?_
  rw [← mul_pow, ← Real.norm_exp_mul_I_sub_exp_mul_I_sq, ← pow_mul, ofReal_pow]

/-- **Dyson's integral** (DLMF 5.14.7) for a natural exponent `b`:
`(2π)⁻ⁿ ∫_{[-π, π]ⁿ} ∏_{j < k} |e^{i θ j} - e^{i θ k}| ^ (2 b) dθ = Γ(1 + b n) / Γ(1 + b)ⁿ`. -/
theorem integral_dyson_natCast (n b : ℕ) :
    (2 * π : ℂ) ^ (-(n : ℂ)) *
        ∫ θ in Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-π) π,
          ∏ j, ∏ k, (if j < k then
            ((‖exp (θ j * I) - exp (θ k * I)‖ : ℝ) : ℂ) ^ (2 * (b : ℂ)) else 1) =
      Gamma (1 + b * n) * (Gamma (1 + b) ^ n)⁻¹ := by
  have h := congrArg ((↑) : ℝ → ℂ) (integral_prod_norm_exp_sub_exp_pow n b)
  have h2 : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← integral_complex_ofReal] at h
  have hI (θ : Fin n → ℝ) : (∏ j, ∏ k, (if j < k then
      ((‖exp (θ j * I) - exp (θ k * I)‖ : ℝ) : ℂ) ^ (2 * (b : ℂ)) else 1)) =
        ((∏ j, ∏ k, (if j < k then ‖exp (θ j * I) - exp (θ k * I)‖ ^ (2 * b) else 1) : ℝ) : ℂ) := by
    push_cast
    refine prod_congr rfl fun j _ ↦ prod_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [ofReal_pow, ← cpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    · exact Complex.ofReal_one.symm
  simp only [hI]
  have hb : Gamma (1 + b) = b.factorial := by rw [add_comm, Gamma_nat_eq_factorial]
  have hbn : Gamma (1 + b * n) = (n * b).factorial := by
    rw [add_comm, ← Nat.cast_mul, Gamma_nat_eq_factorial, mul_comm b n]
  rw [h, cpow_neg, cpow_natCast, hb, hbn]
  push_cast
  field_simp

end Nat
