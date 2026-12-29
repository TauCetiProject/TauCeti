/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Dyson's constant term identity and Dyson's integral

For natural exponents `a₁, …, aₙ`, the constant term of the Laurent polynomial
`∏_{j ≠ k} (1 - x_j / x_k) ^ a_j` is the multinomial coefficient `(∑ a_j)! / ∏ (a_j)!`. This was
conjectured by Dyson and proved by Gunson and by Wilson. The constant term is stated here as the
integral over the torus `x_j = exp (θ_j I)`, `θ ∈ [-π, π]ⁿ`. If all exponents are equal to `b`, the
product is `∏_{j < k} |x_j - x_k| ^ (2 b)`, and the identity becomes Dyson's integral, the
normalization of the circular ensembles.

The proof is Good's. The products `R j = ∏_{k ≠ j} (1 - x_j / x_k)` satisfy
`∑_j ∏_{i ≠ j} R i = ∏_i R i`, by Lagrange interpolation. Hence, if all exponents are positive, the
integral for `a` is the sum over `j` of the integrals with `a_j` lowered by one, and multinomial
coefficients satisfy the same recursion. If `a_k = 0`, then `x_k` occurs only in the denominators,
and integration over `θ_k` removes it by the mean value property.

## Main results

* `TauCeti.sum_prod_erase_prod_one_sub_div`: Good's identity, over a field.
* `Nat.multinomial_eq_sum_update`: Pascal's recursion for multinomial coefficients.
* `TauCeti.integral_prod_one_sub_exp_pow_eq_multinomial`: Dyson's constant term identity.
* `TauCeti.integral_prod_norm_exp_sub_exp_pow`, `TauCeti.integral_dyson_natCast`: Dyson's integral
  for a natural exponent, with factorials and with Gamma functions.

## References

* I. J. Good, *Short proof of a conjecture by Dyson*, J. Math. Phys. 11 (1970), 1884.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Theorem 8.8.1.
* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/5.14), (5.14.7).
-/

public section

open Complex Finset MeasureTheory
open scoped Real

namespace TauCeti

/-! ### Good's identity and the two recursions -/

section Algebra

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- **Good's identity**: for nonzero `z i`, the products `R j = ∏_{k ≠ j} (1 - z j / z k)` satisfy
`∑_j ∏_{i ≠ j} R i = ∏_i R i`. If the `z i` are distinct this is `∑_j (R j)⁻¹ = 1`, the Lagrange
interpolation of the constant `1`, evaluated at `0`; if two of them are equal, both sides are
`0`. -/
theorem sum_prod_erase_prod_one_sub_div [Nonempty ι] {z : ι → K} (hz : ∀ i, z i ≠ 0) :
    ∑ j, ∏ i ∈ univ.erase j, ∏ k ∈ univ.erase i, (1 - z i / z k) =
      ∏ i, ∏ k ∈ univ.erase i, (1 - z i / z k) := by
  by_cases hinj : Function.Injective z
  · have h := congrArg (Polynomial.eval 0)
      (Lagrange.sum_basis (hinj.injOn (s := (univ : Finset ι))) univ_nonempty)
    rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at h
    refine .trans (sum_congr rfl fun j _ ↦ ?_) ((mul_sum _ _ _).symm.trans (by rw [h, mul_one]))
    rw [← mul_prod_erase _ _ (mem_univ j), mul_right_comm, Lagrange.basis, Polynomial.eval_prod,
      ← prod_mul_distrib]
    convert (one_mul _).symm using 2
    refine prod_eq_one fun k hk ↦ ?_
    have hjk : z j - z k ≠ 0 := sub_ne_zero.2 (hinj.ne (ne_of_mem_erase hk).symm)
    have hk0 := hz k
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    field_simp
    ring
  · obtain ⟨j, l, hjl, hne⟩ : ∃ j l, z j = z l ∧ j ≠ l := by
      simpa [Function.Injective] using hinj
    have hR {i k : ι} (hik : z i = z k) (h : i ≠ k) : ∏ k ∈ univ.erase i, (1 - z i / z k) = 0 :=
      prod_eq_zero (mem_erase.2 ⟨h.symm, mem_univ k⟩) (by rw [hik, div_self (hz k), sub_self])
    rw [prod_eq_zero (mem_univ j) (hR hjl hne)]
    refine sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · exact prod_eq_zero (mem_erase.2 ⟨hne.symm, mem_univ l⟩) (hR hjl.symm hne.symm)
    · exact prod_eq_zero (mem_erase.2 ⟨hji, mem_univ j⟩) (hR hjl hne)

/-- If `∑_j ∏_{i ≠ j} R i = ∏_i R i`, then `∏_i R i ^ a i`, for positive exponents, is the sum over
`j` of the same product with `a j` lowered by one. -/
private theorem prod_pow_eq_sum_update {R : ι → K}
    (hR : ∑ j, ∏ i ∈ univ.erase j, R i = ∏ i, R i) {a : ι → ℕ} (ha : ∀ i, a i ≠ 0) :
    ∏ i, R i ^ a i = ∑ j, ∏ i, R i ^ Function.update a j (a j - 1) i := by
  have h (j : ι) : ∏ i, R i ^ Function.update a j (a j - 1) i =
      (∏ i, R i ^ (a i - 1)) * ∏ i ∈ univ.erase j, R i := by
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i ↦ R i ^ (a i - 1))
      (mem_univ j), Function.update_self, mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_erase hi), pow_sub_one_mul (ha i)]
  simp only [h]
  rw [← mul_sum, hR, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ (pow_sub_one_mul (ha i) _).symm

/-- Pascal's recursion for multinomial coefficients: if every `a i` is positive, then the
multinomial coefficient of `a` is the sum over `j` of that of `a` with `a j` lowered by one. -/
theorem _root_.Nat.multinomial_eq_sum_update [Nonempty ι] {a : ι → ℕ} (ha : ∀ i, a i ≠ 0) :
    Nat.multinomial univ a = ∑ j, Nat.multinomial univ (Function.update a j (a j - 1)) := by
  have hS : ∑ i, a i ≠ 0 := fun h ↦
    ha (Classical.arbitrary ι) (sum_eq_zero_iff.1 h _ (mem_univ _))
  have key (j : ι) : (∏ i, (a i).factorial) *
      Nat.multinomial univ (Function.update a j (a j - 1)) =
        a j * (∑ i, a i - 1).factorial := by
    have h₁ : ∑ i, Function.update a j (a j - 1) i = ∑ i, a i - 1 := by
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ a (mem_univ j),
        Function.update_self, sum_congr rfl fun i hi ↦
          Function.update_of_ne (ne_of_mem_erase hi) _ _]
      have := ha j
      lia
    have h₂ : ∏ i, (a i).factorial =
        a j * ∏ i, (Function.update a j (a j - 1) i).factorial := by
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i ↦
        (Function.update a j (a j - 1) i).factorial) (mem_univ j), Function.update_self,
        ← mul_assoc, Nat.mul_factorial_pred (ha j)]
      congr 1
      exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [h₂, mul_assoc, Nat.multinomial_spec, h₁]
  refine Nat.eq_of_mul_eq_mul_left (prod_pos fun i (_ : i ∈ univ) ↦ (a i).factorial_pos) ?_
  rw [mul_sum, Nat.multinomial_spec, sum_congr rfl fun j _ ↦ key j, ← sum_mul,
    Nat.mul_factorial_pred hS]

end Algebra

/-- A zero exponent may be removed from a multinomial coefficient. -/
private theorem multinomial_succAbove {n : ℕ} {a : Fin (n + 1) → ℕ} {k : Fin (n + 1)}
    (hk : a k = 0) : Nat.multinomial univ a = Nat.multinomial univ (a ∘ k.succAbove) := by
  simp only [Nat.multinomial, Fin.sum_univ_succAbove _ k, Fin.prod_univ_succAbove _ k, hk,
    Function.comp_apply, zero_add, Nat.factorial_zero, one_mul]

/-! ### The constant term identity -/

/-- The mean over a circle of `∏ j, (1 - exp ((y j - x) I)) ^ m j`, a polynomial in `exp (-x I)`, is
its value `1` at `0`. -/
private theorem integral_prod_one_sub_exp {ι : Type*} [Fintype ι] (y : ι → ℝ) (m : ι → ℕ) :
    ∫ x in Set.Icc (-π) π, ∏ j, (1 - exp ((y j - x) * I)) ^ m j = 2 * π := by
  set f : ℂ → ℂ := fun w ↦ ∏ j, (1 - exp (y j * I) * w) ^ m j with hf
  have hfd : Differentiable ℂ f := by fun_prop
  have hper : Function.Periodic (fun x : ℝ ↦ f (circleMap 0 1 x)) (2 * π) := fun x ↦ by
    simp only [periodic_circleMap 0 1 x]
  have h₁ (x : ℝ) : ∏ j, (1 - exp ((y j - x) * I)) ^ m j = f (circleMap 0 1 (-x)) := by
    simp only [hf, circleMap, zero_add, ofReal_one, one_mul, ← exp_add]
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
  have h₃ := hper.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at h₃
  rw [h₃]
  rw [Real.circleAverage, inv_smul_eq_iff₀ (by positivity)] at h₂
  rw [h₂]
  simp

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
  rw [integral_const_mul, integral_prod_one_sub_exp]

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
        rw [integral_dyson_succAbove hk, ih, multinomial_succAbove hk]
        ring
      · have ha (i) : a i ≠ 0 := fun hi ↦ h ⟨i, hi⟩
        simp only [fun θ : Fin (n + 1) → ℝ ↦ prod_pow_eq_sum_update
          (sum_prod_erase_prod_one_sub_div fun i ↦ exp_ne_zero (θ i * I)) ha]
        rw [integral_finsetSum _ fun j _ ↦ integrable_dyson _, Nat.multinomial_eq_sum_update ha,
          Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun j _ ↦ ihS _ ?_ _ rfl
        rw [← hS]
        exact sum_lt_sum (fun i _ ↦ by
          rcases eq_or_ne i j with rfl | hij
          · simp
          · simp [hij]) ⟨j, mem_univ j, by simpa using Nat.pos_of_ne_zero (ha j)⟩

/-- **Dyson's constant term identity** (Gunson, Wilson, Good): for natural exponents `a j`, the
integral of `∏_{j ≠ k} (1 - x j / x k) ^ a j`, `x j = exp (θ j I)`, over the torus `[-π, π]ⁿ` is
`(2π)ⁿ` times the multinomial coefficient `(∑ a j)! / ∏ (a j)!`. -/
theorem integral_prod_one_sub_exp_pow_eq_multinomial {n : ℕ} (a : Fin n → ℕ) :
    ∫ θ in Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-π) π,
        ∏ j, ∏ k ∈ univ.erase j, (1 - exp ((θ j - θ k) * I)) ^ a j =
      (2 * π) ^ n * Nat.multinomial univ a := by
  rw [← integral_dyson_pi, volume_pi, Measure.restrict_pi_pi]
  simp only [prod_pow, sub_mul, exp_sub]

/-! ### Dyson's integral for natural exponents -/

/-- `|e^{ix} - e^{iy}|² = (1 - e^{i(x - y)}) (1 - e^{i(y - x)})`. -/
private theorem norm_exp_sub_exp_sq (x y : ℝ) :
    (‖exp (x * I) - exp (y * I)‖ ^ 2 : ℂ) =
      (1 - exp ((x - y) * I)) * (1 - exp ((y - x) * I)) := by
  rw [← mul_conj', map_sub, ← exp_conj, ← exp_conj, map_mul, map_mul, conj_I, conj_ofReal,
    conj_ofReal, sub_mul (x : ℂ), sub_mul (y : ℂ), exp_sub, exp_sub, mul_neg, mul_neg, exp_neg,
    exp_neg]
  have h₁ := exp_ne_zero (x * I)
  field_simp

/-- A product over ordered pairs `j ≠ k`, grouped over the pairs `j < k`. -/
private theorem prod_erase_eq_prod_lt {ι M : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid M]
    (f : ι → ι → M) :
    ∏ j, ∏ k ∈ univ.erase j, f j k = ∏ j, ∏ k, if j < k then f j k * f k j else 1 := by
  have h₁ (j : ι) : ∏ k ∈ univ.erase j, f j k =
      (∏ k, if j < k then f j k else 1) * ∏ k, if k < j then f j k else 1 := by
    rw [← prod_mul_distrib, ← mul_prod_erase univ _ (mem_univ j)]
    simp only [lt_irrefl, ite_false, one_mul]
    refine prod_congr rfl fun k hk ↦ ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hk) with h | h <;> simp [h, h.not_gt]
  simp only [h₁, prod_mul_distrib]
  rw [prod_comm (f := fun j k ↦ if k < j then f j k else 1), ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun k _ ↦ by split_ifs <;> simp

/-- **Dyson's integral** for a natural exponent `b`, in factorial form: the integral of
`∏_{j < k} |e^{i θ j} - e^{i θ k}| ^ (2 b)` over `[-π, π]ⁿ` is `(2π)ⁿ (n b)! / (b!)ⁿ`. -/
theorem integral_prod_norm_exp_sub_exp_pow (n b : ℕ) :
    ∫ θ in Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-π) π,
        ∏ j, ∏ k, (if j < k then ‖exp (θ j * I) - exp (θ k * I)‖ ^ (2 * b) else 1) =
      (2 * π) ^ n * ((n * b).factorial / (b.factorial : ℝ) ^ n) := by
  have h := integral_prod_one_sub_exp_pow_eq_multinomial fun _ : Fin n ↦ b
  have hM : ((Nat.multinomial univ fun _ : Fin n ↦ b : ℕ) : ℝ) =
      (n * b).factorial / (b.factorial : ℝ) ^ n := by
    have hs := Nat.multinomial_spec univ fun _ : Fin n ↦ b
    simp only [prod_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    rw [eq_div_iff (by positivity), mul_comm, ← hs]
    push_cast
    ring
  rw [← hM, ← ofReal_inj, ← integral_complex_ofReal]
  push_cast
  rw [← h]
  congr 1 with θ
  rw [prod_erase_eq_prod_lt]
  refine prod_congr rfl fun j _ ↦ prod_congr rfl fun k _ ↦ ?_
  split_ifs
  · rw [← mul_pow, ← norm_exp_sub_exp_sq, ← pow_mul, ofReal_pow]
  · simp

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
    · rfl
  simp only [hI]
  rw [h, cpow_neg, cpow_natCast, add_comm 1 (b * n : ℂ), add_comm 1 (b : ℂ),
    Gamma_nat_eq_factorial, ← Nat.cast_mul, Gamma_nat_eq_factorial, mul_comm b n]
  push_cast
  field_simp

end TauCeti
