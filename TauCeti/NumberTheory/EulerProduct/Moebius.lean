/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.NumberTheory.ArithmeticFunction.Moebius

/-!
# Euler factors of the coprime Möbius series at two

The principal multiplicative character restricts the Möbius coefficients to integers coprime
to the modulus. Multiplying the resulting Euler product by the Basel product cancels the
factors away from the primes dividing the modulus. The argument uses Mathlib's
`EulerProduct.eulerProduct_hasProd_mulIndicator`,
`EulerProduct.eulerProduct_completely_multiplicative_hasProd` and `hasSum_zeta_two`.
-/

open scoped BigOperators

namespace TauCeti

private noncomputable def recipNatSq : ℕ →*₀ ℝ :=
  invMonoidWithZeroHom.comp ((powMonoidWithZeroHom two_ne_zero).comp
    (Nat.castRingHom ℝ).toMonoidWithZeroHom)

private theorem recipNatSq_apply (n : ℕ) : recipNatSq n = 1 / (n : ℝ) ^ 2 := by
  rw [one_div]
  rfl

private theorem recipNatSq_nonneg (n : ℕ) : 0 ≤ recipNatSq n := by
  rw [recipNatSq_apply]
  positivity

private theorem hasSum_recipNatSq : HasSum (fun n ↦ recipNatSq n) (Real.pi ^ 2 / 6) := by
  simpa only [recipNatSq_apply] using hasSum_zeta_two

private noncomputable def coprimeMoebiusTerm (q d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * recipNatSq d * (1 : MulChar (ZMod q) ℝ) (d : ZMod q)

private theorem coprimeMoebiusTerm_eq_ite (q d : ℕ) :
    coprimeMoebiusTerm q d =
      if d.Coprime q then (ArithmeticFunction.moebius d : ℝ) * recipNatSq d else 0 := by
  rw [coprimeMoebiusTerm]
  by_cases h : d.Coprime q
  · simp [h, MulChar.one_apply ((ZMod.isUnit_iff_coprime d q).2 h)]
  · simp [h, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime d q).1 h)]

private theorem summable_norm_coprimeMoebiusTerm (q : ℕ) :
    Summable (fun n ↦ ‖coprimeMoebiusTerm q n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ hasSum_recipNatSq.summable
  intro n
  rw [Real.norm_eq_abs, coprimeMoebiusTerm_eq_ite]
  split_ifs
  · simpa only [abs_of_nonneg (recipNatSq_nonneg n)] using
      ArithmeticFunction.abs_moebius_mul_le n (recipNatSq n)
  · simpa only [abs_zero] using recipNatSq_nonneg n

private theorem coprimeMoebiusTerm_mul {m n : ℕ} (q : ℕ) (h : m.Coprime n) :
    coprimeMoebiusTerm q (m * n) = coprimeMoebiusTerm q m * coprimeMoebiusTerm q n := by
  simp only [coprimeMoebiusTerm, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
    Int.cast_mul, Nat.cast_mul, map_mul]
  ring

private theorem coprimeMoebiusTerm_one (q : ℕ) : coprimeMoebiusTerm q 1 = 1 := by
  simp [coprimeMoebiusTerm]

private theorem tsum_coprimeMoebiusTerm_prime_pow {q p : ℕ} (hq : 0 < q) (hp : p.Prime) :
    (∑' e : ℕ, coprimeMoebiusTerm q (p ^ e)) =
      if p ∈ q.primeFactors then 1 else 1 - recipNatSq p := by
  have hsmall : ∀ e ∉ Finset.range 2, coprimeMoebiusTerm q (p ^ e) = 0 := by
    intro e he
    simp only [Finset.mem_range, not_lt] at he
    have he₀ : e ≠ 0 := by omega
    have he₁ : e ≠ 1 := by omega
    have hm : ArithmeticFunction.moebius (p ^ e) = 0 := by
      simp [ArithmeticFunction.moebius_apply_prime_pow hp he₀, he₁]
    rw [coprimeMoebiusTerm_eq_ite]
    simp [hm]
  have hcop : p.Coprime q ↔ p ∉ q.primeFactors := by
    simp [Nat.mem_primeFactors, hp, hq.ne', hp.coprime_iff_not_dvd]
  rw [tsum_eq_sum hsmall]
  by_cases h : p ∈ q.primeFactors <;>
    simp [Finset.sum_range_succ, coprimeMoebiusTerm_one, coprimeMoebiusTerm_eq_ite q p,
      hcop, h, ArithmeticFunction.moebius_apply_prime hp, sub_eq_add_neg]

public section

/-- Multiplying the coprime Möbius series at two by the Basel sum leaves just the reciprocal
Euler factors at primes dividing the positive modulus `q`. -/
theorem tsum_coprime_moebius_div_sq_mul_pi_sq_div_six (q : ℕ) (hq : 0 < q) :
    (∑' d : ℕ, if d.Coprime q then (ArithmeticFunction.moebius d : ℝ) * (1 / (d : ℝ) ^ 2)
      else 0) * (Real.pi ^ 2 / 6) = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  have hzero : coprimeMoebiusTerm q 0 = 0 := by simp [coprimeMoebiusTerm]
  have hF := EulerProduct.eulerProduct_hasProd_mulIndicator (coprimeMoebiusTerm_one q)
    (coprimeMoebiusTerm_mul q) (summable_norm_coprimeMoebiusTerm q) hzero
  have hgNorm : Summable (fun n ↦ ‖recipNatSq n‖) := by
    simpa only [Real.norm_of_nonneg (recipNatSq_nonneg _)] using hasSum_recipNatSq.summable
  have hG : HasProd (Set.mulIndicator {p : ℕ | p.Prime} fun p ↦ (1 - recipNatSq p)⁻¹)
      (Real.pi ^ 2 / 6) :=
    hasProd_subtype_iff_mulIndicator.mp
      (hasSum_recipNatSq.tsum_eq ▸
        EulerProduct.eulerProduct_completely_multiplicative_hasProd hgNorm)
  let factors : ℕ → ℝ := fun p ↦ if p ∈ q.primeFactors then (1 - recipNatSq p)⁻¹ else 1
  have hFactors : HasProd factors (∏ p ∈ q.primeFactors, (1 - recipNatSq p)⁻¹) := by
    have h := hasProd_prod_of_ne_finset_one (s := q.primeFactors) (f := factors)
      (L := SummationFilter.unconditional ℕ) (fun p hp ↦ ite_eq_right hp)
    convert h using 1
    exact Finset.prod_congr rfl fun p hp ↦ (ite_eq_left hp).symm
  have he : (fun p ↦
      Set.mulIndicator {p : ℕ | p.Prime} (fun p ↦ ∑' e : ℕ, coprimeMoebiusTerm q (p ^ e)) p *
      Set.mulIndicator {p : ℕ | p.Prime} (fun p ↦ (1 - recipNatSq p)⁻¹) p) = factors := by
    funext p
    by_cases hp : p.Prime
    · have hpMem : p ∈ {p : ℕ | p.Prime} := by simpa using hp
      simp only [Set.mulIndicator_of_mem hpMem, tsum_coprimeMoebiusTerm_prime_pow hq hp, factors]
      split_ifs
      · simp
      · have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hpow : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
        rw [mul_inv_cancel₀]
        rw [recipNatSq_apply]
        exact sub_ne_zero.mpr (ne_of_gt ((div_lt_one (by positivity)).mpr hpow))
    · have hp' : p ∉ q.primeFactors := fun h ↦ hp (Nat.prime_of_mem_primeFactors h)
      have hpMem : p ∉ {p : ℕ | p.Prime} := by simpa using hp
      simp only [factors, ite_eq_right hp', Set.mulIndicator_of_notMem hpMem, one_mul]
  have hterm : coprimeMoebiusTerm q = (fun d ↦
      if d.Coprime q then (ArithmeticFunction.moebius d : ℝ) * recipNatSq d else 0) :=
    funext (coprimeMoebiusTerm_eq_ite q)
  have h := (he ▸ hF.mul hG).unique hFactors
  simpa only [hterm, recipNatSq_apply] using h

end

end TauCeti
