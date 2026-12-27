/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.CharacterExpansion
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.PrimeNumberTheorem.HalfPlane
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# Prime-power sums relative to the principal contribution

The nonprincipal part of the GRH estimate for primes in arithmetic progressions
does not require a hypothesis on zeta. Subtract `ψ(x) / φ(q)`, leaving the
ordinary prime number theorem error separate. Only GRH for the nonprincipal
characters modulo `q` is needed. The quantitative bound is uniform for `q ≤ 2x`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., §20.
* `Chebyshev.norm_psiAP_sub_le_mean_primitiveCharacter_error_add` gives the
  character expansion including the cost of replacing an induced character.
* `DirichletCharacter.exists_norm_sum_mul_vonMangoldt_le_of_zeroFree_box`
  supplies the estimate for each nonprincipal primitive character.
-/

public section

open Asymptotics Filter Finset TauCeti
open scoped ArithmeticFunction.vonMangoldt ComplexConjugate

namespace Chebyshev

private theorem sum_primitiveCharacter_one_mul_vonMangoldt (q : ℕ) [NeZero q] (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊,
      (1 : DirichletCharacter ℂ q).primitiveCharacter n * (Λ n : ℂ)) = (psi x : ℂ) := by
  rw [psi, Complex.ofReal_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [DirichletCharacter.primitiveCharacter_one, MulChar.one_apply, one_mul]
  rw [ZMod.isUnit_iff_coprime, DirichletCharacter.conductor_one]
  exact Nat.coprime_one_right _

private theorem card_primeFactors_mul_log_le {q : ℕ} [NeZero q] {x : ℝ}
    (hx : 2 ≤ x) (hq : (q : ℝ) ≤ 2 * x) :
    (#q.primeFactors : ℝ) * Real.log (max x 1) ≤ 4 * Real.log x ^ 2 := by
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hx₀ : 0 < x := by linarith
  have hh := (Nat.card_primeFactors_mul_log_two_le q).trans (Real.log_le_log hq₀ hq)
  rw [Real.log_mul two_pos.ne' hx₀.ne'] at hh
  have hcard : (#q.primeFactors : ℝ) ≤ 4 * Real.log x := by
    linarith [Real.log_le_log two_pos hx,
      mul_le_mul_of_nonneg_left (Real.one_half_le_log_of_two_le (le_refl 2))
        (Nat.cast_nonneg (α := ℝ) #q.primeFactors)]
  rw [max_eq_left (by linarith : 1 ≤ x)]
  nlinarith [mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by linarith : 1 ≤ x))]

open Classical in
/-- The prime-power sum in any reduced residue class differs from `ψ(x) / φ(q)` by
at most `Cδ x^(1/2+δ) log² x`, uniformly for `q ≤ 2x`, assuming GRH only for the
nonprincipal characters of that modulus. -/
theorem exists_abs_psiAP_sub_psi_div_totient_le_of_dirichletGRH {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q],
      (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → DirichletGRH χ) →
      ∀ {a : ZMod q}, IsUnit a → ∀ {x : ℝ}, 3 ≤ x → (q : ℝ) ≤ 2 * x →
        |psiAP q a x - psi x / q.totient| ≤ C * x ^ (1 / 2 + δ) * Real.log x ^ 2 := by
  let d := min δ (1 / 2)
  have hd : 0 < d := lt_min hδ (by norm_num)
  obtain ⟨C, hC, hc⟩ := DirichletCharacter.exists_norm_sum_mul_vonMangoldt_le_of_zeroFree_box hd
  refine ⟨C + 4, by positivity, fun {q} _ h {a} ha {x} hx hq ↦ ?_⟩
  have hx₁ : 1 ≤ x := by linarith
  let M (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then (psi x : ℂ) else 0
  let B := C * x ^ (1 / 2 + δ) * Real.log x ^ 2
  have hb (χ : DirichletCharacter ℂ q) :
      ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ.primitiveCharacter n * (Λ n : ℂ)) - M χ‖ ≤ B := by
    obtain rfl | hχ := eq_or_ne χ 1
    · simp only [M, ite_true, sum_primitiveCharacter_one_mul_vonMangoldt, sub_self, norm_zero]
      have : 0 ≤ x := by linarith
      dsimp [B]
      positivity
    have hn := mt χ.primitiveCharacter_eq_one_iff.mp hχ
    have hg := χ.dirichletGRH_primitiveCharacter_iff.mpr (h χ hχ)
    have hq' : (χ.conductor : ℝ) ≤ 2 * x := (Nat.cast_le.mpr χ.conductor_le_level).trans hq
    simp only [M, ite_eq_right hχ, sub_zero]
    refine (hc _ hn hx hq' le_rfl (by linarith [show d ≤ 1 / 2 from min_le_right _ _])
      (fun z hz _ ↦ (χ.primitiveCharacter.dirichletGRH_iff_LFunction_ne_zero.mp hg)
        z hz (.inl hn))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx₁ (add_le_add_right (min_le_left _ _) _)) hC.le)
      (sq_nonneg _)
  have hap := norm_psiAP_sub_le_mean_primitiveCharacter_error_add a x M
  simp only [M, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, MulChar.one_apply ha,
    map_one, one_mul, ← div_eq_inv_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hap
  refine hap.trans ((add_le_add (div_le_div_of_nonneg_right
    (sum_le_sum (fun χ _ ↦ hb χ)) (by positivity)) (card_primeFactors_mul_log_le
      (by linarith) hq)).trans ?_)
  have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hφ]
  dsimp [B]
  linarith [mul_le_mul_of_nonneg_right (Real.one_le_rpow hx₁
    (show 0 ≤ 1 / 2 + δ by positivity)) (sq_nonneg (Real.log x))]

/-- At a fixed modulus, GRH for its nonprincipal characters gives the
`x^(1/2+ε)` error in each reduced class relative to the ordinary Chebyshev function. -/
theorem isBigO_psiAP_sub_psi_div_totient_of_dirichletGRH {q : ℕ} [NeZero q]
    (h : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → DirichletGRH χ)
    {a : ZMod q} (ha : IsUnit a) {ε : ℝ} (hε : 0 < ε) :
    (fun x ↦ psiAP q a x - psi x / q.totient) =O[atTop]
      (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_psiAP_sub_psi_div_totient_le_of_dirichletGRH (half_pos hε)
  refine IsBigO.trans (IsBigO.of_bound C ?_) (TauCeti.Real.isLittleO_rpow_mul_log_pow_rpow_atTop
    (show 1 / 2 + ε / 2 < 1 / 2 + ε by linarith) 2).isBigO
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (q : ℝ)] with x hx hq
  have : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (by positivity : 0 ≤ x ^ (1 / 2 + ε / 2) * Real.log x ^ 2), ← mul_assoc]
  exact hC h ha hx (by linarith)

end Chebyshev
