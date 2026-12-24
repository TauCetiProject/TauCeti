/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.Order.AtCusp
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.CuspFunction

/-!
# Serre Wronskians of compatible level-one monomials

For actual functions `E₄ᵃ E₆ᵇ Δᵘ`, the rank-two
changing-weight Serre Wronskian has an explicit polynomial expression.
Weight compatibility cancels its quasimodular `E₂` term.
Different discriminant exponents give cusp order `u + v`; equal exponents
and distinct Eisenstein exponents give cusp order `2u + 1`.
The latter case has the additional factor `-576 (a - c) Δ`.
Natural subtraction handles vanishing exponents without dividing by
Eisenstein series, which may vanish in the upper half plane.

## References

* T. Gannon, The theory of vector-valued modular forms for the modular group,
  arXiv:1310.4458v1, p. 7, equation (15), Lemma 2.2(a), and p. 8, equation (19).
-/

public noncomputable section

open UpperHalfPlane Derivative EisensteinSeries
open scoped ModularForm Manifold
namespace TauCeti
private theorem normalizedDerivOfComplex_monomial (a b u : ℕ) (z : ℍ) :
    normalizedDerivOfComplex
      ((ModularForm.E₄ : ℍ → ℂ) ^ a * (ModularForm.E₆ : ℍ → ℂ) ^ b *
        ModularForm.discriminant ^ u) z =
      ((a : ℂ) / 3 + (b : ℂ) / 2 + u) * E2 z *
        (ModularForm.E₄ z ^ a * ModularForm.E₆ z ^ b * ModularForm.discriminant z ^ u) -
      (a : ℂ) / 3 * ModularForm.E₄ z ^ (a - 1) * ModularForm.E₆ z ^ (b + 1) *
        ModularForm.discriminant z ^ u -
      (b : ℂ) / 2 * ModularForm.E₄ z ^ (a + 2) * ModularForm.E₆ z ^ (b - 1) *
        ModularForm.discriminant z ^ u := by
  have h4 : MDiff (ModularForm.E₄ : ℍ → ℂ) := ModularForm.E₄.holo'
  have h6 : MDiff (ModularForm.E₆ : ℍ → ℂ) := ModularForm.E₆.holo'
  have hd : MDiff (ModularForm.discriminant : ℍ → ℂ) := CuspForm.discriminant.holo'
  have h4p := congrFun (normalizedDerivOfComplex_pow _ a h4) z
  have h6p := congrFun (normalizedDerivOfComplex_pow _ b h6) z
  have hdp := congrFun (normalizedDerivOfComplex_pow _ u hd) z
  have hp (n : ℕ) (x : ℂ) : (n : ℂ) * x * x ^ (n - 1) = n * x ^ n := by
    cases n with
    | zero => simp
    | succ n => simp [pow_succ]; ring
  have ha := hp a (ModularForm.E₄ z)
  have hb := hp b (ModularForm.E₆ z)
  have hu := hp u (ModularForm.discriminant z)
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply] at h4p h6p hdp
  rw [normalizedDerivOfComplex_mul _ _ ((h4.pow a).mul (h6.pow b)) (hd.pow u),
    normalizedDerivOfComplex_mul _ _ (h4.pow a) (h6.pow b)]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  rw [h4p, h6p, hdp]
  simp only [normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆,
    ModularForm.normalizedDerivOfComplex_discriminant, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  simp only [pow_add, pow_one]
  linear_combination ha * (E2 z * ModularForm.E₆ z ^ b * ModularForm.discriminant z ^ u / 3) +
    hb * (E2 z * ModularForm.E₄ z ^ a * ModularForm.discriminant z ^ u / 2) +
    hu * (E2 z * ModularForm.E₄ z ^ a * ModularForm.E₆ z ^ b)

/-- The actual rank-two Wronskian of two level-one monomials, without a weight hypothesis. -/
theorem modularWronskian_monomials (k : ℤ) (a b u c d v : ℕ) :
    modularWronskian k
      ![(ModularForm.E₄ : ℍ → ℂ) ^ a * (ModularForm.E₆ : ℍ → ℂ) ^ b *
          ModularForm.discriminant ^ u,
        (ModularForm.E₄ : ℍ → ℂ) ^ c * (ModularForm.E₆ : ℍ → ℂ) ^ d *
          ModularForm.discriminant ^ v] =
      ((((c : ℂ) - a) / 3 + ((d : ℂ) - b) / 2 + ((v : ℂ) - u)) •
          (E2 * (ModularForm.E₄ : ℍ → ℂ) ^ (a + c) *
            (ModularForm.E₆ : ℍ → ℂ) ^ (b + d)) +
        (((a : ℂ) - (c : ℂ)) / 3) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c - 1) *
          (ModularForm.E₆ : ℍ → ℂ) ^ (b + d + 1)) +
        (((b : ℂ) - (d : ℂ)) / 2) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c + 2) *
          (ModularForm.E₆ : ℍ → ℂ) ^ (b + d - 1))) * ModularForm.discriminant ^ (u + v) := by
  ext z
  have hp (n m : ℕ) (x : ℂ) :
      (n : ℂ) * x ^ (n - 1) * x ^ m = n * x ^ (n + m - 1) := by
    cases n with
    | zero => simp
    | succ n => simp [pow_add]; ring
  have hca := hp c a (ModularForm.E₄ z)
  have hdb := hp d b (ModularForm.E₆ z)
  rw [Nat.add_comm c a] at hca
  rw [Nat.add_comm d b] at hdb
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp [modularWronskian_apply, Matrix.det_fin_two, serreDerivative_apply,
    normalizedDerivOfComplex_monomial]
  simp only [pow_add, pow_one]
  linear_combination
    hp a c (ModularForm.E₄ z) * (ModularForm.E₆ z ^ (b + d + 1) * 
      ModularForm.discriminant z ^ (u + v) / 3) -
    hca * (ModularForm.E₆ z ^ (b + d + 1) * 
      ModularForm.discriminant z ^ (u + v) / 3) +
    hp b d (ModularForm.E₆ z) * (ModularForm.E₄ z ^ (a + c + 2) * 
      ModularForm.discriminant z ^ (u + v) / 2) -
    hdb * (ModularForm.E₄ z ^ (a + c + 2) * 
      ModularForm.discriminant z ^ (u + v) / 2)

/-- The actual rank-two Wronskian of two compatible-weight level-one monomials. -/
theorem modularWronskian_monomials_of_weight_eq (k : ℤ) (a b u c d v : ℕ)
    (hw : 4 * a + 6 * b + 12 * u = 4 * c + 6 * d + 12 * v) :
    modularWronskian k
      ![(ModularForm.E₄ : ℍ → ℂ) ^ a * (ModularForm.E₆ : ℍ → ℂ) ^ b *
          ModularForm.discriminant ^ u,
        (ModularForm.E₄ : ℍ → ℂ) ^ c * (ModularForm.E₆ : ℍ → ℂ) ^ d *
          ModularForm.discriminant ^ v] =
      ((((a : ℂ) - (c : ℂ)) / 3) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c - 1) *
          (ModularForm.E₆ : ℍ → ℂ) ^ (b + d + 1)) +
        (((b : ℂ) - (d : ℂ)) / 2) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c + 2) *
          (ModularForm.E₆ : ℍ → ℂ) ^ (b + d - 1))) * ModularForm.discriminant ^ (u + v) := by
  rw [modularWronskian_monomials]
  have hw' : 4 * (a : ℂ) + 6 * b + 12 * u = 4 * c + 6 * d + 12 * v := by exact_mod_cast hw
  have hc : ((c : ℂ) - a) / 3 + ((d : ℂ) - b) / 2 + ((v : ℂ) - u) = 0 := by
    linear_combination -hw' / 12
  rw [hc, zero_smul, zero_add]

/-- Equal discriminant exponents give an extra discriminant factor, including the zero case. -/
theorem modularWronskian_monomials_same_discriminant (k : ℤ) (a b c d u : ℕ)
    (hw : 4 * a + 6 * b = 4 * c + 6 * d) :
    modularWronskian k
      ![(ModularForm.E₄ : ℍ → ℂ) ^ a * (ModularForm.E₆ : ℍ → ℂ) ^ b *
          ModularForm.discriminant ^ u,
        (ModularForm.E₄ : ℍ → ℂ) ^ c * (ModularForm.E₆ : ℍ → ℂ) ^ d *
          ModularForm.discriminant ^ u] =
      (-576 * ((a : ℂ) - (c : ℂ))) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c - 1) *
        (ModularForm.E₆ : ℍ → ℂ) ^ (b + d - 1) * ModularForm.discriminant ^ (2 * u + 1)) := by
  rw [modularWronskian_monomials_of_weight_eq k a b u c d u (by omega)]
  by_cases hac : a = c
  · have hbd : b = d := by omega
    simp [hac, hbd]
  have ha : 0 < a + c := by omega
  have hb : 0 < b + d := by omega
  have hw' : 4 * (a : ℂ) + 6 * b = 4 * c + 6 * d := by exact_mod_cast hw
  ext z
  have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show b + d + 1 = (b + d - 1) + 2 by omega, show a + c + 2 = (a + c - 1) + 3 by omega,
    show u + u = 2 * u by omega]
  simp only [pow_add, pow_one]
  linear_combination hΔ * (576 * ((a : ℂ) - c) * ModularForm.E₄ z ^ (a + c - 1) * 
      ModularForm.E₆ z ^ (b + d - 1) * ModularForm.discriminant z ^ (2 * u)) +
    hw' * (ModularForm.E₄ z ^ (a + c - 1) * ModularForm.E₆ z ^ (b + d - 1) * 
      ModularForm.E₄ z ^ 3 * ModularForm.discriminant z ^ (2 * u) / 12)

private theorem e_monomial_cusp (a b : ℕ) : AnalyticAt ℂ
    (cuspFunction 1 ((ModularForm.E₄ : ℍ → ℂ) ^ a * (ModularForm.E₆ : ℍ → ℂ) ^ b)) 0 ∧
    (qExpansion 1 ((ModularForm.E₄ : ℍ → ℂ) ^ a * (ModularForm.E₆ : ℍ → ℂ) ^ b)).coeff 0 = 1 := by
  have h4 := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL
  have h6 := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆
    (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL
  have ha : AnalyticAt ℂ (cuspFunction 1 ((ModularForm.E₄ : ℍ → ℂ) ^ a)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow h4.continuousAt]
    exact h4.pow a
  have hb : AnalyticAt ℂ (cuspFunction 1 ((ModularForm.E₆ : ℍ → ℂ) ^ b)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow h6.continuousAt]
    exact h6.pow b
  constructor
  · rw [cuspFunction_mul ha.continuousAt hb.continuousAt]
    exact ha.mul hb
  · rw [qExpansion_mul ha hb, TauCeti.UpperHalfPlane.qExpansion_pow h4 a,
      TauCeti.UpperHalfPlane.qExpansion_pow h6 b]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) (by norm_num),
      E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) (by norm_num)]

private theorem e2_monomial_cusp (a b : ℕ) :
    AnalyticAt ℂ (cuspFunction 1 (E2 * (ModularForm.E₄ : ℍ → ℂ) ^ a *
      (ModularForm.E₆ : ℍ → ℂ) ^ b)) 0 ∧
    (qExpansion 1 (E2 * (ModularForm.E₄ : ℍ → ℂ) ^ a *
      (ModularForm.E₆ : ℍ → ℂ) ^ b)).coeff 0 = 1 := by
  have hM := e_monomial_cusp a b
  have h2 := TauCeti.EisensteinSeries.analyticAt_cuspFunction_E2_zero
  rw [mul_assoc]
  constructor
  · rw [cuspFunction_mul h2.continuousAt hM.1.continuousAt]
    exact h2.mul hM.1
  · rw [qExpansion_mul_coeff_zero h2.continuousAt hM.1.continuousAt, hM.2]
    simp [qExpansion_coeff, TauCeti.EisensteinSeries.cuspFunction_E2_zero]

private theorem wronskian_monomial_prefactor_cusp (a b u c d v : ℕ) :
    let P := ((((c : ℂ) - a) / 3 + ((d : ℂ) - b) / 2 + ((v : ℂ) - u)) •
      (E2 * (ModularForm.E₄ : ℍ → ℂ) ^ (a + c) * (ModularForm.E₆ : ℍ → ℂ) ^ (b + d)) +
    (((a : ℂ) - (c : ℂ)) / 3) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c - 1) *
      (ModularForm.E₆ : ℍ → ℂ) ^ (b + d + 1)) +
    (((b : ℂ) - (d : ℂ)) / 2) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c + 2) *
      (ModularForm.E₆ : ℍ → ℂ) ^ (b + d - 1)))
    AnalyticAt ℂ (cuspFunction 1 P) 0 ∧ (qExpansion 1 P).coeff 0 = (v : ℂ) - u := by
  dsimp only
  have hC := e2_monomial_cusp (a + c) (b + d)
  have hA := e_monomial_cusp (a + c - 1) (b + d + 1)
  have hB := e_monomial_cusp (a + c + 2) (b + d - 1)
  have hC' := hC.1
  have hA' := hA.1
  have hB' := hB.1
  have hCs : AnalyticAt ℂ (cuspFunction 1
      ((((c : ℂ) - a) / 3 + ((d : ℂ) - b) / 2 + ((v : ℂ) - u)) •
        (E2 * (ModularForm.E₄ : ℍ → ℂ) ^ (a + c) *
          (ModularForm.E₆ : ℍ → ℂ) ^ (b + d)))) 0 := by
    rw [cuspFunction_smul hC.1.continuousAt]
    fun_prop
  have hAs : AnalyticAt ℂ (cuspFunction 1 ((((a : ℂ) - c) / 3) •
      ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c - 1) *
        (ModularForm.E₆ : ℍ → ℂ) ^ (b + d + 1)))) 0 := by
    rw [cuspFunction_smul hA.1.continuousAt]
    fun_prop
  have hBs : AnalyticAt ℂ (cuspFunction 1 ((((b : ℂ) - d) / 2) •
      ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c + 2) *
        (ModularForm.E₆ : ℍ → ℂ) ^ (b + d - 1)))) 0 := by
    rw [cuspFunction_smul hB.1.continuousAt]
    fun_prop
  have hCA : AnalyticAt ℂ (cuspFunction 1
      (((((c : ℂ) - a) / 3 + ((d : ℂ) - b) / 2 + ((v : ℂ) - u)) •
        (E2 * (ModularForm.E₄ : ℍ → ℂ) ^ (a + c) * (ModularForm.E₆ : ℍ → ℂ) ^ (b + d))) +
        (((a : ℂ) - c) / 3) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c - 1) *
          (ModularForm.E₆ : ℍ → ℂ) ^ (b + d + 1)))) 0 := by
    rw [cuspFunction_add hCs.continuousAt hAs.continuousAt]
    exact hCs.add hAs
  constructor
  · rw [cuspFunction_add hCA.continuousAt hBs.continuousAt]
    exact hCA.add hBs
  · rw [qExpansion_add hCA hBs, qExpansion_add hCs hAs,
      qExpansion_smul hC.1, qExpansion_smul hA.1, qExpansion_smul hB.1]
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, hC.2, hA.2, hB.2, mul_one]
    ring

/-- Distinct discriminant exponents prevent cancellation of the leading cusp term. -/
theorem qExpansionOrderAtCusp_modularWronskian_monomials_of_ne (k : ℤ)
    (a b u c d v : ℕ) (huv : u ≠ v) :
    qExpansionOrderAtCusp 1 (modularWronskian k
      ![(ModularForm.E₄ : ℍ → ℂ) ^ a * (ModularForm.E₆ : ℍ → ℂ) ^ b *
          ModularForm.discriminant ^ u,
        (ModularForm.E₄ : ℍ → ℂ) ^ c * (ModularForm.E₆ : ℍ → ℂ) ^ d *
          ModularForm.discriminant ^ v]) = u + v := by
  let P := ((((c : ℂ) - a) / 3 + ((d : ℂ) - b) / 2 + ((v : ℂ) - u)) •
      (E2 * (ModularForm.E₄ : ℍ → ℂ) ^ (a + c) * (ModularForm.E₆ : ℍ → ℂ) ^ (b + d)) +
    (((a : ℂ) - (c : ℂ)) / 3) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c - 1) *
      (ModularForm.E₆ : ℍ → ℂ) ^ (b + d + 1)) +
    (((b : ℂ) - (d : ℂ)) / 2) • ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c + 2) *
      (ModularForm.E₆ : ℍ → ℂ) ^ (b + d - 1)))
  have hP := (wronskian_monomial_prefactor_cusp a b u c d v).1
  have hc := (wronskian_monomial_prefactor_cusp a b u c d v).2
  have ho : (qExpansion 1 P).order = 0 := by
    apply PowerSeries.order_eq_nat.mpr
    refine ⟨?_, by simp⟩
    rw [hc, sub_ne_zero]
    exact_mod_cast Ne.symm huv
  have hΔ : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using (ModularFormClass.analyticAt_cuspFunction_zero
      CuspForm.discriminant (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL)
  have hΔp : AnalyticAt ℂ (cuspFunction 1 (ModularForm.discriminant ^ (u + v))) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hΔ.continuousAt]
    exact hΔ.pow (u + v)
  rw [qExpansionOrderAtCusp_def, modularWronskian_monomials k a b u c d v,
    qExpansion_mul hP hΔp, TauCeti.UpperHalfPlane.qExpansion_pow hΔ (u + v),
    PowerSeries.order_mul, PowerSeries.order_pow, ho, ModularForm.discriminant_qExpansion_order]
  rw [zero_add, nsmul_eq_mul, mul_one, ENat.toNat_natCast, Nat.cast_add]

/-- Equal discriminant exponents and distinct Eisenstein exponents give cusp order `2u + 1`. -/
theorem qExpansionOrderAtCusp_modularWronskian_monomials_same_discriminant (k : ℤ)
    (a b c d u : ℕ) (hw : 4 * a + 6 * b = 4 * c + 6 * d) (hac : a ≠ c) :
    qExpansionOrderAtCusp 1 (modularWronskian k
      ![(ModularForm.E₄ : ℍ → ℂ) ^ a * (ModularForm.E₆ : ℍ → ℂ) ^ b *
          ModularForm.discriminant ^ u,
        (ModularForm.E₄ : ℍ → ℂ) ^ c * (ModularForm.E₆ : ℍ → ℂ) ^ d *
          ModularForm.discriminant ^ u]) = 2 * (u : ℤ) + 1 := by
  have hM := (e_monomial_cusp (a + c - 1) (b + d - 1)).1
  have hΔ : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using (ModularFormClass.analyticAt_cuspFunction_zero
      CuspForm.discriminant (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL)
  have hΔp : AnalyticAt ℂ (cuspFunction 1 (ModularForm.discriminant ^ (2 * u + 1))) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hΔ.continuousAt]
    exact hΔ.pow (2 * u + 1)
  have hX : AnalyticAt ℂ (cuspFunction 1 ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c - 1) *
      (ModularForm.E₆ : ℍ → ℂ) ^ (b + d - 1) * ModularForm.discriminant ^ (2 * u + 1))) 0 := by
    rw [cuspFunction_mul hM.continuousAt hΔp.continuousAt]
    exact hM.mul hΔp
  have hc : (-576 * ((a : ℂ) - (c : ℂ))) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact sub_ne_zero.mpr (by exact_mod_cast hac)
  have ho : (qExpansion 1 ((ModularForm.E₄ : ℍ → ℂ) ^ (a + c - 1) *
      (ModularForm.E₆ : ℍ → ℂ) ^ (b + d - 1))).order = 0 := by
    apply PowerSeries.order_eq_nat.mpr
    exact ⟨by rw [(e_monomial_cusp _ _).2]; norm_num, by simp⟩
  rw [modularWronskian_monomials_same_discriminant k a b c d u hw,
    qExpansionOrderAtCusp_smul hc hX, qExpansionOrderAtCusp_def, qExpansion_mul hM hΔp,
    TauCeti.UpperHalfPlane.qExpansion_pow hΔ (2 * u + 1), PowerSeries.order_mul,
    PowerSeries.order_pow, ho, ModularForm.discriminant_qExpansion_order,
    zero_add, nsmul_eq_mul, mul_one, ENat.toNat_natCast]
  push_cast
  rfl

end TauCeti
