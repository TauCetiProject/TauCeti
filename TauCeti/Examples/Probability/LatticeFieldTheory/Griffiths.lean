/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.LatticeFieldTheory.IsingBlock
public import TauCeti.Probability.LatticeFieldTheory.Griffiths
public import TauCeti.Probability.LatticeFieldTheory.SingleSite

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Griffiths' inequalities on two Ising spins, and their hypotheses

These examples test Griffiths' inequalities on the smallest systems.

* Two Ising spins with coupling `J ≥ 0`: Griffiths' first inequality gives `⟨σ₀ σ₁⟩ = tanh J ≥ 0`,
  and the second gives `⟨(σ₀ σ₁)²⟩ - ⟨σ₀ σ₁⟩² = 1 - tanh² J ≥ 0`.
* Ferromagnetism is needed: for `J < 0` the two-point function `tanh J` is negative.
* Evenness is needed: on one site with the admissible measure `(2 δ₋₁ + δ₁) / 3`, which is not
  even, the mean spin is `-1/3`, whatever the coupling.
-/

public section

noncomputable section

open MeasureTheory TauCeti.LatticeFieldTheory TauCeti.Probability TauCeti.Examples.IsingBlock
open scoped ENNReal

namespace TauCeti.Examples.Griffiths

variable {J : Sym2 (Fin 2) → ℝ}

/-- Griffiths' first inequality on two Ising spins with coupling `J ≥ 0`: the two-point function
`⟨σ₀ σ₁⟩`, which is `tanh J` (`integral_mul_gibbsMeasure_fin_two`), is nonnegative. -/
theorem integral_mul_gibbsMeasure_fin_two_nonneg (hJ : 0 ≤ J s(0, 1)) :
    0 ≤ ∫ σ, σ 0 * σ 1 ∂gibbsMeasure J rademacherMeasure := by
  have h := integral_prod_pow_gibbsMeasure_nonneg (J := J) isAdmissible_rademacherMeasure
    (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]) ![1, 1]
  simpa [Fin.prod_univ_two] using h

/-- Under the Gibbs measure of two Ising spins, the expectation of `(σ₀ σ₁)²` is `1`. -/
theorem integral_mul_mul_mul_gibbsMeasure_fin_two (J : Sym2 (Fin 2) → ℝ) :
    ∫ σ, σ 0 * σ 1 * (σ 0 * σ 1) ∂gibbsMeasure J rademacherMeasure = 1 := by
  rw [integral_gibbsMeasure_rademacherMeasure]
  have hpos : 0 < ∑ s : Fin 2 → ℤˣ, Real.exp (-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsq (s : Fin 2 → ℤˣ) : ((s 0 : ℤ) : ℝ) * ((s 1 : ℤ) : ℝ) * (((s 0 : ℤ) : ℝ) *
      ((s 1 : ℤ) : ℝ)) = 1 := by
    rcases Int.units_eq_one_or (s 0) with h₀ | h₀ <;>
      rcases Int.units_eq_one_or (s 1) with h₁ | h₁ <;> simp [h₀, h₁]
  simp only [hsq, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hpos.ne'

/-- Griffiths' second inequality on two Ising spins with coupling `J ≥ 0`: the truncated
correlation `⟨(σ₀ σ₁)²⟩ - ⟨σ₀ σ₁⟩²`, which is `1 - tanh² J` (`integral_mul_gibbsMeasure_fin_two`
and `integral_mul_mul_mul_gibbsMeasure_fin_two`), is nonnegative. -/
theorem sq_integral_mul_gibbsMeasure_fin_two_le (hJ : 0 ≤ J s(0, 1)) :
    (∫ σ, σ 0 * σ 1 ∂gibbsMeasure J rademacherMeasure) ^ 2 ≤
      ∫ σ, σ 0 * σ 1 * (σ 0 * σ 1) ∂gibbsMeasure J rademacherMeasure := by
  have h := integral_prod_pow_gibbsMeasure_mul_integral_prod_pow_gibbsMeasure_le (J := J)
    isAdmissible_rademacherMeasure
    (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]) ![1, 1] ![1, 1]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    pow_one] at h
  rwa [sq]

/-- Ferromagnetism is needed in Griffiths' first inequality: for two Ising spins with a negative
coupling, `⟨σ₀ σ₁⟩ = tanh J < 0`. -/
theorem integral_mul_gibbsMeasure_fin_two_neg (hJ : J s(0, 1) < 0) :
    ∫ σ, σ 0 * σ 1 ∂gibbsMeasure J rademacherMeasure < 0 := by
  rw [integral_mul_gibbsMeasure_fin_two]
  exact Real.tanh_neg_iff.mpr hJ

/-- The single-site measure `(2 δ₋₁ + δ₁) / 3`, with mean `-1/3`. -/
def skewSign : Measure ℝ :=
  (2 / 3 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 3 : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure skewSign := by
  constructor
  simp only [skewSign, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.div_add_div_same, show (2 + 1 : ℝ≥0∞) = 3 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- The measure `(2 δ₋₁ + δ₁) / 3` is admissible. -/
theorem isAdmissible_skewSign : IsAdmissible skewSign :=
  ((isAdmissible_dirac _).smul (by finiteness)).add ((isAdmissible_dirac _).smul (by finiteness))

/-- Evenness is needed in Griffiths' first inequality: on one site with the admissible single-site
measure `(2 δ₋₁ + δ₁) / 3`, the mean spin is `-1/3` for every coupling. -/
theorem integral_gibbsMeasure_skewSign (J : Sym2 Unit → ℝ) :
    ∫ φ, φ () ∂gibbsMeasure J skewSign = -1 / 3 := by
  have h := integral_map (μ := gibbsMeasure J skewSign) (φ := fun φ : Unit → ℝ ↦ φ ())
    (f := fun t ↦ t) (measurable_pi_apply ()).aemeasurable (by fun_prop)
  rw [← h, gibbsMeasure_map_eval_of_unique, skewSign,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by finiteness))
      ((integrable_dirac (by simp)).smul_measure (by finiteness)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_div]

end TauCeti.Examples.Griffiths
