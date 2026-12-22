/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LatticeFieldTheory.Correlation

/-!
# Correlations of short Ising chains, and a single site without spin-flip symmetry

These examples test the symmetry statements for finite-volume lattice fields.

* On the Ising chain with sites `0, 1, 2` and couplings `J₀₁ = a`, `J₁₂ = b`, `J₀₂ = 0`, one has
  `⟨σ₀ σ₁⟩ = tanh a`, `⟨σ₁ σ₂⟩ = tanh b` and `⟨σ₀ σ₂⟩ = tanh a * tanh b`. For `a = b` the
  reflection `0 ↔ 2` preserves the coupling, and for every single-site measure it identifies
  `⟨φ₀ φ₁⟩` with `⟨φ₁ φ₂⟩`. For `a ≠ b` it does not preserve the coupling, and the two Ising
  correlations differ.
* On one site with the measure `(δ₀ + δ₁) / 2`, which is not even, the mean spin is `1 / 2`, so
  evenness is needed for the vanishing of odd correlations.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.LatticeFieldTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.LatticeFieldTheory

variable {J : Sym2 (Fin 3) → ℝ}

/-- The Hamiltonian of a chain of three sites. -/
theorem hamiltonian_fin_three (hJ : J s(0, 2) = 0) (φ : Fin 3 → ℝ) :
    hamiltonian J φ = -(J s(0, 1) * (φ 0 * φ 1) + J s(1, 2) * (φ 1 * φ 2)) := by
  simp [hamiltonian_eq_sum_sum, Fin.sum_univ_three, hJ, Sym2.eq_swap (a := (1 : Fin 3)) (b := 0),
    Sym2.eq_swap (a := (2 : Fin 3))]
  ring

/-- For a product of two signs `s`, `exp (t s) = cosh t + s sinh t`. -/
private theorem exp_mul_of_sign {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ) :
    Real.exp (t * s) = Real.cosh t + s * Real.sinh t := by
  rcases hs with rfl | rfl
  · simp [Real.cosh_add_sinh]
  · simp [← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- A monomial in three independent signs integrates to `1` if all exponents are even, and to `0`
otherwise. -/
private theorem integral_monomial (A : Fin 3 → ℕ) :
    ∫ φ : Fin 3 → ℝ, ∏ i, φ i ^ A i ∂(Measure.pi fun _ ↦ rademacherMeasure) =
      ∏ i, if Even (A i) then 1 else 0 := by
  rw [integral_fintype_prod_eq_prod (fun i t ↦ t ^ A i)]
  simp

/-- The unnormalized correlations of the Ising chain, expanded in the bond variables. -/
private theorem integral_exp_mul_monomial (hJ : J s(0, 2) = 0) (A : Fin 3 → ℕ) :
    ∫ φ : Fin 3 → ℝ, Real.exp (-hamiltonian J φ) * ∏ i, φ i ^ A i
        ∂(Measure.pi fun _ ↦ rademacherMeasure) =
      Real.cosh (J s(0, 1)) * Real.cosh (J s(1, 2)) * (∏ i, if Even (A i) then 1 else 0) +
      Real.sinh (J s(0, 1)) * Real.cosh (J s(1, 2)) *
        (∏ i, if Even (A i + ![1, 1, 0] i) then 1 else 0) +
      Real.cosh (J s(0, 1)) * Real.sinh (J s(1, 2)) *
        (∏ i, if Even (A i + ![0, 1, 1] i) then 1 else 0) +
      Real.sinh (J s(0, 1)) * Real.sinh (J s(1, 2)) *
        (∏ i, if Even (A i + ![1, 2, 1] i) then 1 else 0) := by
  have hint (B : Fin 3 → ℕ) : Integrable (fun φ : Fin 3 → ℝ ↦ ∏ i, φ i ^ B i)
      (Measure.pi fun _ ↦ rademacherMeasure) :=
    Integrable.fintype_prod fun _ ↦ integrable_rademacherMeasure _
  have hsign (i : Fin 3) : ∀ᵐ φ : Fin 3 → ℝ ∂(Measure.pi fun _ ↦ rademacherMeasure),
      φ i = 1 ∨ φ i = -1 :=
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (measurePreserving_eval _ i).map_eq
  have hexp : (fun φ : Fin 3 → ℝ ↦ Real.exp (-hamiltonian J φ) * ∏ i, φ i ^ A i)
      =ᵐ[Measure.pi fun _ ↦ rademacherMeasure] fun φ ↦
      Real.cosh (J s(0, 1)) * Real.cosh (J s(1, 2)) * ∏ i, φ i ^ A i +
      Real.sinh (J s(0, 1)) * Real.cosh (J s(1, 2)) * ∏ i, φ i ^ (A i + ![1, 1, 0] i) +
      Real.cosh (J s(0, 1)) * Real.sinh (J s(1, 2)) * ∏ i, φ i ^ (A i + ![0, 1, 1] i) +
      Real.sinh (J s(0, 1)) * Real.sinh (J s(1, 2)) * ∏ i, φ i ^ (A i + ![1, 2, 1] i) := by
    filter_upwards [hsign 0, hsign 1, hsign 2] with φ h0 h1 h2
    have h01 : φ 0 * φ 1 = 1 ∨ φ 0 * φ 1 = -1 := by
      rcases h0 with h | h <;> rcases h1 with h' | h' <;> simp [h, h']
    have h12 : φ 1 * φ 2 = 1 ∨ φ 1 * φ 2 = -1 := by
      rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
    rw [hamiltonian_fin_three hJ, neg_neg, Real.exp_add, exp_mul_of_sign h01, exp_mul_of_sign h12]
    simp only [Fin.prod_univ_three, pow_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [integral_congr_ae hexp, integral_add, integral_add, integral_add]
  · simp_rw [integral_const_mul, integral_monomial]
  · exact (hint _).const_mul _
  · exact (hint _).const_mul _
  · exact ((hint _).const_mul _).add ((hint _).const_mul _)
  · exact (hint _).const_mul _
  · exact (((hint _).const_mul _).add ((hint _).const_mul _)).add ((hint _).const_mul _)
  · exact (hint _).const_mul _

/-- The partition function of the Ising chain with three sites is `cosh J₀₁ * cosh J₁₂`. -/
theorem toReal_partitionFunction_isingChain (hJ : J s(0, 2) = 0) :
    (partitionFunction J rademacherMeasure).toReal =
      Real.cosh (J s(0, 1)) * Real.cosh (J s(1, 2)) := by
  have h := integral_exp_mul_monomial hJ 0
  simpa [toReal_partitionFunction, Fin.prod_univ_three] using h

/-- The correlation functions of the Ising chain are ratios of unnormalized correlations. -/
private theorem integral_monomial_gibbsMeasure (hJ : J s(0, 2) = 0) (A : Fin 3 → ℕ) :
    ∫ φ, ∏ i, φ i ^ A i ∂gibbsMeasure J rademacherMeasure =
      (Real.cosh (J s(0, 1)) * Real.cosh (J s(1, 2)) * (∏ i, if Even (A i) then 1 else 0) +
      Real.sinh (J s(0, 1)) * Real.cosh (J s(1, 2)) *
        (∏ i, if Even (A i + ![1, 1, 0] i) then 1 else 0) +
      Real.cosh (J s(0, 1)) * Real.sinh (J s(1, 2)) *
        (∏ i, if Even (A i + ![0, 1, 1] i) then 1 else 0) +
      Real.sinh (J s(0, 1)) * Real.sinh (J s(1, 2)) *
        (∏ i, if Even (A i + ![1, 2, 1] i) then 1 else 0)) /
        (Real.cosh (J s(0, 1)) * Real.cosh (J s(1, 2))) := by
  rw [← integral_exp_mul_monomial hJ, integral_gibbsMeasure,
    toReal_partitionFunction_isingChain hJ, ← integral_div]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]

/-- On the Ising chain, `⟨σ₀ σ₁⟩ = tanh J₀₁`. -/
theorem integral_zero_mul_one_isingChain (hJ : J s(0, 2) = 0) :
    ∫ φ, φ 0 * φ 1 ∂gibbsMeasure J rademacherMeasure = Real.tanh (J s(0, 1)) := by
  have h : ∫ φ, φ 0 * φ 1 ∂gibbsMeasure J rademacherMeasure =
      Real.sinh (J s(0, 1)) * Real.cosh (J s(1, 2)) /
        (Real.cosh (J s(0, 1)) * Real.cosh (J s(1, 2))) := by
    simpa [Fin.prod_univ_three, Nat.even_add_one] using
      integral_monomial_gibbsMeasure hJ ![1, 1, 0]
  rw [h, Real.tanh_eq_sinh_div_cosh, mul_div_mul_right _ _ (Real.cosh_pos _).ne']

/-- On the Ising chain, `⟨σ₁ σ₂⟩ = tanh J₁₂`. -/
theorem integral_one_mul_two_isingChain (hJ : J s(0, 2) = 0) :
    ∫ φ, φ 1 * φ 2 ∂gibbsMeasure J rademacherMeasure = Real.tanh (J s(1, 2)) := by
  have h : ∫ φ, φ 1 * φ 2 ∂gibbsMeasure J rademacherMeasure =
      Real.cosh (J s(0, 1)) * Real.sinh (J s(1, 2)) /
        (Real.cosh (J s(0, 1)) * Real.cosh (J s(1, 2))) := by
    simpa [Fin.prod_univ_three, Nat.even_add_one] using
      integral_monomial_gibbsMeasure hJ ![0, 1, 1]
  rw [h, Real.tanh_eq_sinh_div_cosh, mul_div_mul_left _ _ (Real.cosh_pos _).ne']

/-- On the Ising chain, `⟨σ₀ σ₂⟩ = tanh J₀₁ * tanh J₁₂`. -/
theorem integral_zero_mul_two_isingChain (hJ : J s(0, 2) = 0) :
    ∫ φ, φ 0 * φ 2 ∂gibbsMeasure J rademacherMeasure =
      Real.tanh (J s(0, 1)) * Real.tanh (J s(1, 2)) := by
  have h : ∫ φ, φ 0 * φ 2 ∂gibbsMeasure J rademacherMeasure =
      Real.sinh (J s(0, 1)) * Real.sinh (J s(1, 2)) /
        (Real.cosh (J s(0, 1)) * Real.cosh (J s(1, 2))) := by
    simpa [Fin.prod_univ_three, Nat.even_add_one] using
      integral_monomial_gibbsMeasure hJ ![1, 0, 1]
  rw [h, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_mul_div_comm]

/-- On a homogeneous chain the reflection `0 ↔ 2` is a symmetry, so `⟨φ₀ φ₁⟩ = ⟨φ₁ φ₂⟩` for every
single-site measure. -/
theorem integral_zero_mul_one_eq_integral_one_mul_two (h : J s(0, 1) = J s(1, 2))
    (ρ : Measure ℝ) :
    ∫ φ, φ 0 * φ 1 ∂gibbsMeasure J ρ = ∫ φ, φ 1 * φ 2 ∂gibbsMeasure J ρ := by
  rw [← integral_comp_perm_gibbsMeasure (Equiv.swap 0 2) ?_ fun φ ↦ φ 0 * φ 1]
  · simp [Equiv.swap_apply_of_ne_of_ne, mul_comm]
  · intro x y
    fin_cases x <;> fin_cases y <;>
      simp [Equiv.swap_apply_of_ne_of_ne, h, Sym2.eq_swap (a := (2 : Fin 3)),
        Sym2.eq_swap (a := (1 : Fin 3)) (b := 0)]

/-- On an inhomogeneous Ising chain the reflection `0 ↔ 2` is not a symmetry:
`⟨σ₀ σ₁⟩ ≠ ⟨σ₁ σ₂⟩`. -/
theorem integral_zero_mul_one_ne_integral_one_mul_two (hJ : J s(0, 2) = 0)
    (h : J s(0, 1) ≠ J s(1, 2)) :
    ∫ φ, φ 0 * φ 1 ∂gibbsMeasure J rademacherMeasure ≠
      ∫ φ, φ 1 * φ 2 ∂gibbsMeasure J rademacherMeasure := by
  rw [integral_zero_mul_one_isingChain hJ, integral_one_mul_two_isingChain hJ]
  exact Real.tanh_injective.ne h

/-- For the single-site measure `(δ₀ + δ₁) / 2`, which is not even, the mean spin on one site is
`1 / 2`, not `0`. -/
theorem integral_apply_gibbsMeasure_half_dirac (J : Sym2 (Fin 1) → ℝ) :
    ∫ φ, φ 0 ∂gibbsMeasure J
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1) = 1 / 2 := by
  set ρ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 with hρ
  have : IsProbabilityMeasure ρ := ⟨by simp [hρ, ENNReal.inv_two_add_inv_two]⟩
  rw [gibbsMeasure_of_subsingleton, ← integral_map (φ := fun φ : Fin 1 → ℝ ↦ φ 0)
    (f := fun t ↦ t) (measurable_pi_apply 0).aemeasurable (by fun_prop),
    (measurePreserving_eval (fun _ ↦ ρ) 0).map_eq,
    hρ, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp

end TauCeti.Examples.LatticeFieldTheory
