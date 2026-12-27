/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Ising.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Examples.Probability.LatticeFieldTheory.IsingBlock
import TauCeti.Probability.LatticeFieldTheory.Derivative

/-!
# Derivatives of two-point functions in the couplings

Two cases of `∂⟨F⟩/∂J_{xy} = ⟨F φ_x φ_y⟩ - ⟨F⟩ ⟨φ_x φ_y⟩` in which both sides are explicit.

* For two Ising spins, `⟨σ₀ σ₁⟩ = tanh J` and `(σ₀ σ₁)² = 1`, so the derivative of the two-point
  function is `1 - tanh² J`. A formula that counted the pair `{0, 1}` twice would give
  `2 (1 - tanh² J)`.
* At zero coupling the spins are independent, so for an even single-site measure `ρ` and `x ≠ y` the
  derivative of `⟨φ_x φ_y⟩` in `J_{xy}` is `(∫ φ² dρ)²`.
-/

public section

open MeasureTheory TauCeti.LatticeFieldTheory TauCeti.Probability

namespace TauCeti.Examples.LatticeFieldDerivative

/-- For two Ising spins, `⟨(σ₀ σ₁)²⟩ = 1`. -/
theorem integral_mul_mul_mul_gibbsMeasure_fin_two (J : Sym2 (Fin 2) → ℝ) :
    ∫ σ, σ 0 * σ 1 * (σ 0 * σ 1) ∂gibbsMeasure J rademacherMeasure = 1 := by
  rw [integral_gibbsMeasure_rademacherMeasure, Fintype.sum_finTwoArrow, Fintype.sum_finTwoArrow]
  simp [IsingBlock.hamiltonian_fin_two, UnitsInt.univ]
  field_simp

/-- The derivative of the two-point function of two Ising spins, computed from the truncated
correlation, is `1 - tanh² J`. -/
theorem hasDerivAt_integral_mul_gibbsMeasure_fin_two (J : Sym2 (Fin 2) → ℝ) :
    HasDerivAt
      (fun t ↦ ∫ σ, σ 0 * σ 1 ∂gibbsMeasure (Function.update J s(0, 1) t) rademacherMeasure)
      (1 - Real.tanh (J s(0, 1)) ^ 2) (J s(0, 1)) := by
  have h := isAdmissible_rademacherMeasure.hasDerivAt_integral_gibbsMeasure_update
    (F := fun σ : Fin 2 → ℝ ↦ σ 0 * σ 1) (C := 1) (c := 1) (by fun_prop)
    (ae_of_all _ fun σ ↦ by simpa using abs_mul_le_exp_sum_sq σ 0 1) J zero_ne_one
  rwa [integral_mul_mul_mul_gibbsMeasure_fin_two, IsingBlock.integral_mul_gibbsMeasure_fin_two,
    ← sq] at h

/-- At zero coupling, the derivative of `⟨φ_x φ_y⟩` in `J_{xy}`, `x ≠ y`, for an even admissible
single-site probability measure `ρ` is `(∫ φ² dρ)²`. -/
theorem hasDerivAt_integral_mul_gibbsMeasure_zero {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] [ρ.IsNegInvariant] (hρ : IsAdmissible ρ) {x y : V}
    (hxy : x ≠ y) :
    HasDerivAt (fun t ↦ ∫ φ, φ x * φ y ∂gibbsMeasure (Function.update 0 s(x, y) t) ρ)
      ((∫ φ, φ ^ 2 ∂ρ) ^ 2) 0 := by
  have h := hρ.hasDerivAt_integral_gibbsMeasure_update
    (F := fun φ : V → ℝ ↦ φ x * φ y) (C := 1) (c := 1) (by fun_prop)
    (ae_of_all _ fun φ ↦ by simpa using abs_mul_le_exp_sum_sq φ x y) 0 hxy
  -- Under the product measure the two spins are independent with law `ρ`.
  have hprod {f : ℝ → ℝ} (hf : Continuous f) :
      ∫ φ : V → ℝ, f (φ x) * f (φ y) ∂Measure.pi (fun _ ↦ ρ) = (∫ φ, f φ ∂ρ) ^ 2 := by
    have hind := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : V ↦ ρ) (X := fun _ ↦ f)
      fun _ ↦ hf.aemeasurable).indepFun hxy
    have hev (z : V) : ∫ φ : V → ℝ, f (φ z) ∂Measure.pi (fun _ ↦ ρ) = ∫ φ, f φ ∂ρ :=
      integral_comp_eval (μ := fun _ : V ↦ ρ) (i := z) hf.aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral
      (hf.comp (continuous_apply x)).aestronglyMeasurable
      (hf.comp (continuous_apply y)).aestronglyMeasurable, hev, hev, sq]
  have hodd : ∫ φ, φ ∂ρ = 0 := by
    have := integral_neg_eq_self (fun φ : ℝ ↦ φ) ρ
    rw [integral_neg] at this
    linarith
  rw [gibbsMeasure_zero_left, hprod continuous_id'] at h
  simp only [hodd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
    Pi.zero_apply] at h
  rw [← hprod (continuous_pow 2)]
  convert h using 3
  ring

end TauCeti.Examples.LatticeFieldDerivative
