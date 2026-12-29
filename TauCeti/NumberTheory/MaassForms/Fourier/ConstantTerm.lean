/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MaassForms.Fourier.Mode
public import TauCeti.NumberTheory.MaassForms.SpectralParameter
import TauCeti.Analysis.ODE.SecondOrder.CauchyEuler

/-!
# The constant term of a Maass form

Let `f` be a Maass form of eigenvalue `λ` and let `c(y)` be its constant term at a regular cusp. By
the mode equation at frequency `0`, `c'' = -λ / y² · c` on `y > 0`, so `c` is a combination of
`y^s` and `y^{1-s}`, `λ = s (1 - s)`, or of `√y` and `√y log y` when `λ = 1/4`. Since `f` is
square-integrable on `Γ₀(N) \ ℍ`, `c` is square-integrable at infinity against `dy / y²`. Hence

* if `λ ≥ 1/4`, the constant term vanishes, so that every Maass form of eigenvalue `λ ≥ 1/4` is a
  cusp form;
* if `λ < 1/4`, only the smaller of the two real powers occurs: `c(y) = β y^{1/2 - t}`, where
  `t = √(1/4 - λ)` is the exceptional parameter. For `λ = 0` this is a constant, as for the constant
  Maass forms.

## Main results

* `TauCeti.MaassForms.IsMaassForm.constantTerm_eq_zero_of_one_quarter_le`: the constant term
  vanishes for `λ ≥ 1/4`.
* `TauCeti.MaassForms.IsMaassForm.exists_constantTerm_eq_of_isExceptional`: the constant term for
  `λ < 1/4`.
* `TauCeti.MaassForms.maassCuspSpace_eq_maassFormSpace_of_one_quarter_le`:
  `S(N, χ, λ) = M(N, χ, λ)` for `λ ≥ 1/4`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
  **53**, AMS, 2002, §3.4 (the constant term of an automorphic form).
-/

public section

open Set UpperHalfPlane MeasureTheory
open scoped MatrixGroups Real

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {σ : SL(2, ℤ)} {f : ℍ → ℂ} {lam y : ℝ}

/-- The constant term of a Maass form at a regular cusp is twice differentiable on `y > 0`, solves
`c'' = -λ / y² · c` there, and is square-integrable at infinity against `dy / y²`. -/
private theorem IsMaassForm.constantTerm_ode [NeZero N] (hf : IsMaassForm N χ lam f)
    (hσ : IsRegularCusp χ σ) :
    DifferentiableOn ℝ (constantTerm N σ f) (Ioi 0) ∧
      DifferentiableOn ℝ (deriv (constantTerm N σ f)) (Ioi 0) ∧
      (∀ y : ℝ, 0 < y →
        deriv (deriv (constantTerm N σ f)) y = -(lam / y ^ 2) * constantTerm N σ f y) ∧
      IntegrableOn (fun y ↦ ‖constantTerm N σ f y‖ ^ 2 / y ^ 2)
        (Ioi (cuspWidthGamma0 N σ : ℝ)) := by
  rw [← fourierModeAt_eq_constantTerm]
  have hG : ContDiffOn ℝ 2 (fourierModeAt N σ f 0) (Ioi 0) :=
    contDiffOn_fourierModeAt (n := 2) (fun z ↦ hf.isSmooth.contDiffAt 2 z) σ 0
  have hG' : ContDiffOn ℝ 1 (deriv (fourierModeAt N σ f 0)) (Ioi 0) :=
    hG.deriv_of_isOpen isOpen_Ioi (by norm_num)
  refine ⟨hG.differentiableOn two_ne_zero, hG'.differentiableOn one_ne_zero, fun y hy ↦ ?_,
    hf.isSquareIntegrable.integrableOn_norm_sq_fourierModeAt_div_sq hf.isAutomorphic
      hf.continuous.aestronglyMeasurable σ 0⟩
  rw [hf.deriv_deriv_fourierModeAt
    (by simpa using hσ.exp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier 0) hy]
  simp

/-- **The constant term of a Maass form of eigenvalue `λ ≥ 1/4` vanishes** at every regular
cusp. -/
theorem IsMaassForm.constantTerm_eq_zero_of_one_quarter_le [NeZero N] (hf : IsMaassForm N χ lam f)
    (hlam : 1 / 4 ≤ lam) (hσ : IsRegularCusp χ σ) (hy : 0 < y) : constantTerm N σ f y = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hf.constantTerm_ode hσ
  exact eqOn_zero_of_deriv_deriv_eq_of_integrableOn hlam h₁ h₂ h₃ h₄ hy

/-- **The constant term of a Maass form of exceptional eigenvalue** `λ < 1/4` at a regular cusp is
`β y^{1/2 - t}`, where `t = √(1/4 - λ)` is the exceptional parameter: the larger power `y^{1/2 + t}`
does not occur. -/
theorem IsMaassForm.exists_constantTerm_eq_of_isExceptional [NeZero N] (hf : IsMaassForm N χ lam f)
    (hlam : IsExceptional lam) (hσ : IsRegularCusp χ σ) :
    ∃ β : ℂ, ∀ y : ℝ, 0 < y →
      constantTerm N σ f y = β * (y ^ (1 / 2 - exceptionalParameter lam) : ℝ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hf.constantTerm_ode hσ
  obtain ⟨β, hβ⟩ :=
    exists_eqOn_mul_rpow_of_deriv_deriv_eq_of_integrableOn (isExceptional_iff.mp hlam) h₁ h₂ h₃ h₄
  exact ⟨β, fun y hy ↦ by rw [exceptionalParameter_def, hβ hy]⟩

/-- **A Maass form of eigenvalue `λ ≥ 1/4` is a cusp form.** -/
theorem IsMaassForm.isMaassCuspForm_of_one_quarter_le [NeZero N] (hf : IsMaassForm N χ lam f)
    (hlam : 1 / 4 ≤ lam) : IsMaassCuspForm N χ lam f :=
  ⟨hf, (isCuspidal_iff_constantTerm_eq_zero hf.isAutomorphic.apply_cuspGeneratorGamma0_smul).mpr
    fun _ hσ _ hy ↦ hf.constantTerm_eq_zero_of_one_quarter_le hlam hσ hy⟩

variable (N χ) in
/-- **`S(N, χ, λ) = M(N, χ, λ)` for `λ ≥ 1/4`.** -/
theorem maassCuspSpace_eq_maassFormSpace_of_one_quarter_le [NeZero N] (hlam : 1 / 4 ≤ lam) :
    maassCuspSpace N χ lam = maassFormSpace N χ lam :=
  (maassCuspSpace_le_maassFormSpace N χ lam).antisymm fun _ hf ↦
    mem_maassCuspSpace.mpr ((mem_maassFormSpace.mp hf).isMaassCuspForm_of_one_quarter_le hlam)

end TauCeti.MaassForms
