/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# First jets of weak modular forms at `ρ`

Differentiating the weight-`k` slash law at the fixed point `ρ` shows that the first jet has
weight `k + 2`.  Consequently, if a weak form vanishes at `ρ`, then its normalized derivative
also vanishes there unless `6 ∣ k + 2`.  In weight two the value and first jet both vanish.

The final results apply this directly to the scalar product of level-one weak forms of
complementary weights `k` and `2 - k`.  They use only the raw `IsWeakForm` interface; no
fundamental matrix, determinant nonvanishing, or vector-valued pairing carrier is assumed.

## Main results

* `TauCeti.IsWeakForm.normalizedDerivOfComplex_apply_ρ_eq_zero_of_not_dvd_add_two`.
* `TauCeti.IsWeakForm.normalizedDerivOfComplex_apply_ρ_eq_zero_of_weight_two`.
* `TauCeti.IsWeakForm.normalizedDerivOfComplex_mul_apply_ρ_eq_zero_of_complementary_weight`.

## Consumer context

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Proposition 3.4 and Theorem 3.5.
-/

public section

open UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped Derivative MatrixGroups ModularForm

namespace TauCeti.IsWeakForm

/-- If a weak form vanishes at `ρ`, its normalized first derivative vanishes there unless the
shifted weight `k + 2` is divisible by six. -/
theorem normalizedDerivOfComplex_apply_ρ_eq_zero_of_not_dvd_add_two
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (hf : IsWeakForm Γ k f)
    (hST : S * T ∈ Γ) (hfρ : f ρ = 0) (hk : ¬ (6 : ℤ) ∣ k + 2) : D f ρ = 0 := by
  have hSTρ : (S * T) • ρ = ρ := stabilizer_ρ.mpr (by simp)
  have hD := congrFun
    (Derivative.normalizedDerivOfComplex_SL_slash (k := k) hf.mdifferentiable (γ := S * T)) ρ
  rw [hf.slash_eq (S * T) hST] at hD
  simp only [Pi.sub_apply, hfρ, mul_zero, sub_zero] at hD
  rw [ModularForm.SL_slash_apply, hSTρ,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    show denom (mapGL ℝ (S * T)) ρ = (ρ : ℂ) + 1 by
      simp [denom, coe_S, coe_T, mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two]] at hD
  by_contra hDf
  have hpow : ((ρ : ℂ) + 1) ^ (-(k + 2)) = 1 := (mul_eq_left₀ hDf).mp hD.symm
  exact hk (by
    have : (6 : ℤ) ∣ -(k + 2) :=
      (isPrimitiveRoot_ρ_add_one.zpow_eq_one_iff_dvd (-(k + 2))).mp hpow
    exact dvd_neg.mp this)

/-- A level-one weak form of weight two has zero normalized first derivative at `ρ`. -/
theorem normalizedDerivOfComplex_apply_ρ_eq_zero_of_weight_two {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ 2 f) : D f ρ = 0 := by
  have hfρ : f ρ = 0 := by
    have hSTρ : (S * T) • ρ = ρ := stabilizer_ρ.mpr (by simp)
    have h := congrFun (hf.slash_eq (S * T) (by simp)) ρ
    rw [ModularForm.SL_slash_apply, hSTρ,
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      show denom (mapGL ℝ (S * T)) ρ = (ρ : ℂ) + 1 by
        simp [denom, coe_S, coe_T, mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two]] at h
    by_contra hfρ
    have hpow : ((ρ : ℂ) + 1) ^ (-2 : ℤ) = 1 := (mul_eq_left₀ hfρ).mp h
    have : (6 : ℤ) ∣ (-2 : ℤ) :=
      (isPrimitiveRoot_ρ_add_one.zpow_eq_one_iff_dvd (-2)).mp hpow
    norm_num at this
  exact hf.normalizedDerivOfComplex_apply_ρ_eq_zero_of_not_dvd_add_two
    (by simp) hfρ (by norm_num)

/-- The complementary-weight scalar pairing has zero normalized first derivative at `ρ`. -/
theorem normalizedDerivOfComplex_mul_apply_ρ_eq_zero_of_complementary_weight
    {k : ℤ} {f g : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (hg : IsWeakForm ⊤ (2 - k) g) :
    D (f * g) ρ = 0 := by
  have hfg : IsWeakForm ⊤ 2 (f * g) := by
    convert hf.mul hg using 1
    ring
  exact hfg.normalizedDerivOfComplex_apply_ρ_eq_zero_of_weight_two

end TauCeti.IsWeakForm

end
