/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.NumberTheory.ModularForms.EllipticPoints
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# First jets of weak modular forms at `ρ`

Differentiating the weight-`k` slash law at the fixed point `ρ` shows that the first jet has
weight `k + 2`. Consequently, if a weak form on a subgroup containing `S * T` vanishes at `ρ`,
then its normalized derivative also vanishes there unless `6 ∣ k + 2`. In weight two its value
and first jet both vanish under the same subgroup hypothesis.

The final result applies this directly to the scalar product of weak forms of complementary
weights `k` and `2 - k`. This vanishing jet at `ρ` is the local elliptic-point input used when
pairing forms of complementary weights.

## Main results

* `TauCeti.IsWeakForm.normalizedDerivOfComplex_apply_ρ_eq_zero_of_not_dvd_add_two`.
* `TauCeti.IsWeakForm.normalizedDerivOfComplex_apply_ρ_eq_zero_of_weight_two`.
* `TauCeti.IsWeakForm.normalizedDerivOfComplex_mul_apply_ρ_eq_zero_of_complementary_weight`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Proposition 3.4 and Theorem 3.5. These motivate the
  complementary-weight consumer; the proof below is direct from the slash law.
-/

public section

open UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped Derivative MatrixGroups ModularForm

namespace TauCeti.IsWeakForm

/-- If a weak form on a subgroup containing `S * T` vanishes at `ρ`, its normalized first
derivative vanishes there unless the shifted weight `k + 2` is divisible by six. -/
theorem normalizedDerivOfComplex_apply_ρ_eq_zero_of_not_dvd_add_two
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (hf : IsWeakForm Γ k f)
    (hST : S * T ∈ Γ) (hfρ : f ρ = 0) (hk : ¬ (6 : ℤ) ∣ k + 2) : D f ρ = 0 := by
  have hD := congrFun
    (Derivative.normalizedDerivOfComplex_SL_slash (k := k) hf.mdifferentiable (γ := S * T)) ρ
  rw [hf.slash_eq (S * T) hST] at hD
  simp only [Pi.sub_apply, hfρ, mul_zero, sub_zero] at hD
  exact ModularForm.apply_ρ_eq_zero_of_slash_apply_eq hD.symm hk

/-- A weight-two weak form on a subgroup containing `S * T` has zero normalized first
derivative at `ρ`. -/
theorem normalizedDerivOfComplex_apply_ρ_eq_zero_of_weight_two
    {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ} (hf : IsWeakForm Γ 2 f) (hST : S * T ∈ Γ) :
    D f ρ = 0 := by
  have hfρ : f ρ = 0 := ModularForm.apply_ρ_eq_zero_of_slash_apply_eq
    (congrFun (hf.slash_eq (S * T) hST) ρ) (by norm_num)
  exact hf.normalizedDerivOfComplex_apply_ρ_eq_zero_of_not_dvd_add_two
    hST hfρ (by norm_num)

/-- If `f` and `g` are weak forms on a subgroup containing `S * T`, of weights `k` and `2 - k`,
the normalized derivative of `f * g` vanishes at `ρ`. -/
theorem normalizedDerivOfComplex_mul_apply_ρ_eq_zero_of_complementary_weight
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f g : ℍ → ℂ} (hf : IsWeakForm Γ k f)
    (hg : IsWeakForm Γ (2 - k) g) (hST : S * T ∈ Γ) : D (f * g) ρ = 0 := by
  have hfg : IsWeakForm Γ 2 (f * g) := by
    convert hf.mul hg using 1
    ring
  exact hfg.normalizedDerivOfComplex_apply_ρ_eq_zero_of_weight_two hST

end TauCeti.IsWeakForm

end
