/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.ComplementaryRatio
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Deriv
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.AGM
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Carlson

/-!
# Carlson's parameter of a complex modulus

The Jacobian elliptic functions of modulus `k` are quotients of theta functions with a parameter
`τ` in the upper half-plane for which `λ(τ) = k²`, where `λ` is the modular lambda function. Many
`τ` have this property. When `k²` avoids the two cuts `(-∞, 0]` and `[1, ∞)` there is a canonical
one, the classical `τ = iK′/K` with the two complete integrals in Carlson's form:

`τ = i R_F(0, k², 1) / R_F(0, 1 - k², 1)`.

This file defines it for every complex `k` and proves that off the cuts it lies in the upper
half-plane, that `λ(τ) = k²`, and that the quarter periods `K(τ)` and `K(-1/τ)` of the Jacobian
elliptic functions are the two Carlson integrals. In particular every complex number off the two
cuts is a value of `λ`.

That `τ` lies in the upper half-plane is
`Complex.re_carlsonRF_div_carlsonRF_one_sub_pos`. The identity `λ(τ) = k²` holds for `0 < k < 1`,
where `τ` is on the imaginary axis (`TauCeti.existsUnique_thetaModulus_eq` and
`TauCeti.carlsonRF_thetaModulus_sq_div_carlsonRF_thetaComplModulus_sq`), and both sides are
holomorphic in `k²` on the doubly cut plane, which is connected
(`DifferentiableOn.eqOn_of_forall_thetaModulus_I_mul_sq`). The value of `K(τ)` is then the principal
Carlson formula `TauCeti.carlsonRF_one_sub_modularLambda_of_isPreconnected` on the image of the
doubly cut plane under `k² ↦ τ`, and that of `K(-1/τ)` follows by inversion.

## Main definitions and results

* `Complex.carlsonTau`: Carlson's parameter.
* `Complex.im_carlsonTau_pos`: it lies in the upper half-plane.
* `Complex.modularLambda_carlsonTau`: `λ(carlsonTau k) = k²`.
* `Complex.jacobiK_carlsonTau`, `Complex.jacobiK_neg_one_div_carlsonTau`: the
  quarter periods are `R_F(0, 1 - k², 1)` and `R_F(0, k², 1)`.
* `Complex.analyticOnNhd_I_mul_carlsonRF_div`: the formula for it is holomorphic in the squared
  modulus on the doubly cut plane.
* `Complex.analyticAt_carlsonTau`: it is holomorphic in `k`.
* `Complex.carlsonTau_thetaModulus_I_mul`: it recovers `it` from the modulus at `it`.

## References

* J. V. Armitage and W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006,
  Theorem 5.1, p. 109.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §8.12, pp. 232–233.
* NIST *Digital Library of Mathematical Functions*, 22.2.12, <https://dlmf.nist.gov/22.2.E12>.
-/

public section

open Set TauCeti
open TauCeti.ModularForm (modularLambda)

namespace Complex

/-- **Carlson's parameter** `τ = i R_F(0, k², 1) / R_F(0, 1 - k², 1)` of the modulus `k`, the
classical `iK′/K` (DLMF 22.2.12). It is meant for `k²` off the cuts `(-∞, 0]` and `[1, ∞)`, where
both integrals are principal. -/
noncomputable def carlsonTau (k : ℂ) : ℂ :=
  I * carlsonRF 0 (k ^ 2) 1 / carlsonRF 0 (1 - k ^ 2) 1

/-- The defining formula of Carlson's parameter. -/
theorem carlsonTau_def (k : ℂ) :
    carlsonTau k = I * carlsonRF 0 (k ^ 2) 1 / carlsonRF 0 (1 - k ^ 2) 1 :=
  (rfl)

/-- Carlson's parameter depends on the modulus only through its square. -/
@[simp]
theorem carlsonTau_neg (k : ℂ) : carlsonTau (-k) = carlsonTau k := by
  simp [carlsonTau_def]

/-- Off the cuts, Carlson's parameter lies in the upper half-plane. -/
theorem im_carlsonTau_pos {k : ℂ} (h₁ : k ^ 2 ∈ slitPlane) (h₂ : 1 - k ^ 2 ∈ slitPlane) :
    0 < (carlsonTau k).im := by
  rw [carlsonTau_def, mul_div_assoc, I_mul_im]
  exact re_carlsonRF_div_carlsonRF_one_sub_pos h₁ h₂

/-- Carlson's parameter as a function of the squared modulus is holomorphic on the doubly cut
plane. -/
theorem analyticOnNhd_I_mul_carlsonRF_div :
    AnalyticOnNhd ℂ (fun y ↦ I * carlsonRF 0 y 1 / carlsonRF 0 (1 - y) 1)
      (slitPlane ∩ {y | 1 - y ∈ slitPlane}) := fun y hy ↦ by
  have hR := analyticOnNhd_carlsonRF_middle (x := 0) (Or.inr rfl) one_mem_slitPlane
  exact (analyticAt_const.mul (hR y hy.1)).div
    ((hR _ hy.2).comp (f := fun y : ℂ ↦ 1 - y) (by fun_prop))
    (carlsonRF_zero_left_one_ne_zero hy.2)

/-- Off the cuts, Carlson's parameter is holomorphic in the modulus. -/
theorem analyticAt_carlsonTau {k : ℂ} (h₁ : k ^ 2 ∈ slitPlane) (h₂ : 1 - k ^ 2 ∈ slitPlane) :
    AnalyticAt ℂ carlsonTau k :=
  ((analyticOnNhd_I_mul_carlsonRF_div _ ⟨h₁, h₂⟩).comp (f := fun k : ℂ ↦ k ^ 2)
    (by fun_prop)).congr (.of_forall fun k ↦ (carlsonTau_def k).symm)

/-- Carlson's parameter recovers `it` from the modulus of the theta functions at `it`. -/
@[simp]
theorem carlsonTau_thetaModulus_I_mul {t : ℝ} (ht : 0 < t) :
    carlsonTau (thetaModulus (I * t)) = I * t := by
  rw [carlsonTau_def, one_sub_thetaModulus_sq (by simpa), mul_div_assoc,
    carlsonRF_thetaModulus_sq_div_carlsonRF_thetaComplModulus_sq ht]

/-- **Carlson's parameter inverts the modular lambda function**: for `k²` off the cuts `(-∞, 0]`
and `[1, ∞)`, `λ(i R_F(0, k², 1) / R_F(0, 1 - k², 1)) = k²` (DLMF 22.2.12). -/
theorem modularLambda_carlsonTau {k : ℂ} (h₁ : k ^ 2 ∈ slitPlane) (h₂ : 1 - k ^ 2 ∈ slitPlane) :
    modularLambda (carlsonTau k) = k ^ 2 := by
  rw [carlsonTau_def]
  refine DifferentiableOn.eqOn_of_forall_thetaModulus_I_mul_sq
    (f := fun y ↦ modularLambda (I * carlsonRF 0 y 1 / carlsonRF 0 (1 - y) 1)) (g := fun y ↦ y)
    (AnalyticOnNhd.differentiableOn fun y hy ↦ ?_) differentiableOn_id (fun t ht ↦ ?_) ⟨h₁, h₂⟩
  · refine AnalyticAt.comp (g := modularLambda) (ModularForm.analyticAt_modularLambda ?_)
      (analyticOnNhd_I_mul_carlsonRF_div y hy)
    rw [mul_div_assoc, I_mul_im]
    exact re_carlsonRF_div_carlsonRF_one_sub_pos hy.1 hy.2
  · rw [← carlsonTau_def, carlsonTau_thetaModulus_I_mul ht,
      ModularForm.modularLambda_eq_thetaModulus_sq (by simpa)]

/-- **The quarter period at Carlson's parameter** is Carlson's complete integral: for `k²` off the
cuts, `K(τ) = R_F(0, 1 - k², 1)` at `τ = carlsonTau k`. -/
theorem jacobiK_carlsonTau {k : ℂ} (h₁ : k ^ 2 ∈ slitPlane) (h₂ : 1 - k ^ 2 ∈ slitPlane) :
    jacobiK (carlsonTau k) = carlsonRF 0 (1 - k ^ 2) 1 := by
  -- apply the formula in `τ` on the image of the doubly cut plane, which contains `i` at `k² = 1/2`
  let F (y : ℂ) := I * carlsonRF 0 y 1 / carlsonRF 0 (1 - y) 1
  have hF (y : ℂ) : F y = carlsonTau (sqrt y) := by rw [carlsonTau_def, sq_sqrt]
  have hhalf : (1 / 2 : ℂ) ∈ slitPlane ∩ {y | 1 - y ∈ slitPlane} :=
    ⟨by norm_num [mem_slitPlane_iff], by norm_num [mem_slitPlane_iff]⟩
  have hI : F (1 / 2) = I := by
    simp only [F]
    rw [show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num,
      mul_div_cancel_right₀ _ (carlsonRF_zero_left_one_ne_zero hhalf.1)]
  have h := carlsonRF_one_sub_modularLambda_of_isPreconnected
    (isPreconnected_slitPlane_inter_setOf_one_sub_mem_slitPlane.image F
      analyticOnNhd_I_mul_carlsonRF_div.continuousOn)
    (forall_mem_image.2 fun y hy ↦ by
      rw [hF]
      exact im_carlsonTau_pos (by simpa using hy.1) (by simpa using hy.2))
    (forall_mem_image.2 fun y hy ↦ by
      rw [hF, modularLambda_carlsonTau (by simpa using hy.1) (by simpa using hy.2), sq_sqrt]
      exact hy.2)
    (t := 1) (n := 0) ⟨1 / 2, hhalf, by simpa using hI⟩
    (τ := carlsonTau k) ⟨k ^ 2, ⟨h₁, h₂⟩, (carlsonTau_def k).symm⟩
  rw [jacobiK_def, ← h, modularLambda_carlsonTau h₁ h₂]

/-- **The complementary quarter period at Carlson's parameter** is the complementary complete
integral: for `k²` off the cuts, `K(-1/τ) = R_F(0, k², 1)` at `τ = carlsonTau k`. -/
theorem jacobiK_neg_one_div_carlsonTau {k : ℂ} (h₁ : k ^ 2 ∈ slitPlane)
    (h₂ : 1 - k ^ 2 ∈ slitPlane) :
    jacobiK (-1 / carlsonTau k) = carlsonRF 0 (k ^ 2) 1 := by
  have h0 : carlsonRF 0 (1 - k ^ 2) 1 ≠ 0 := carlsonRF_zero_left_one_ne_zero h₂
  rw [jacobiK_neg_inv, jacobiK_carlsonTau h₁ h₂, carlsonTau_def]
  field_simp
  linear_combination -carlsonRF 0 (k ^ 2) 1 * I_sq

end Complex
