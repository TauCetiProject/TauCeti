/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Functional

import Mathlib.Analysis.Calculus.FDeriv.Star
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth

/-!
# The mixed Eichler integrand

Let `f` and `g` be cusp forms of weight `k = w + 2` on an arithmetic subgroup, `E_f` and `E_g`
their Eichler functionals (`TauCeti.eichlerFunctional`), and `a`, `b` two linear functionals on the
binary forms `V_w` of degree `w`. Write `Q_u = (X - uY)ʷ`. The **mixed Eichler integrand** is

`G(τ) = f(τ) · (conj (E_f(τ)(Q_(conj τ)) - a(Q_(conj τ))) + E_g(τ)(Q_τ) - b(Q_τ))`

(`TauCeti.mixedEichlerIntegrand f g a b`). Its holomorphic part `f · (E_g - b)` and the conjugate
of `E_f - a`, which is antiholomorphic, make it a one-form `G(τ) dτ` with

`\bar∂G = -f · conj f · (conj τ - τ)ʷ = -(-2i)ʷ |f(τ)|² (Im τ)ʷ`

(`TauCeti.conjWirtingerDeriv_mixedEichlerIntegrand`): the Petersson density of `f`, up to a
constant. Under `σ ∈ SL(2, ℤ)`, `G ∣[2] σ` is the mixed integrand of `f ∣[k] σ` and `g ∣[k] σ`,
with the functionals `a`, `b` corrected by the periods of the transformation law of the Eichler
functional (`TauCeti.mixedEichlerIntegrand_slash`); in particular it is again real `C¹`, its `\bar∂`
is the Petersson density of `f ∣[k] σ`, and it tends to `0` at `i∞` on vertical strips, since
`f ∣[k] σ` decays exponentially while the Eichler functionals grow polynomially.

For `σ = γ` in the level, `G ∣[2] γ = G` exactly when the period cocycle of `f` plus the conjugate
of that of `g` is the coboundary of `(a, b)`: this is how Petersson detection of period cocycles
reads the cocycle condition.

## Main definitions

* `TauCeti.mixedEichlerIntegrand f g a b`: the mixed Eichler integrand.

## Main results

* `TauCeti.contDiffOn_mixedEichlerIntegrand`: it is real `C¹` on `ℍ`.
* `TauCeti.conjWirtingerDeriv_mixedEichlerIntegrand`: its `\bar∂` is `-f · conj f · (conj τ - τ)ʷ`.
* `TauCeti.tendsto_mixedEichlerIntegrand`: it tends to `0` at `i∞` on vertical strips.
* `TauCeti.mixedEichlerIntegrand_slash_apply`, `TauCeti.mixedEichlerIntegrand_slash`: the
  transformation law under `SL(2, ℤ)`.
* `TauCeti.exists_mixedEichlerIntegrand_slash`: its slash by `σ ∈ SL(2, ℤ)` is the mixed
  integrand of the translates of `f` and `g`, cusp forms on the conjugate subgroup.
* `TauCeti.conjWirtingerDeriv_mixedEichlerIntegrand_slash`: the `\bar∂` of that slash is the
  Petersson density of `f ∣[k] σ`, up to the same factor.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §8.2.
* Wiese, *Computational arithmetic of modular forms*, Proposition 6.14, pp. 69–70.
-/

public section

open Asymptotics Complex Filter MeasureTheory MvPolynomial Set Matrix Matrix.SpecialLinearGroup
  MulOpposite
open TauCeti.ModularSymbols
open UpperHalfPlane hiding I
open scoped Real Nat Topology Manifold MatrixGroups ModularForm OnePoint ComplexConjugate

namespace TauCeti

variable {w : ℕ}

section Algebra

private theorem apply_linearFormPow_neg_one (ℓ : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ)
    (u : ℂ) :
    ℓ (linearFormPow ℂ w (-u) (-1)) =
      ∑ j : Fin (w + 1), (w.choose j : ℂ) * (-u) ^ (w - j) * ℓ (binaryFormMonomialBasis ℂ w j) := by
  simp [linearFormPow_eq_sum, map_sum, map_smul]

private theorem sum_choose_mul_neg_pow_mul_pow (u z : ℂ) :
    ∑ j : Fin (w + 1), (w.choose j : ℂ) * (-u) ^ (w - j) * z ^ (j : ℕ) = (z - u) ^ w := by
  rw [sub_eq_add_neg, add_pow, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `(X - uY)ʷ ∣ σ⁻¹ = (cu + d)ʷ (X - (σ • u) Y)ʷ`. -/
private theorem binaryFormRep_inv_linearFormPow (σ : SL(2, ℤ)) {u : ℂ}
    (hu : (σ 1 0 : ℂ) * u + σ 1 1 ≠ 0) :
    binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
        (linearFormPow ℂ w (-u) (-1)) =
      ((σ 1 0 : ℂ) * u + σ 1 1) ^ w •
        linearFormPow ℂ w (-(((σ 0 0 : ℂ) * u + σ 0 1) / ((σ 1 0 : ℂ) * u + σ 1 1))) (-1) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, ← linearFormPow_mul_mul]
  have h := binaryFormRep_adjugate_linearFormPow (R := ℂ) (w := w)
    (σ : Matrix (Fin 2) (Fin 2) ℤ) ![-u, -1]
  have e0 : ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ) *ᵥ ![-u, -1]) 0 =
      -((σ 0 0 : ℂ) * u + σ 0 1) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have e1 : ((σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ) *ᵥ ![-u, -1]) 1 =
      -((σ 1 0 : ℂ) * u + σ 1 1) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, e0, e1, mul_neg, mul_div_cancel₀ _ hu, mul_neg, mul_one]

private theorem binaryFormRep_op_apply_inv (σ : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℂ w) :
    binaryFormRep ℂ w (op (σ : Matrix (Fin 2) (Fin 2) ℤ))
      (binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) P) = P := by
  rw [← binaryFormRep_op_mul_apply, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, op_one, map_one, one_apply_eq_self]

/-- The algebraic core of the transformation law: if `A' (P ∣ σ) = A P + K P` for every `P`, the
value of `A - a` at `Q_{σ • u}` is that of `A' - (K + a) ∘ (· ∣ σ⁻¹)` at `Q_u`, divided by
`(cu + d)ʷ`. -/
private theorem apply_linearFormPow_sub_eq (σ : SL(2, ℤ))
    (A A' a : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) (K : homogeneousSubmodule (Fin 2) ℂ w → ℂ)
    (hrel : ∀ P, A' (binaryFormRep ℂ w (op (σ : Matrix (Fin 2) (Fin 2) ℤ)) P) = A P + K P)
    {u : ℂ} (hu : (σ 1 0 : ℂ) * u + σ 1 1 ≠ 0) :
    A (linearFormPow ℂ w (-(((σ 0 0 : ℂ) * u + σ 0 1) / ((σ 1 0 : ℂ) * u + σ 1 1))) (-1)) -
        a (linearFormPow ℂ w (-(((σ 0 0 : ℂ) * u + σ 0 1) / ((σ 1 0 : ℂ) * u + σ 1 1))) (-1)) =
      (((σ 1 0 : ℂ) * u + σ 1 1) ^ w)⁻¹ * (A' (linearFormPow ℂ w (-u) (-1)) -
        (K (binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
            (linearFormPow ℂ w (-u) (-1))) +
          a (binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
            (linearFormPow ℂ w (-u) (-1))))) := by
  set R := binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
    (linearFormPow ℂ w (-u) (-1)) with hR
  have hA' : A' (linearFormPow ℂ w (-u) (-1)) = A R + K R := by
    rw [← hrel, hR, binaryFormRep_op_apply_inv]
  rw [hA', hR, binaryFormRep_inv_linearFormPow σ hu, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  set P' := linearFormPow ℂ w (-(((σ 0 0 : ℂ) * u + σ 0 1) / ((σ 1 0 : ℂ) * u + σ 1 1))) (-1)
  have hj : (((σ 1 0 : ℂ) * u + σ 1 1) ^ w)⁻¹ * ((σ 1 0 : ℂ) * u + σ 1 1) ^ w = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ hu)
  linear_combination (a P' - A P') * hj

private theorem coe_specialLinearGroup_smul (σ : SL(2, ℤ)) (τ : ℍ) :
    ((σ • τ : ℍ) : ℂ) = ((σ 0 0 : ℂ) * τ + σ 0 1) / ((σ 1 0 : ℂ) * τ + σ 1 1) := by
  rw [coe_specialLinearGroup_apply]
  simp

end Algebra

section Calculus

/-- The `\bar∂` of `h · (conj u + v)` for holomorphic `h`, `u`, `v` is `h · conj u'`. -/
private theorem conjWirtingerDeriv_mul_conj_add {h u v : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z) :
    conjWirtingerDeriv (fun z ↦ h z * (conj (u z) + v z)) z 1 = h z * conj (deriv u z) := by
  have hu' : DifferentiableAt ℝ (fun z ↦ conj (u z)) z := (hu.restrictScalars ℝ).star
  have hw : DifferentiableAt ℝ (fun z ↦ conj (u z) + v z) z := hu'.add (hv.restrictScalars ℝ)
  have h1 := conjWirtingerDeriv_smul_apply (c := h) (g := fun z ↦ conj (u z) + v z)
    (hh.restrictScalars ℝ) hw (1 : ℂ)
  simp only [smul_eq_mul] at h1
  rw [h1, hh.conjWirtingerDeriv_eq_zero,
    show (fun z ↦ conj (u z) + v z) = (fun z ↦ conj (u z)) + v from rfl,
    conjWirtingerDeriv_add hu' (hv.restrictScalars ℝ), hv.conjWirtingerDeriv_eq_zero, add_zero,
    conjWirtingerDeriv_conj_comp_apply, hu.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  simp

private theorem contDiffOn_mul_conj_add {h u v : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) (hu : DifferentiableOn ℂ u U) (hv : DifferentiableOn ℂ v U) :
    ContDiffOn ℝ 1 (fun z ↦ h z * (conj (u z) + v z)) U := by
  have hh' := (hh.contDiffOn hU (n := 1)).restrict_scalars ℝ
  have hu' := (hu.contDiffOn hU (n := 1)).restrict_scalars ℝ
  have hv' := (hv.contDiffOn hU (n := 1)).restrict_scalars ℝ
  exact hh'.mul ((conjCLE.contDiff.comp_contDiffOn hu').add hv')

end Calculus

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}
  [CuspFormClass F 𝒢 k] [𝒢.IsArithmetic]

section Integrand

variable (w) in
/-- **The mixed Eichler integrand**
`f(τ) · (conj (E_f(τ)(Q_(conj τ)) - a(Q_(conj τ))) + E_g(τ)(Q_τ) - b(Q_τ))` of two cusp forms
`f`, `g` and two functionals `a`, `b` on the binary forms of degree `w`, where `Q_u = (X - uY)ʷ`. -/
noncomputable def mixedEichlerIntegrand (f g : F)
    (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) (τ : ℍ) : ℂ :=
  f τ * (conj (eichlerFunctional ℂ w f τ (linearFormPow ℂ w (-conj (τ : ℂ)) (-1)) -
      a (linearFormPow ℂ w (-conj (τ : ℂ)) (-1))) +
    (eichlerFunctional ℂ w g τ (linearFormPow ℂ w (-(τ : ℂ)) (-1)) -
      b (linearFormPow ℂ w (-(τ : ℂ)) (-1))))

theorem mixedEichlerIntegrand_apply (f g : F) (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ)
    (τ : ℍ) :
    mixedEichlerIntegrand w f g a b τ =
      f τ * (conj (eichlerFunctional ℂ w f τ (linearFormPow ℂ w (-conj (τ : ℂ)) (-1)) -
          a (linearFormPow ℂ w (-conj (τ : ℂ)) (-1))) +
        (eichlerFunctional ℂ w g τ (linearFormPow ℂ w (-(τ : ℂ)) (-1)) -
          b (linearFormPow ℂ w (-(τ : ℂ)) (-1)))) :=
  (rfl)

private theorem mixedEichlerIntegrand_eq_sum (f g : F)
    (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) (τ : ℍ) :
    mixedEichlerIntegrand w f g a b τ = ∑ j : Fin (w + 1),
      f τ * ((w.choose j : ℂ) * (-(τ : ℂ)) ^ (w - j)) *
        (conj (eichlerFunctional ℂ w f τ (binaryFormMonomialBasis ℂ w j) -
            a (binaryFormMonomialBasis ℂ w j)) +
          (eichlerFunctional ℂ w g τ (binaryFormMonomialBasis ℂ w j) -
            b (binaryFormMonomialBasis ℂ w j))) := by
  simp only [mixedEichlerIntegrand, apply_linearFormPow_neg_one, ← Finset.sum_sub_distrib,
    ← mul_sub, map_sum, map_mul, map_pow, map_neg, map_natCast, conj_conj,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem hasDerivAt_eichlerFunctional_binaryFormMonomialBasis (f : F) {z : ℂ}
    (hz : 0 < z.im) (j : Fin (w + 1)) :
    HasDerivAt
      (fun z : ℂ ↦ eichlerFunctional ℂ w f (ofComplex z) (binaryFormMonomialBasis ℂ w j))
      (-(f (ofComplex z) * z ^ (j : ℕ))) z := by
  have h := CuspFormClass.hasDerivAt_eichlerFunctional f (binaryFormMonomialBasis ℂ w j)
    (ofComplex z)
  rw [ofComplex_apply_of_im_pos hz] at h ⊢
  simpa [periodIntegrand_apply] using h

/-- **The `\bar∂` of the mixed integrand** is `-f · conj f · (conj τ - τ)ʷ`: only the conjugate
of `E_f` is not holomorphic, and its `\bar∂` is the conjugate of
`-f(τ) Q_(conj τ)(τ, 1) = -f(τ) (τ - conj τ)ʷ`. -/
theorem conjWirtingerDeriv_mixedEichlerIntegrand (f g : F)
    (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) {z : ℂ} (hz : 0 < z.im) :
    conjWirtingerDeriv (fun z ↦ mixedEichlerIntegrand w f g a b (ofComplex z)) z 1 =
      -(f (ofComplex z) * conj (f (ofComplex z))) * (conj z - z) ^ w := by
  set U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hf : DifferentiableOn ℂ (fun z ↦ f (ofComplex z)) U :=
    mdifferentiable_iff.mp (ModularFormClass.holo f)
  set h : Fin (w + 1) → ℂ → ℂ := fun j z ↦ f (ofComplex z) * ((w.choose j : ℂ) * (-z) ^ (w - j))
  set u : Fin (w + 1) → ℂ → ℂ := fun j z ↦
    eichlerFunctional ℂ w f (ofComplex z) (binaryFormMonomialBasis ℂ w j) -
      a (binaryFormMonomialBasis ℂ w j)
  set v : Fin (w + 1) → ℂ → ℂ := fun j z ↦
    eichlerFunctional ℂ w g (ofComplex z) (binaryFormMonomialBasis ℂ w j) -
      b (binaryFormMonomialBasis ℂ w j)
  have hdh (j : Fin (w + 1)) : DifferentiableAt ℂ (h j) z :=
    ((hf z hz).differentiableAt (hU.mem_nhds hz)).mul (by fun_prop)
  have hdu (j : Fin (w + 1)) : HasDerivAt (u j) (-(f (ofComplex z) * z ^ (j : ℕ))) z :=
    (hasDerivAt_eichlerFunctional_binaryFormMonomialBasis f hz j).sub_const _
  have hdv (j : Fin (w + 1)) : DifferentiableAt ℂ (v j) z :=
    (hasDerivAt_eichlerFunctional_binaryFormMonomialBasis g hz j).differentiableAt.sub_const _
  have heq : (fun z ↦ mixedEichlerIntegrand w f g a b (ofComplex z)) =ᶠ[𝓝 z]
      fun z ↦ ∑ j, h j z * (conj (u j z) + v j z) := by
    filter_upwards [hU.mem_nhds hz] with z' hz'
    rw [mixedEichlerIntegrand_eq_sum]
    simp only [h, u, v, ofComplex_apply_of_im_pos hz']
  have hdj : ∀ j ∈ (Finset.univ : Finset (Fin (w + 1))),
      DifferentiableAt ℝ (fun z ↦ h j z * (conj (u j z) + v j z)) z := fun j _ ↦
    ((hdh j).restrictScalars ℝ).mul ((((hdu j).differentiableAt.restrictScalars ℝ).star).add
      ((hdv j).restrictScalars ℝ))
  rw [heq.conjWirtingerDeriv_eq, conjWirtingerDeriv_fun_sum
      (g := fun j z ↦ h j z * (conj (u j z) + v j z)) hdj,
    show ∀ L : Fin (w + 1) → ℂ →L⋆[ℂ] ℂ, (∑ j, L j) 1 = ∑ j, L j 1 from fun L ↦ by simp,
    Finset.sum_congr rfl fun j _ ↦ conjWirtingerDeriv_mul_conj_add (hdh j)
      (hdu j).differentiableAt (hdv j)]
  simp only [h, (hdu _).deriv, map_neg, map_mul, map_pow]
  rw [← sum_choose_mul_neg_pow_mul_pow z (conj z), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The mixed integrand is real `C¹` on the upper half-plane. -/
theorem contDiffOn_mixedEichlerIntegrand (f g : F)
    (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) :
    ContDiffOn ℝ 1 (fun z ↦ mixedEichlerIntegrand w f g a b (ofComplex z)) {z : ℂ | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hf : DifferentiableOn ℂ (fun z ↦ f (ofComplex z)) {z : ℂ | 0 < z.im} :=
    mdifferentiable_iff.mp (ModularFormClass.holo f)
  have hE (h : F) (j : Fin (w + 1)) (c : ℂ) : DifferentiableOn ℂ
      (fun z ↦ eichlerFunctional ℂ w h (ofComplex z) (binaryFormMonomialBasis ℂ w j) - c)
      {z : ℂ | 0 < z.im} := fun z hz ↦
    ((hasDerivAt_eichlerFunctional_binaryFormMonomialBasis h hz j).differentiableAt.sub_const
      c).differentiableWithinAt
  refine (ContDiffOn.sum (s := Finset.univ) fun (j : Fin (w + 1)) _ ↦ contDiffOn_mul_conj_add hU
    (hf.mul (b := fun z : ℂ ↦ (w.choose j : ℂ) * (-z) ^ (w - j)) (by fun_prop))
    (hE f j (a (binaryFormMonomialBasis ℂ w j)))
    (hE g j (b (binaryFormMonomialBasis ℂ w j)))).congr fun z hz ↦ ?_
  simp only [mixedEichlerIntegrand_eq_sum, Pi.mul_apply, ofComplex_apply_of_im_pos hz]

/-- The mixed integrand tends to `0` at `i∞` on vertical strips: `f` decays exponentially, and
the Eichler functionals grow at most like `(Im τ)ʷ`. -/
theorem tendsto_mixedEichlerIntegrand (f g : F) (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ)
    (x₁ x₂ : ℝ) :
    Tendsto (mixedEichlerIntegrand w f g a b) (atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc x₁ x₂})
      (𝓝 0) := by
  set l := atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc x₁ x₂}
  have : Fact (IsCusp OnePoint.infty 𝒢) := ⟨𝒢.isCusp_of_mem_strictPeriods
    𝒢.strictWidthInfty_pos 𝒢.strictWidthInfty_mem_strictPeriods⟩
  obtain ⟨c, hc, hf⟩ := CuspFormClass.exp_decay_atImInfty' f
  have hconst (z : ℂ) : (fun _ : ℍ ↦ z) =O[l] fun τ ↦ τ.im ^ w :=
    (isBigO_const_one ℝ z l).trans <| ((UpperHalfPlane.isBigO_im_pow_of_le
      (Nat.zero_le w)).mono inf_le_left).congr_left fun τ ↦ pow_zero _
  have hconj {u : ℍ → ℂ} (hu : u =O[l] fun τ ↦ τ.im ^ w) :
      (fun τ ↦ conj (u τ)) =O[l] fun τ ↦ τ.im ^ w :=
    isBigO_norm_left.mp ((isBigO_norm_left.mpr hu).congr_left fun τ ↦ (norm_conj _).symm)
  have hterm (j : Fin (w + 1)) : Tendsto (fun τ ↦ f τ * ((w.choose j : ℂ) *
      (-(τ : ℂ)) ^ (w - j)) * (conj (eichlerFunctional ℂ w f τ (binaryFormMonomialBasis ℂ w j) -
          a (binaryFormMonomialBasis ℂ w j)) +
        (eichlerFunctional ℂ w g τ (binaryFormMonomialBasis ℂ w j) -
          b (binaryFormMonomialBasis ℂ w j)))) l (𝓝 0) := by
    have hpow : (fun τ : ℍ ↦ (w.choose j : ℂ) * (-(τ : ℂ)) ^ (w - j)) =O[l]
        fun τ ↦ τ.im ^ (w - j) :=
      ((UpperHalfPlane.isBigO_coe_im_strip x₁ x₂).neg_left.pow _).const_mul_left _
    set M := binaryFormMonomialBasis ℂ w j
    have hE := (hconj ((CuspFormClass.isBigO_eichlerFunctional f M x₁ x₂).sub (hconst (a M)))).add
      ((CuspFormClass.isBigO_eichlerFunctional g M x₁ x₂).sub (hconst (b M)))
    refine (UpperHalfPlane.tendsto_mul_of_isBigO_exp inf_le_left hc hf
      ((hpow.mul hE).congr_right fun τ ↦ (pow_add _ _ _).symm)).congr fun τ ↦ ?_
    ring
  simpa [funext (mixedEichlerIntegrand_eq_sum f g a b)] using tendsto_finsetSum Finset.univ
    fun j _ ↦ hterm j

end Integrand

section Slash

variable {𝒢' : Subgroup (GL (Fin 2) ℝ)} [𝒢'.IsArithmetic] {F' : Type*} [FunLike F' ℍ ℂ]
  [CuspFormClass F' 𝒢' k]

/-- **The transformation law, pointwise.** Let `f' = f ∣[k] σ` and suppose the Eichler functionals
of `f'` and `g'` transform as `E_{f'}(τ)(P ∣ σ) = E_f(σ • τ)(P) + K_f(P)`, and likewise for `g`.
Then `(G ∣[2] σ)(τ)` is the mixed integrand of `f'`, `g'` at `τ`, with the functionals
`(K_f + a) ∘ (· ∣ σ⁻¹)` and `(K_g + b) ∘ (· ∣ σ⁻¹)`. -/
theorem mixedEichlerIntegrand_slash_apply (hk : k = w + 2) (f g : F)
    (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) (σ : SL(2, ℤ)) (f' g' : F')
    (hf' : ⇑f' = ⇑f ∣[k] σ) (Kf Kg : homogeneousSubmodule (Fin 2) ℂ w → ℂ)
    (hKf : ∀ τ P, eichlerFunctional ℂ w f' τ
      (binaryFormRep ℂ w (op (σ : Matrix (Fin 2) (Fin 2) ℤ)) P) =
        eichlerFunctional ℂ w f (σ • τ) P + Kf P)
    (hKg : ∀ τ P, eichlerFunctional ℂ w g' τ
      (binaryFormRep ℂ w (op (σ : Matrix (Fin 2) (Fin 2) ℤ)) P) =
        eichlerFunctional ℂ w g (σ • τ) P + Kg P) (τ : ℍ) :
    (mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] σ) τ =
      f' τ * (conj (eichlerFunctional ℂ w f' τ (linearFormPow ℂ w (-conj (τ : ℂ)) (-1)) -
          (Kf (binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
              (linearFormPow ℂ w (-conj (τ : ℂ)) (-1))) +
            a (binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
              (linearFormPow ℂ w (-conj (τ : ℂ)) (-1))))) +
        (eichlerFunctional ℂ w g' τ (linearFormPow ℂ w (-(τ : ℂ)) (-1)) -
          (Kg (binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
              (linearFormPow ℂ w (-(τ : ℂ)) (-1))) +
            b (binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
              (linearFormPow ℂ w (-(τ : ℂ)) (-1)))))) := by
  set j : ℂ := (σ 1 0 : ℂ) * τ + σ 1 1 with hj
  have hj0 : j ≠ 0 := by
    rw [hj, ← ModularGroup.denom_apply]
    exact denom_ne_zero _ τ
  have hjbar : (σ 1 0 : ℂ) * conj (τ : ℂ) + σ 1 1 = conj j := by simp [hj]
  have hjbar0 : (σ 1 0 : ℂ) * conj (τ : ℂ) + σ 1 1 ≠ 0 := by
    rw [hjbar]
    exact (map_ne_zero _).mpr hj0
  have hconj : conj ((σ • τ : ℍ) : ℂ) =
      ((σ 0 0 : ℂ) * conj (τ : ℂ) + σ 0 1) / ((σ 1 0 : ℂ) * conj (τ : ℂ) + σ 1 1) := by
    rw [coe_specialLinearGroup_smul]
    simp
  have hf : f (σ • τ) = f' τ * j ^ k := by
    have h := congrFun hf' τ
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply, ← hj] at h
    rw [h, mul_assoc, ← zpow_add₀ hj0, neg_add_cancel, zpow_zero, mul_one]
  have hjk : j ^ k = j ^ w * j ^ 2 := by
    rw [hk, show ((w : ℤ) + 2) = ((w + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_add]
  have hj2 : j ^ (-2 : ℤ) = (j ^ 2)⁻¹ := by
    rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [ModularForm.SL_slash_apply, mixedEichlerIntegrand, hconj, coe_specialLinearGroup_smul,
    apply_linearFormPow_sub_eq σ _ _ a Kf (hKf τ) hjbar0,
    apply_linearFormPow_sub_eq σ _ _ b Kg (hKg τ) (by rwa [← hj]), hf, ModularGroup.denom_apply,
    ← hj, hjbar, hjk, hj2]
  simp only [map_mul, map_inv₀, map_pow, conj_conj]
  field_simp

/-- **The transformation law.** For `f' = f ∣[k] σ` and `g' = g ∣[k] σ`, the slash of the mixed
integrand by `σ ∈ SL(2, ℤ)` is the mixed integrand of `f'` and `g'`, with the functionals `a`, `b`
corrected by the periods: `a' = E_{f'}(i) - (E_f(σ • i) - a) ∘ (· ∣ σ⁻¹)`, and likewise `b'`. -/
theorem mixedEichlerIntegrand_slash (hk : k = w + 2) (f g : F)
    (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) (σ : SL(2, ℤ)) (f' g' : F')
    (hf' : ⇑f' = ⇑f ∣[k] σ) (hg' : ⇑g' = ⇑g ∣[k] σ) :
    mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] σ = mixedEichlerIntegrand w f' g'
      (eichlerFunctional ℂ w f' UpperHalfPlane.I -
        (eichlerFunctional ℂ w f (σ • UpperHalfPlane.I) - a) ∘ₗ
          binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)))
      (eichlerFunctional ℂ w g' UpperHalfPlane.I -
        (eichlerFunctional ℂ w g (σ • UpperHalfPlane.I) - b) ∘ₗ
          binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) := by
  funext τ
  have hKf := CuspFormClass.eichlerFunctional_slash (R := ℂ) hk f σ f' hf'
  have hKg := CuspFormClass.eichlerFunctional_slash (R := ℂ) hk g σ g' hg'
  rw [mixedEichlerIntegrand_slash_apply hk f g a b σ f' g' hf' _ _ hKf hKg τ,
    mixedEichlerIntegrand]
  have key (h : F) (h' : F') (c : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ)
      (hK : ∀ τ P, eichlerFunctional ℂ w h' τ
        (binaryFormRep ℂ w (op (σ : Matrix (Fin 2) (Fin 2) ℤ)) P) =
          eichlerFunctional ℂ w h (mapGL ℝ σ • τ) P +
            cuspIntegral (periodIntegrand h P) ∞ (mapGL ℚ σ • ∞))
      (R : homogeneousSubmodule (Fin 2) ℂ w) :
      cuspIntegral (periodIntegrand h (binaryFormRep ℂ w
          (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) R)) ∞ (mapGL ℚ σ • ∞) +
        c (binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) R) =
      (eichlerFunctional ℂ w h' UpperHalfPlane.I - (eichlerFunctional ℂ w h
        (σ • UpperHalfPlane.I) - c) ∘ₗ
          binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) R := by
    have h1 := hK UpperHalfPlane.I
      (binaryFormRep ℂ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) R)
    rw [binaryFormRep_op_apply_inv] at h1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    change _ = _ - (eichlerFunctional ℂ w h (mapGL ℝ σ • UpperHalfPlane.I) _ - _)
    rw [h1]
    ring
  rw [key f f' a hKf, key g g' b hKg]

end Slash

section Translate

/-- The slash of the mixed integrand by `σ ∈ SL(2, ℤ)` is the mixed integrand of the translates
`f ∣[k] σ` and `g ∣[k] σ`, cusp forms on the conjugate subgroup, for suitable functionals. -/
theorem exists_mixedEichlerIntegrand_slash (hk : k = w + 2) (f g : F)
    (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) (σ : SL(2, ℤ)) :
    ∃ (𝒢' : Subgroup (GL (Fin 2) ℝ)) (_ : 𝒢'.IsArithmetic) (f' g' : CuspForm 𝒢' k)
      (a' b' : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ),
      ⇑f' = ⇑f ∣[k] σ ∧
        mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] σ = mixedEichlerIntegrand w f' g' a' b' := by
  have hσ : ((σ : GL (Fin 2) ℝ))⁻¹ ∈ 𝒮ℒ :=
    inv_mem ⟨σ, (Matrix.SpecialLinearGroup.coe_GL_eq_mapGL σ).symm⟩
  have := Subgroup.isArithmetic_conj_of_mem (K := 𝒢) hσ
  have hf : ⇑(CuspForm.translate f (σ : GL (Fin 2) ℝ)) = ⇑f ∣[k] σ := by
    rw [CuspForm.coe_translate, ModularForm.SL_slash]
  have hg : ⇑(CuspForm.translate g (σ : GL (Fin 2) ℝ)) = ⇑g ∣[k] σ := by
    rw [CuspForm.coe_translate, ModularForm.SL_slash]
  exact ⟨_, this, CuspForm.translate f (σ : GL (Fin 2) ℝ),
    CuspForm.translate g (σ : GL (Fin 2) ℝ), _, _, hf,
    mixedEichlerIntegrand_slash hk f g a b σ _ _ hf hg⟩

/-- The `\bar∂` of the slash of the mixed integrand by `σ ∈ SL(2, ℤ)` is the Petersson density of
`f ∣[k] σ`, up to the factor `-(conj τ - τ)ʷ / (Im τ)ʷ`. -/
theorem conjWirtingerDeriv_mixedEichlerIntegrand_slash (hk : k = w + 2) (f g : F)
    (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) (σ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    conjWirtingerDeriv (fun z ↦ (mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] σ) (ofComplex z))
        z 1 =
      -((⇑f ∣[k] σ) (ofComplex z) * conj ((⇑f ∣[k] σ) (ofComplex z))) * (conj z - z) ^ w := by
  obtain ⟨𝒢', _, f', g', a', b', hf', h⟩ := exists_mixedEichlerIntegrand_slash hk f g a b σ
  rw [h, ← hf']
  exact conjWirtingerDeriv_mixedEichlerIntegrand f' g' a' b' hz

end Translate

end TauCeti
