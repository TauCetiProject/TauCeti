/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Integral
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The vector-valued Eichler integral

Let `f` be a cusp form of weight `k` on an arithmetic subgroup and `V_w` the binary forms of
degree `w` over a commutative semiring `R` mapping to `ℂ`. For `τ ∈ ℍ`, the **Eichler functional**
`TauCeti.eichlerFunctional R w f τ` is the linear functional

`P ↦ ∫_τ^{i∞} f(z) P(z, 1) dz`

on `V_w`, the integral taken along the vertical ray `z = τ + i t`, `t > 0`. It is the vector-valued
Eichler integral of `f`, read on the dual of `V_w`: on `P = (X - τY)ʷ` it is the integral
`∫_τ^{i∞} f(z) (z - τ)ʷ dz` of `TauCeti.CuspFormClass.eichlerIntegral_eq_integral`, so that for
`k = w + 2` it recovers the scalar Eichler integral `E_{w+1} f` up to the constant
`(-2πi)ʷ⁺¹ / w!` (`TauCeti.CuspFormClass.eichlerIntegral_eq_eichlerFunctional`). Through
`TauCeti.binaryFormDual` it is the polynomial-valued Eichler integral
`τ ↦ ∫_τ^{i∞} f(z) (X - zY)ʷ dz`.

Unlike the scalar Eichler integral, it transforms under `SL(2, ℤ)` with constant periods, which is
the starting point of the Eichler–Shimura theory. For `σ ∈ SL(2, ℤ)` and `f' = f ∣[k] σ`, with
`k = w + 2`,

`E_{f'}(τ)(P ∣ σ) = E_f(σ • τ)(P) + ∫_{i∞}^{σ • ∞} f(z) P(z, 1) dz`

(`TauCeti.CuspFormClass.eichlerFunctional_slash`). For `γ` in the level of `f` the correction is
the period of `f` on the modular symbol `{γ • ∞, ∞} ⊗ P`, so `γ ↦ E_f(γ • τ) - E_f(τ) ∘ (· ∣ γ)` is
(minus) the period cocycle of `f` at the base cusp `∞`
(`CuspForm.eichlerFunctional_mapGL_smul_of_mem`). In each `P`, `τ ↦ E_f(τ)(P)` is holomorphic with
derivative `-f(τ) P(τ, 1)` (`TauCeti.CuspFormClass.hasDerivAt_eichlerFunctional`).

## Main definitions

* `TauCeti.eichlerFunctional R w f τ`: the functional `P ↦ ∫_τ^{i∞} f(z) P(z, 1) dz` on the binary
  forms of degree `w`, for a cusp form `f` on an arithmetic subgroup.

## Main results

* `TauCeti.CuspFormClass.integrableOn_periodIntegrand_ray`: in every weight, the period integrand
  `f(z) P(z, 1)` of a cusp form is integrable along every vertical ray.
* `TauCeti.CuspFormClass.integrableOn_resToImagAxis_periodIntegrand`: it is integrable along the
  imaginary axis near `i∞`.
* `TauCeti.CuspFormClass.hasDerivAt_eichlerFunctional`: `τ ↦ E_f(τ)(P)` is holomorphic with
  derivative `-f(τ) P(τ, 1)`, in every weight.
* `TauCeti.CuspFormClass.eichlerFunctional_slash`: the transformation law under `SL(2, ℤ)`.
* `CuspForm.eichlerFunctional_mapGL_smul_of_mem`: the transformation law under the level, with
  the period of the modular symbol `{γ • ∞, ∞} ⊗ P` as correction.
* `TauCeti.CuspFormClass.eichlerIntegral_eq_eichlerFunctional`: the scalar Eichler integral is the
  Eichler functional on `(X - τY)ʷ`, up to `(-2πi)ʷ⁺¹ / w!`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §8.2, where the vector-valued Eichler integral and its transformation law are (8.2.4)–(8.2.5).
* M. Eichler, *Eine Verallgemeinerung der Abelschen Integrale*, Math. Z. **67** (1957), 267–298.
-/

public section

open Complex Filter MeasureTheory MvPolynomial Set Matrix Matrix.SpecialLinearGroup MulOpposite
open TauCeti.ModularSymbols
open UpperHalfPlane hiding I
open scoped Real Nat Topology Manifold MatrixGroups ModularForm OnePoint

namespace TauCeti

variable {R : Type*} {w : ℕ} {𝒢 : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

section CommSemiring

variable [CommSemiring R] [Algebra R ℂ]

/-- The period integrand of a binary form, expanded around `τ`: `f(z) P(z, 1)` is a combination
of the functions `f(z) (z - τ)ˡ`, `l ≤ w`. -/
private theorem periodIntegrand_eq_sum (f : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) R w)
    (τ : ℂ) :
    periodIntegrand f P = ∑ j : Fin (w + 1), ∑ l ∈ Finset.range (j + 1),
      (algebraMap R ℂ ((binaryFormMonomialBasis R w).repr P j) * τ ^ ((j : ℕ) - l) *
        ((j : ℕ).choose l : ℂ)) • fun z : ℍ ↦ f z * ((z : ℂ) - τ) ^ l := by
  have hP (z : ℍ) : aeval ![(z : ℂ), 1] (P : MvPolynomial (Fin 2) R) = ∑ j : Fin (w + 1),
      algebraMap R ℂ ((binaryFormMonomialBasis R w).repr P j) * (z : ℂ) ^ (j : ℕ) := by
    conv_lhs => rw [← (binaryFormMonomialBasis R w).sum_repr P]
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, coe_binaryFormMonomialBasis, Algebra.smul_def]
    simp
  funext z
  simp only [periodIntegrand_apply, hP, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hz : (z : ℂ) ^ (j : ℕ) = ∑ l ∈ Finset.range (j + 1),
      ((z : ℂ) - τ) ^ l * τ ^ ((j : ℕ) - l) * ((j : ℕ).choose l : ℂ) := by
    rw [← add_pow, sub_add_cancel]
  rw [hz, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Integrability along vertical rays.** In every weight, the period integrand `f(z) P(z, 1)`
of a cusp form on an arithmetic subgroup is integrable along the vertical ray from any `τ ∈ ℍ`. -/
theorem CuspFormClass.integrableOn_periodIntegrand_ray [𝒢.IsArithmetic] [CuspFormClass F 𝒢 k]
    (f : F)
    (P : homogeneousSubmodule (Fin 2) R w) (τ : ℍ) :
    IntegrableOn (fun t : ℝ ↦ periodIntegrand f P (ofComplex (τ + t * I))) (Ioi 0) := by
  rw [periodIntegrand_eq_sum f P τ]
  simp only [Finset.sum_apply]
  refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ ?_
  exact CuspFormClass.integrableOn_ray_smul_eichlerIntegrand f 𝒢.strictWidthInfty_pos
    𝒢.strictWidthInfty_mem_strictPeriods l τ _

/-- In every weight, the period integrand of a cusp form is integrable along the imaginary axis
near `i∞`. -/
theorem CuspFormClass.integrableOn_resToImagAxis_periodIntegrand [𝒢.IsArithmetic]
    [CuspFormClass F 𝒢 k] (f : F)
    (P : homogeneousSubmodule (Fin 2) R w) :
    IntegrableOn (resToImagAxis (periodIntegrand f P)) (Ici 1) := by
  have hpre := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
    (measurableEmbedding_addRight 1) (f := resToImagAxis (periodIntegrand f P)) (s := Ioi 1)
  rw [preimage_add_const_Ioi, sub_self] at hpre
  rw [integrableOn_Ici_iff_integrableOn_Ioi (hb := eNorm_ne_top), ← hpre]
  refine (CuspFormClass.integrableOn_periodIntegrand_ray f P UpperHalfPlane.I).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  have ht' : (0 : ℝ) < t + 1 := by linarith [ht.out]
  rw [Function.comp_apply, resToImagAxis_of_pos _ ht']
  dsimp only
  congr 1
  rw [ofComplex_apply_of_im_pos (by simpa [add_comm] using ht')]
  ext
  simp only [coe_I]
  push_cast
  ring

variable (R w) in
/-- **The Eichler functional** of a cusp form `f` on an arithmetic subgroup at `τ ∈ ℍ`: the linear
functional `P ↦ ∫_τ^{i∞} f(z) P(z, 1) dz` on the binary forms of degree `w`, the integral taken
along the vertical ray `z = τ + i t`, `t > 0`. It is the vector-valued Eichler integral of `f`, on
the dual of `V_w`. -/
noncomputable def eichlerFunctional [CuspFormClass F 𝒢 k] [𝒢.IsArithmetic] (f : F) (τ : ℍ) :
    homogeneousSubmodule (Fin 2) R w →ₗ[R] ℂ where
  toFun P := ∫ t in Ioi (0 : ℝ), periodIntegrand f P (ofComplex (τ + t * I)) * I
  map_add' P Q := by
    simp only [periodIntegrand_add_right, Pi.add_apply, add_mul]
    exact integral_add ((CuspFormClass.integrableOn_periodIntegrand_ray f P τ).mul_const I)
      ((CuspFormClass.integrableOn_periodIntegrand_ray f Q τ).mul_const I)
  map_smul' r P := by
    simp only [periodIntegrand_smul_right, Pi.smul_apply, Algebra.smul_def, RingHom.id_apply,
      mul_assoc]
    exact integral_const_mul _ _

theorem eichlerFunctional_apply [CuspFormClass F 𝒢 k] [𝒢.IsArithmetic] (f : F) (τ : ℍ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    eichlerFunctional R w f τ P =
      ∫ t in Ioi (0 : ℝ), periodIntegrand f P (ofComplex (τ + t * I)) * I :=
  (rfl)

/-- **Holomorphy.** In every weight, `τ ↦ ∫_τ^{i∞} f(z) P(z, 1) dz` is holomorphic on `ℍ` with
complex derivative `-f(τ) P(τ, 1)`. -/
theorem CuspFormClass.hasDerivAt_eichlerFunctional [CuspFormClass F 𝒢 k] [𝒢.IsArithmetic] (f : F)
    (P : homogeneousSubmodule (Fin 2) R w) (τ : ℍ) :
    HasDerivAt (fun z : ℂ ↦ eichlerFunctional R w f (ofComplex z) P)
      (-periodIntegrand f P τ) τ := by
  refine (hasDerivAt_integral_Ioi_ofComplex_add_mul_I
    (mdifferentiable_periodIntegrand (ModularFormClass.holo f) P)
    (CuspFormClass.integrableOn_resToImagAxis_periodIntegrand f P) (tendsto_periodIntegrand f P)
    (CuspFormClass.integrableOn_periodIntegrand_ray f P) τ).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos] with z hz
  rw [eichlerFunctional_apply, ofComplex_apply_of_im_pos hz, UpperHalfPlane.coe_mk]

/-- **The scalar Eichler integral.** The `(w + 1)`-fold Eichler integral of a cusp form is its
Eichler functional on `(X - τY)ʷ`, whose value at `(z, 1)` is `(z - τ)ʷ`, up to the constant
`(-2πi)ʷ⁺¹ / w!`. -/
theorem CuspFormClass.eichlerIntegral_eq_eichlerFunctional [CuspFormClass F 𝒢 k] [𝒢.IsArithmetic]
    (f : F) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ 𝒢.strictPeriods) (τ : ℍ) :
    eichlerIntegral h (w + 1) f τ = (-2 * π * I) ^ (w + 1) / w ! *
      eichlerFunctional ℂ w f τ (linearFormPow ℂ w (-τ) (-1)) := by
  rw [CuspFormClass.eichlerIntegral_eq_integral f hh hΓ w τ, eichlerFunctional_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hz : ((ofComplex ((τ : ℂ) + t * I) : ℍ) : ℂ) = τ + t * I :=
    eq_add_of_sub_eq' (coe_ofComplex_add_mul_I_sub τ ht)
  simp only [periodIntegrand_apply, coe_linearFormPow, map_pow, map_sub, map_mul, aeval_C,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self,
    RingHom.id_apply, hz]
  ring

end CommSemiring

section CommRing

variable [CommRing R] [Algebra R ℂ]

/-- **The transformation law of the Eichler functional.** Let `f` be a cusp form of weight
`k = w + 2` on an arithmetic subgroup, `σ ∈ SL(2, ℤ)`, and `f'` a cusp form on an arithmetic
subgroup with `f' = f ∣[k] σ`. Then

`E_{f'}(τ)(P ∣ σ) = E_f(σ • τ)(P) + ∫_{i∞}^{σ • ∞} f(z) P(z, 1) dz`,

the last integral along the geodesic between the two cusps: the image under `σ` of the vertical ray
from `τ` ends at the cusp `σ • ∞`. -/
theorem CuspFormClass.eichlerFunctional_slash [CuspFormClass F 𝒢 k] [𝒢.IsArithmetic]
    (hk : k = w + 2) (f : F) (σ : SL(2, ℤ))
    {𝒢' : Subgroup (GL (Fin 2) ℝ)} [𝒢'.IsArithmetic] {F' : Type*} [FunLike F' ℍ ℂ]
    [CuspFormClass F' 𝒢' k] (f' : F') (hf' : ⇑f' = ⇑f ∣[k] σ) (τ : ℍ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    eichlerFunctional R w f' τ (binaryFormRep R w (op (σ : Matrix (Fin 2) (Fin 2) ℤ)) P) =
      eichlerFunctional R w f (mapGL ℝ σ • τ) P +
        cuspIntegral (periodIntegrand f P) ∞ (mapGL ℚ σ • ∞) := by
  have hslash : periodIntegrand f P ∣[(2 : ℤ)] mapGL ℚ σ =
      periodIntegrand f' (binaryFormRep R w (op (σ : Matrix (Fin 2) (Fin 2) ℤ)) P) := by
    rw [periodIntegrand_slash_mapGL hk, hf']
  have h := integral_Ioi_slash_eq_add_cuspIntegral (F := periodIntegrand f P)
    (mdifferentiable_periodIntegrand (ModularFormClass.holo f) P)
    (fun g hg ↦ integrableOn_resToImagAxis_periodIntegrand_slash_Ici f hk P hg)
    (fun g hg a b ↦ tendsto_periodIntegrand_slash f hk P hg a b) (det_coe_mapGL_pos ℚ σ) τ
    (by rw [hslash]; exact CuspFormClass.integrableOn_periodIntegrand_ray f' _ τ)
    (CuspFormClass.integrableOn_periodIntegrand_ray f P _)
  rw [hslash, map_mapGL] at h
  rw [eichlerFunctional_apply, eichlerFunctional_apply, h]

/-- **The transformation law under the level.** For a cusp form `f` of weight `k = w + 2` on a
finite-index `Γ ≤ SL(2, ℤ)` and `γ ∈ Γ`, the Eichler functional transforms with the period of the
modular symbol `{γ • ∞, ∞} ⊗ P` as correction:

`E_f(γ • τ)(P) = E_f(τ)(P ∣ γ) - ⟨f, {γ • ∞, ∞} ⊗ P⟩`.

So `γ ↦ E_f(τ) ∘ (· ∣ γ) - E_f(γ • τ)` is the period cocycle of `f` at the base cusp `∞`, and it
does not depend on `τ`. -/
theorem _root_.CuspForm.eichlerFunctional_mapGL_smul_of_mem {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] (hk : k = w + 2) (f : CuspForm (Γ.map (mapGL ℝ)) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) (τ : ℍ) (P : homogeneousSubmodule (Fin 2) R w) :
    eichlerFunctional R w f (mapGL ℝ γ • τ) P =
      eichlerFunctional R w f τ (binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) -
        periodMap R Γ hk f (symbol Γ (mapGL ℚ γ • ∞) ∞ P) := by
  rw [periodMap_symbol, CuspFormClass.eichlerFunctional_slash hk f γ f (by
    rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]) τ P]
  ring

end CommRing

end TauCeti
