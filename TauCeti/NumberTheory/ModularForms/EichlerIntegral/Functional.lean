/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Integral
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Map
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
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

* `TauCeti.CuspFormClass.hasDerivAt_eichlerFunctional`: `τ ↦ E_f(τ)(P)` is holomorphic with
  derivative `-f(τ) P(τ, 1)`, in every weight.
* `TauCeti.CuspFormClass.eichlerFunctional_slash`: the transformation law under `SL(2, ℤ)`.
* `CuspForm.eichlerFunctional_mapGL_smul_of_mem`: the transformation law under the level, with
  the period of the modular symbol `{γ • ∞, ∞} ⊗ P` as correction.
* `TauCeti.CuspFormClass.eichlerIntegral_eq_eichlerFunctional`: the scalar Eichler integral is the
  Eichler functional on `(X - τY)ʷ`, up to `(-2πi)ʷ⁺¹ / w!`.
* `TauCeti.CuspFormClass.eichlerFunctional_binaryFormMonomialBasis`: conversely, on the monomials
  the Eichler functional is a polynomial in `τ` with the scalar Eichler integrals as coefficients.
* `TauCeti.CuspFormClass.isBigO_eichlerFunctional`: on vertical strips, `E_f(τ)(P) = O((Im τ)ʷ)`
  at `i∞`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §8.2, where the vector-valued Eichler integral and its transformation law are (8.2.4)–(8.2.5).
* M. Eichler, *Eine Verallgemeinerung der Abelschen Integrale*, Math. Z. **67** (1957), 267–298.
-/

public section

open Asymptotics Complex Filter MeasureTheory MvPolynomial Set Matrix Matrix.SpecialLinearGroup
  MulOpposite
open TauCeti.ModularSymbols
open UpperHalfPlane hiding I
open scoped Real Nat Topology Manifold MatrixGroups ModularForm OnePoint

namespace TauCeti

variable {R : Type*} {w : ℕ} {𝒢 : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

section CommSemiring

variable [CommSemiring R] [Algebra R ℂ]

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
    exact integral_add ((integrableOn_periodIntegrand_ray f P τ).mul_const I)
      ((integrableOn_periodIntegrand_ray f Q τ).mul_const I)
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
    (mdifferentiable_periodIntegrand (ModularFormClass.holo f) P) (tendsto_periodIntegrand f P)
    (integrableOn_periodIntegrand_ray f P) τ).congr_of_eventuallyEq ?_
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

/-- On the monomial `XʲYʷ⁻ʲ`, the Eichler functional is a polynomial in `τ` whose coefficients are
the scalar Eichler integrals of `f`: expanding `zʲ = ((z - τ) + τ)ʲ`, it is
`∑_{l ≤ j} (j choose l) τʲ⁻ˡ l! / (-2πi)ˡ⁺¹ · E_{l+1} f (τ)`. -/
theorem CuspFormClass.eichlerFunctional_binaryFormMonomialBasis [CuspFormClass F 𝒢 k]
    [𝒢.IsArithmetic] (f : F) (j : Fin (w + 1)) (τ : ℍ) :
    eichlerFunctional ℂ w f τ (binaryFormMonomialBasis ℂ w j) =
      ∑ l ∈ Finset.range ((j : ℕ) + 1), ((j : ℕ).choose l : ℂ) * (τ : ℂ) ^ ((j : ℕ) - l) *
        ((l ! : ℂ) / (-2 * π * I) ^ (l + 1) *
          eichlerIntegral 𝒢.strictWidthInfty (l + 1) f τ) := by
  have hh := 𝒢.strictWidthInfty_pos
  have hΓ := 𝒢.strictWidthInfty_mem_strictPeriods
  have heq : EqOn (fun t : ℝ ↦ periodIntegrand f (binaryFormMonomialBasis ℂ w j)
        (ofComplex (τ + t * I)) * I)
      (fun t ↦ ∑ l ∈ Finset.range ((j : ℕ) + 1), ((j : ℕ).choose l : ℂ) *
        (τ : ℂ) ^ ((j : ℕ) - l) * (f (ofComplex (τ + t * I)) * (t * I) ^ l * I)) (Ioi 0) :=
    fun t ht ↦ by
      have hz : ((ofComplex ((τ : ℂ) + t * I) : ℍ) : ℂ) = τ + t * I :=
        eq_add_of_sub_eq' (coe_ofComplex_add_mul_I_sub τ ht)
      simp only [periodIntegrand_apply, coe_binaryFormMonomialBasis, map_mul, map_pow, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, hz]
      rw [add_comm (τ : ℂ), add_pow, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [eichlerFunctional_apply, setIntegral_congr_fun measurableSet_Ioi heq, integral_finsetSum _
    fun l _ ↦ (CuspFormClass.integrableOn_eichlerIntegrand f hh hΓ l τ).const_mul _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h2 : (-2 * π * I : ℂ) ^ (l + 1) ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, I_ne_zero])
  have hl : (l ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
  have hc : (l ! : ℂ) / (-2 * π * I) ^ (l + 1) * ((-2 * π * I) ^ (l + 1) / l !) = 1 := by
    rw [div_mul_div_comm, mul_comm (l ! : ℂ), div_self (mul_ne_zero h2 hl)]
  rw [integral_const_mul, CuspFormClass.eichlerIntegral_eq_integral f hh hΓ l τ,
    ← mul_assoc _ _ (∫ _ in _, _), hc, one_mul]

private theorem isBigO_eichlerFunctional_binaryFormMonomialBasis [CuspFormClass F 𝒢 k]
    [𝒢.IsArithmetic] (f : F) (j : Fin (w + 1)) (x₁ x₂ : ℝ) :
    (fun τ ↦ eichlerFunctional ℂ w f τ (binaryFormMonomialBasis ℂ w j)) =O[atImInfty ⊓
      𝓟 {τ : ℍ | τ.re ∈ Icc x₁ x₂}] fun τ ↦ τ.im ^ w := by
  have hh := 𝒢.strictWidthInfty_pos
  have hΓ := 𝒢.strictWidthInfty_mem_strictPeriods
  simp only [CuspFormClass.eichlerFunctional_binaryFormMonomialBasis]
  refine IsBigO.fun_sum fun l _ ↦ ?_
  have hE : (fun τ ↦ eichlerIntegral 𝒢.strictWidthInfty (l + 1) f τ) =O[atImInfty ⊓
      𝓟 {τ : ℍ | τ.re ∈ Icc x₁ x₂}] fun _ ↦ (1 : ℝ) :=
    ((isZeroAtImInfty_eichlerIntegral hh (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) l).isBigO_one ℝ).mono
        inf_le_left
  have hpow : (fun τ : ℍ ↦ (τ : ℂ) ^ ((j : ℕ) - l)) =O[atImInfty ⊓
      𝓟 {τ : ℍ | τ.re ∈ Icc x₁ x₂}] fun τ ↦ τ.im ^ w :=
    ((UpperHalfPlane.isBigO_coe_im_strip x₁ x₂).pow _).trans
      ((UpperHalfPlane.isBigO_im_pow_of_le ((Nat.sub_le _ _).trans
        (Nat.lt_succ_iff.mp j.isLt))).mono inf_le_left)
  simpa [mul_assoc] using (hpow.const_mul_left ((j : ℕ).choose l : ℂ)).mul
    (hE.const_mul_left ((l ! : ℂ) / (-2 * π * I) ^ (l + 1)))

/-- **Growth at `i∞`.** On vertical strips, the Eichler functional of a cusp form grows at most
like `(Im τ)ʷ` at `i∞`: `E_f(τ)(P)` is a polynomial of degree at most `w` in `τ` whose
coefficients are bounded there. -/
theorem CuspFormClass.isBigO_eichlerFunctional [CuspFormClass F 𝒢 k] [𝒢.IsArithmetic] (f : F)
    (P : homogeneousSubmodule (Fin 2) ℂ w) (x₁ x₂ : ℝ) :
    (fun τ ↦ eichlerFunctional ℂ w f τ P) =O[atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc x₁ x₂}]
      fun τ ↦ τ.im ^ w := by
  rw [← (binaryFormMonomialBasis ℂ w).sum_repr P]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact IsBigO.fun_sum fun j _ ↦
    (isBigO_eichlerFunctional_binaryFormMonomialBasis f j x₁ x₂).const_mul_left _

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
    (by rw [hslash]; exact integrableOn_periodIntegrand_ray f' _ τ)
    (integrableOn_periodIntegrand_ray f P _)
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
