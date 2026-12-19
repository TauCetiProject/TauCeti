/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Weight-two weak forms and their principal parts in level one

This file proves the one-dimensional obstruction for principal parts of scalar weak modular
forms of weight two on the full modular group.  The basic weak form is
`E₄² E₆ / Δ = -D j`; multiplying it by powers of `j` gives a unitriangular family whose
constant Laurent coefficients vanish.

The main results reconstruct and uniquely determine forms from finite negative principal parts in
`eq_weightTwoPrincipalForm` and `existsUnique_isWeakForm_weightTwo_principalPart`. The
constant-term obstruction is characterized by `exists_isWeakForm_weightTwo_principalPart_iff`.
The equivalence `weightTwoPrincipalEquiv` identifies pole-order-at-most-`N` forms with `N`
coefficients, yielding `finrank_weightTwoPoleSpace N = N`. Integral principal data give integral
basis parameters and Laurent coefficients. Together these results classify finite principal parts
of level-one weight-two weak forms.
-/

@[expose] public noncomputable section

open UpperHalfPlane MatrixGroups Filter Topology Function
open scoped Manifold ModularForm

namespace ModularForm

private theorem isWeakForm_levelOne {k : ℤ} (f : _root_.ModularForm 𝒮ℒ k) :
    _root_.TauCeti.IsWeakForm ⊤ k ⇑f := by
  have hmap : Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (⊤ : Subgroup (SL(2, ℤ))) = 𝒮ℒ := Subgroup.map_top _
  let hclass : ModularFormClass (_root_.ModularForm 𝒮ℒ k)
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) ⊤) k := by
    rw [hmap]
    infer_instance
  exact @ModularFormClass.isWeakForm (⊤ : Subgroup (SL(2, ℤ))) k
    (_root_.ModularForm 𝒮ℒ k) inferInstance hclass inferInstance f

end ModularForm

namespace TauCeti.ModularForm

private theorem cuspFunction_normalizedDerivOfComplex_eventuallyEq {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) 1) :
    cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝[≠] 0]
      fun q ↦ q * deriv (cuspFunction 1 f) q := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqball
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have him : 0 < (Function.Periodic.invQParam 1 q).im :=
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (mem_ball_zero_iff.mp hqball) hq0
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
  have hz : DifferentiableAt ℂ (f ∘ ofComplex) (z : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (hf z)
  have hcusp : DifferentiableAt ℂ (cuspFunction 1 f)
      (Function.Periodic.qParam 1 z) :=
    Function.Periodic.differentiableAt_cuspFunction one_ne_zero hper hz
  have hfun : f ∘ ofComplex = fun w ↦
      cuspFunction 1 f (Function.Periodic.qParam 1 w) :=
    funext fun w ↦ (Function.Periodic.eq_cuspFunction one_ne_zero hper w).symm
  have hderiv : deriv (f ∘ ofComplex) (z : ℂ) =
      deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 z) *
        deriv (Function.Periodic.qParam 1) z := by
    rw [hfun]
    simpa [Function.comp_def, TauCeti.Periodic.deriv_qParam] using
      (hcusp.hasDerivAt.comp (z : ℂ)
        (TauCeti.Periodic.hasDerivAt_qParam 1 z)).deriv
  rw [UpperHalfPlane.cuspFunction_of_ne_zero hq0]
  rw [Derivative.normalizedDerivOfComplex, ofComplex_apply_of_im_pos him]
  change (2 * Real.pi * Complex.I)⁻¹ *
      deriv (f ∘ ofComplex) (Function.Periodic.invQParam 1 q) =
        q * deriv (cuspFunction 1 f) q
  rw [hderiv, TauCeti.Periodic.deriv_qParam,
    Function.Periodic.qParam_right_inv one_ne_zero hq0]
  field_simp
  simp

private theorem meromorphicAt_cuspFunction_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) 1)
    (hmero : MeromorphicAt (cuspFunction 1 f) 0) :
    MeromorphicAt (cuspFunction 1 (Derivative.normalizedDerivOfComplex f)) 0 := by
  exact ((analyticAt_id.meromorphicAt.mul hmero.deriv).congr
    (cuspFunction_normalizedDerivOfComplex_eventuallyEq hf hper).symm)

private theorem normalizedDerivOfComplex_qParam_pow (k : ℕ) :
    Derivative.normalizedDerivOfComplex
        (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ k) =
      (k : ℂ) • fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ k := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) :=
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe)
  rw [← Pi.pow_def, Derivative.normalizedDerivOfComplex_pow _ k hq]
  have hDq : Derivative.normalizedDerivOfComplex
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) =
      fun τ : ℍ ↦ Function.Periodic.qParam 1 τ := by
    funext τ
    rw [Derivative.normalizedDerivOfComplex]
    have heq : ((fun z : ℍ ↦ Function.Periodic.qParam 1 z) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        Function.Periodic.qParam 1 := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    rw [heq.deriv_eq]
    change (2 * Real.pi * Complex.I)⁻¹ *
      deriv (Function.Periodic.qParam 1) τ = Function.Periodic.qParam 1 τ
    rw [TauCeti.Periodic.deriv_qParam]
    field_simp
    simp
  rw [hDq]
  ext τ
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply]
  change (k : ℂ) * Function.Periodic.qParam 1 τ ^ (k - 1) *
      Function.Periodic.qParam 1 τ =
    (k : ℂ) * Function.Periodic.qParam 1 τ ^ k
  by_cases hk : k = 0
  · simp [hk]
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]

private def qParamPowMul (k : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  fun τ ↦ Function.Periodic.qParam 1 τ ^ k * f τ

private def normalizedDerivCuspModel (k : ℕ) (f : ℍ → ℂ) : ℂ → ℂ :=
  fun q ↦ q * deriv (cuspFunction 1 (qParamPowMul k f)) q -
    (k : ℂ) * cuspFunction 1 (qParamPowMul k f) q

private theorem analyticAt_cuspFunction_qParamPowMul_normalizedDeriv {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) 1)
    (hmero : MeromorphicAt (cuspFunction 1 f) 0) (k : ℕ)
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) :
    AnalyticAt ℂ (cuspFunction 1 (qParamPowMul k
      (Derivative.normalizedDerivOfComplex f))) 0 ∧
    cuspFunction 1 (qParamPowMul k (Derivative.normalizedDerivOfComplex f)) =ᶠ[𝓝 0]
      normalizedDerivCuspModel k f := by
  let qk : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam 1 τ ^ k
  let g : ℍ → ℂ := qk * f
  have hqk : MDiff qk := by
    exact ((Function.Periodic.differentiable_qParam.mdifferentiable.comp
      mdifferentiable_coe).pow k)
  have hg : MDiff g := hqk.mul hf
  have hgper : Periodic (g ∘ ofComplex) 1 := by
    exact TauCeti.UpperHalfPlane.periodic_qParam_pow_mul_comp_ofComplex hper k
  have hA : AnalyticAt ℂ (cuspFunction 1 g) 0 := by
    exact TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero hk
  have hB : AnalyticAt ℂ (normalizedDerivCuspModel k f) 0 := by
    change AnalyticAt ℂ (fun q ↦ q * deriv (cuspFunction 1 g) q -
      (k : ℂ) * cuspFunction 1 g q) 0
    exact (analyticAt_id.mul hA.deriv).sub (analyticAt_const.mul hA)
  have hDg : Derivative.normalizedDerivOfComplex g =
      (k : ℂ) • g + qk * Derivative.normalizedDerivOfComplex f := by
    dsimp only [g]
    rw [Derivative.normalizedDerivOfComplex_mul qk f hqk hf,
      normalizedDerivOfComplex_qParam_pow]
    ext τ
    simp [qk]
  have hsolve : qk * Derivative.normalizedDerivOfComplex f =
      Derivative.normalizedDerivOfComplex g - (k : ℂ) • g := by
    rw [hDg]
    abel
  have hDg_cusp := cuspFunction_normalizedDerivOfComplex_eventuallyEq hg hgper
  have hsub := UpperHalfPlane.cuspFunction_map₂_eventuallyEq (h := (1 : ℝ))
    (fun x y : ℂ ↦ x - y) (Derivative.normalizedDerivOfComplex g)
      (fun τ ↦ (k : ℂ) * g τ)
  have hsmul := UpperHalfPlane.cuspFunction_map_eventuallyEq (h := (1 : ℝ))
    (fun x : ℂ ↦ (k : ℂ) * x) g
  have heq : cuspFunction 1 (qk * Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝[≠] 0]
      normalizedDerivCuspModel k f := by
    rw [hsolve]
    change cuspFunction 1 (fun τ ↦ Derivative.normalizedDerivOfComplex g τ -
      (k : ℂ) * g τ) =ᶠ[𝓝[≠] 0]
        fun q ↦ q * deriv (cuspFunction 1 g) q - (k : ℂ) * cuspFunction 1 g q
    filter_upwards [hsub, hsmul, hDg_cusp] with q h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hcuspB : cuspFunction 1 (qk * Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝 0]
      normalizedDerivCuspModel k f :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
      heq hB.continuousAt
  simpa only [qParamPowMul, Pi.mul_apply] using ⟨hB.congr hcuspB.symm, hcuspB⟩

private theorem qExpansion_qParamPowMul_normalizedDeriv {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) 1)
    (hmero : MeromorphicAt (cuspFunction 1 f) 0) (k : ℕ)
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) :
    qExpansion 1 (qParamPowMul k (Derivative.normalizedDerivOfComplex f)) =
      PowerSeries.X * PowerSeries.derivative (qExpansion 1 (qParamPowMul k f)) -
        PowerSeries.C (k : ℂ) * qExpansion 1 (qParamPowMul k f) := by
  obtain ⟨htwD, hcuspB⟩ :=
    analyticAt_cuspFunction_qParamPowMul_normalizedDeriv hf hper hmero k hk
  have hA : AnalyticAt ℂ (cuspFunction 1 (qParamPowMul k f)) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero hk
  rw [UpperHalfPlane.qExpansion_eq_taylorSeries htwD,
    UpperHalfPlane.qExpansion_eq_taylorSeries hA]
  rw [TauCeti.taylorSeries_congr hcuspB]
  change taylorSeries (id * deriv (cuspFunction 1 (qParamPowMul k f)) -
      (fun _ : ℂ ↦ (k : ℂ)) * cuspFunction 1 (qParamPowMul k f)) 0 = _
  have hid : taylorSeries (id : ℂ → ℂ) 0 = PowerSeries.X := by
    change taylorSeries (fun z : ℂ ↦ z) 0 = PowerSeries.X
    exact TauCeti.taylorSeries_id
  rw [TauCeti.taylorSeries_sub (analyticAt_id.mul hA.deriv)
    (analyticAt_const.mul hA), TauCeti.taylorSeries_mul analyticAt_id hA.deriv, hid,
    TauCeti.derivative_taylorSeries hA,
    TauCeti.taylorSeries_mul analyticAt_const hA, TauCeti.taylorSeries_const]

private theorem laurentQExpansion_coeff_zero_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) 1)
    (hmero : MeromorphicAt (cuspFunction 1 f) 0) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (Derivative.normalizedDerivOfComplex f)).coeff 0 = 0 := by
  obtain ⟨k, hk⟩ := TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction 1 f
  obtain ⟨htwD, _⟩ :=
    analyticAt_cuspFunction_qParamPowMul_normalizedDeriv hf hper hmero k hk
  have hqeq := qExpansion_qParamPowMul_normalizedDeriv hf hper hmero k hk
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul one_pos htwD,
    HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hneg
  · omega
  have hidx : (0 - -(k : ℤ)).natAbs = k := by simp
  rw [hidx]
  change PowerSeries.coeff k
    (qExpansion 1 (qParamPowMul k (Derivative.normalizedDerivOfComplex f))) = 0
  rw [hqeq, map_sub, PowerSeries.coeff_X_mul_derivative, PowerSeries.coeff_C_mul]
  simp

/-- The canonical weight-two weak form `E₄² E₆ / Δ`. -/
def weightTwoSeed : ℍ → ℂ :=
  ⇑(_root_.ModularForm.E₄) ^ 2 * ⇑(_root_.ModularForm.E₆) *
    _root_.ModularForm.discriminant⁻¹

/-- The canonical seed is an actual weak modular form of weight two. -/
theorem isWeakForm_weightTwoSeed : IsWeakForm ⊤ 2 weightTwoSeed := by
  have h4 : IsWeakForm ⊤ 4 ⇑(_root_.ModularForm.E₄) :=
    _root_.ModularForm.isWeakForm_levelOne _
  have h6 : IsWeakForm ⊤ 6 ⇑(_root_.ModularForm.E₆) :=
    _root_.ModularForm.isWeakForm_levelOne _
  simpa [weightTwoSeed] using ((h4.pow 2).mul h6).mul isWeakForm_inv_discriminant

/-- The modular invariant, regarded as a function, is an actual weak modular form of weight zero. -/
theorem isWeakForm_j : IsWeakForm ⊤ 0 j := by
  have h4 : IsWeakForm ⊤ 4 ⇑(_root_.ModularForm.E₄) :=
    _root_.ModularForm.isWeakForm_levelOne _
  have h := (h4.pow 3).mul isWeakForm_inv_discriminant
  have hj : j = ⇑(_root_.ModularForm.E₄) ^ 3 *
      _root_.ModularForm.discriminant⁻¹ := by
    funext τ
    simp only [j_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]
  rw [hj]
  simpa using h

/-- The `r`-th canonical weight-two weak form, with leading term `q⁻ʳ⁻¹`. -/
def weightTwoBasis (r : ℕ) : ℍ → ℂ := weightTwoSeed * j ^ r

/-- Every member of the canonical family is an actual weak modular form of weight two. -/
theorem isWeakForm_weightTwoBasis (r : ℕ) : IsWeakForm ⊤ 2 (weightTwoBasis r) := by
  simpa [weightTwoBasis] using isWeakForm_weightTwoSeed.mul (isWeakForm_j.pow r)

/-- The elementary identity `D j = -E₄² E₆ / Δ`. -/
theorem normalizedDerivOfComplex_j :
    Derivative.normalizedDerivOfComplex j = -weightTwoSeed := by
  have hjΔ : j * _root_.ModularForm.discriminant =
      ⇑(_root_.ModularForm.E₄) ^ 3 := by
    funext τ
    simp [j_apply, _root_.ModularForm.discriminant_ne_zero]
  have hD := congrArg Derivative.normalizedDerivOfComplex hjΔ
  rw [Derivative.normalizedDerivOfComplex_mul j _root_.ModularForm.discriminant
      j_mdifferentiable
      CuspForm.discriminant.holo',
    Derivative.normalizedDerivOfComplex_pow ⇑(_root_.ModularForm.E₄) 3
      (ModularFormClass.holo _root_.ModularForm.E₄),
    _root_.ModularForm.normalizedDerivOfComplex_discriminant,
    Derivative.normalizedDerivOfComplex_E₄] at hD
  funext τ
  have hDτ := congrFun hD τ
  have hjΔτ := congrFun hjΔ τ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply,
    Pi.neg_apply, Pi.natCast_apply] at hDτ ⊢
  simp only [Pi.mul_apply, Pi.pow_apply] at hjΔτ
  norm_num at hDτ
  rw [weightTwoSeed]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]
  field_simp [_root_.ModularForm.discriminant_ne_zero τ]
  linear_combination hDτ - EisensteinSeries.E2 τ * hjΔτ

/-- The normalized derivative of `j ^ (r + 1)` is `-(r + 1)` times the `r`-th canonical basis
element. -/
theorem normalizedDerivOfComplex_j_pow (r : ℕ) :
    Derivative.normalizedDerivOfComplex (j ^ (r + 1)) =
      (-((r + 1 : ℕ) : ℂ)) • weightTwoBasis r := by
  rw [Derivative.normalizedDerivOfComplex_pow j (r + 1) j_mdifferentiable,
    normalizedDerivOfComplex_j]
  ext τ
  simp only [weightTwoBasis, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.neg_apply,
    Pi.natCast_apply, Nat.add_sub_cancel]
  push_cast
  ring

/-- Every canonical weight-two basis element has zero constant Laurent coefficient. -/
theorem laurentQExpansion_weightTwoBasis_coeff_zero (r : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff 0 = 0 := by
  have hf : MDiff (j ^ (r + 1)) := j_mdifferentiable.pow (r + 1)
  have hper : Periodic ((j ^ (r + 1)) ∘ ofComplex) 1 := fun z ↦
    congrArg (fun x : ℂ ↦ x ^ (r + 1)) (periodic_j_comp_ofComplex z)
  have hmero : MeromorphicAt (cuspFunction 1 (j ^ (r + 1))) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow
      meromorphicAt_cuspFunction_j (r + 1)
  have hDmero := meromorphicAt_cuspFunction_normalizedDerivOfComplex hf hper hmero
  have hBasisMero : MeromorphicAt (cuspFunction 1 (weightTwoBasis r)) 0 := by
    have hc : (-((r + 1 : ℕ) : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))
    have hfun : weightTwoBasis r =
        (-((r + 1 : ℕ) : ℂ))⁻¹ • Derivative.normalizedDerivOfComplex (j ^ (r + 1)) := by
      rw [normalizedDerivOfComplex_j_pow]
      ext τ
      simp only [Pi.smul_apply, inv_smul_smul₀ hc]
    rw [hfun, show ((-((r + 1 : ℕ) : ℂ))⁻¹ •
        Derivative.normalizedDerivOfComplex (j ^ (r + 1))) =
        (fun _ : ℍ ↦ (-((r + 1 : ℕ) : ℂ))⁻¹) *
          Derivative.normalizedDerivOfComplex (j ^ (r + 1)) by ext; simp]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _) hDmero
  have hzero := laurentQExpansion_coeff_zero_normalizedDerivOfComplex hf hper hmero
  rw [normalizedDerivOfComplex_j_pow,
    TauCeti.UpperHalfPlane.laurentQExpansion_smul hBasisMero] at hzero
  change (-((r + 1 : ℕ) : ℂ)) *
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff 0 = 0 at hzero
  exact (mul_eq_zero.mp hzero).resolve_left
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)))

private def weightTwoUnit : ℍ → ℂ :=
  ⇑(_root_.ModularForm.E₆) * (⇑(_root_.ModularForm.E₄) : ℍ → ℂ)⁻¹

private theorem analyticAt_cuspFunction_weightTwoUnit :
    AnalyticAt ℂ (cuspFunction 1 weightTwoUnit) 0 := by
  have h4 := ModularFormClass.analyticAt_cuspFunction_zero
    _root_.ModularForm.E₄ one_pos one_mem_strictPeriods_SL
  have h6 := ModularFormClass.analyticAt_cuspFunction_zero
    _root_.ModularForm.E₆ one_pos one_mem_strictPeriods_SL
  have h40q : (qExpansion 1 ⇑(_root_.ModularForm.E₄)).coeff 0 = 1 := by
    simpa using EisensteinSeries.E_qExpansion_coeff_zero (by omega) ⟨2, rfl⟩
  have h40 : cuspFunction 1 ⇑(_root_.ModularForm.E₄) 0 = 1 := by
    simpa [_root_.UpperHalfPlane.qExpansion_coeff, iteratedDeriv_zero] using h40q
  have hinv : AnalyticAt ℂ (fun q ↦ (cuspFunction 1 ⇑(_root_.ModularForm.E₄) q)⁻¹) 0 :=
    h4.inv (by simp [h40])
  have hrhs : AnalyticAt ℂ (fun q ↦ cuspFunction 1 ⇑(_root_.ModularForm.E₆) q *
      (cuspFunction 1 ⇑(_root_.ModularForm.E₄) q)⁻¹) 0 := h6.mul hinv
  have hmul := UpperHalfPlane.cuspFunction_map₂_eventuallyEq (h := (1 : ℝ))
    (fun x y : ℂ ↦ x * y) ⇑(_root_.ModularForm.E₆)
      (⇑(_root_.ModularForm.E₄) : ℍ → ℂ)⁻¹
  have hi := UpperHalfPlane.cuspFunction_map_eventuallyEq (h := (1 : ℝ))
    (fun x : ℂ ↦ x⁻¹) ⇑(_root_.ModularForm.E₄)
  have heq : cuspFunction 1 weightTwoUnit =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction 1 ⇑(_root_.ModularForm.E₆) q *
        (cuspFunction 1 ⇑(_root_.ModularForm.E₄) q)⁻¹ := by
    change cuspFunction 1 (fun τ ↦ _root_.ModularForm.E₆ τ *
      (_root_.ModularForm.E₄ τ)⁻¹) =ᶠ[𝓝[≠] 0] _
    filter_upwards [hmul, hi] with q h₁ h₂
    exact h₁.trans (congrArg₂ (· * ·) rfl h₂)
  exact hrhs.congr
    (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
      heq hrhs.continuousAt).symm

private theorem cuspFunction_weightTwoUnit_zero :
    cuspFunction 1 weightTwoUnit 0 = 1 := by
  have h4 := ModularFormClass.analyticAt_cuspFunction_zero
    _root_.ModularForm.E₄ one_pos one_mem_strictPeriods_SL
  have h6 := ModularFormClass.analyticAt_cuspFunction_zero
    _root_.ModularForm.E₆ one_pos one_mem_strictPeriods_SL
  have h40q : (qExpansion 1 ⇑(_root_.ModularForm.E₄)).coeff 0 = 1 := by
    simpa using EisensteinSeries.E_qExpansion_coeff_zero (by omega) ⟨2, rfl⟩
  have h60q : (qExpansion 1 ⇑(_root_.ModularForm.E₆)).coeff 0 = 1 := by
    simpa using EisensteinSeries.E_qExpansion_coeff_zero (by omega) ⟨3, rfl⟩
  have h40 : cuspFunction 1 ⇑(_root_.ModularForm.E₄) 0 = 1 := by
    simpa [_root_.UpperHalfPlane.qExpansion_coeff, iteratedDeriv_zero] using h40q
  have h60 : cuspFunction 1 ⇑(_root_.ModularForm.E₆) 0 = 1 := by
    simpa [_root_.UpperHalfPlane.qExpansion_coeff, iteratedDeriv_zero] using h60q
  have hrhs : AnalyticAt ℂ (fun q ↦ cuspFunction 1 ⇑(_root_.ModularForm.E₆) q *
      (cuspFunction 1 ⇑(_root_.ModularForm.E₄) q)⁻¹) 0 :=
    h6.mul (h4.inv (by simp [h40]))
  have hmul := UpperHalfPlane.cuspFunction_map₂_eventuallyEq (h := (1 : ℝ))
    (fun x y : ℂ ↦ x * y) ⇑(_root_.ModularForm.E₆)
      (⇑(_root_.ModularForm.E₄) : ℍ → ℂ)⁻¹
  have hi := UpperHalfPlane.cuspFunction_map_eventuallyEq (h := (1 : ℝ))
    (fun x : ℂ ↦ x⁻¹) ⇑(_root_.ModularForm.E₄)
  have heq : cuspFunction 1 weightTwoUnit =ᶠ[𝓝 0]
      fun q ↦ cuspFunction 1 ⇑(_root_.ModularForm.E₆) q *
        (cuspFunction 1 ⇑(_root_.ModularForm.E₄) q)⁻¹ :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt (by
      change cuspFunction 1 (fun τ ↦ _root_.ModularForm.E₆ τ *
        (_root_.ModularForm.E₄ τ)⁻¹) =ᶠ[𝓝[≠] 0] _
      filter_upwards [hmul, hi] with q h₁ h₂
      exact h₁.trans (congrArg₂ (· * ·) rfl h₂)) hrhs.continuousAt
  rw [heq.eq_of_nhds]
  simp [h40, h60]

private theorem weightTwoBasis_eq (r : ℕ) :
    weightTwoBasis r = weightTwoUnit * j ^ (r + 1) := by
  ext τ
  have hseed : weightTwoSeed τ = weightTwoUnit τ * j τ := by
    simp only [weightTwoSeed, weightTwoUnit, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply,
      j_apply, div_eq_mul_inv]
    by_cases h4 : _root_.ModularForm.E₄ τ = 0
    · simp [h4]
    · field_simp [_root_.ModularForm.discriminant_ne_zero τ, h4]
  simp only [weightTwoBasis, Pi.mul_apply, Pi.pow_apply]
  rw [hseed, pow_succ]
  ring

private theorem orderTop_laurentQExpansion_weightTwoUnit :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoUnit).orderTop = 0 := by
  rw [TauCeti.UpperHalfPlane.orderTop_laurentQExpansion
    analyticAt_cuspFunction_weightTwoUnit.meromorphicAt]
  apply le_antisymm
  · exact le_of_not_gt fun h ↦ by
      have hz :=
        analyticAt_cuspFunction_weightTwoUnit.meromorphicOrderAt_pos_iff_eq_zero.mp h
      rw [cuspFunction_weightTwoUnit_zero] at hz
      exact one_ne_zero hz
  · exact analyticAt_cuspFunction_weightTwoUnit.meromorphicOrderAt_nonneg

private theorem leadingCoeff_laurentQExpansion_weightTwoUnit :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoUnit).leadingCoeff = 1 := by
  have hne : TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoUnit ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, orderTop_laurentQExpansion_weightTwoUnit]
    exact WithTop.coe_ne_top
  have hord : (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoUnit).order = 0 := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne,
      orderTop_laurentQExpansion_weightTwoUnit]
    norm_num
  rw [HahnSeries.leadingCoeff_eq, hord]
  exact TauCeti.UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt
    analyticAt_cuspFunction_weightTwoUnit |>.trans cuspFunction_weightTwoUnit_zero

/-- The `r`-th canonical basis element has exact Laurent order `-(r+1)`. -/
@[simp] theorem orderTop_laurentQExpansion_weightTwoBasis (r : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).orderTop =
      -(r + 1 : ℕ) := by
  rw [weightTwoBasis_eq,
    TauCeti.UpperHalfPlane.laurentQExpansion_mul
      analyticAt_cuspFunction_weightTwoUnit.meromorphicAt
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow
        meromorphicAt_cuspFunction_j (r + 1)),
    TauCeti.UpperHalfPlane.laurentQExpansion_pow meromorphicAt_cuspFunction_j,
    HahnSeries.orderTop_mul, orderTop_laurentQExpansion_weightTwoUnit,
    HahnSeries.orderTop_pow, orderTop_laurentQExpansion_j]
  norm_num

/-- The leading Laurent coefficient of every canonical basis element is `1`. -/
@[simp] theorem leadingCoeff_laurentQExpansion_weightTwoBasis (r : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).leadingCoeff = 1 := by
  rw [weightTwoBasis_eq,
    TauCeti.UpperHalfPlane.laurentQExpansion_mul
      analyticAt_cuspFunction_weightTwoUnit.meromorphicAt
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow
        meromorphicAt_cuspFunction_j (r + 1)),
    TauCeti.UpperHalfPlane.laurentQExpansion_pow meromorphicAt_cuspFunction_j,
    HahnSeries.leadingCoeff_mul, leadingCoeff_laurentQExpansion_weightTwoUnit,
    HahnSeries.leadingCoeff_pow, leadingCoeff_laurentQExpansion_j]
  simp

private theorem meromorphicAt_cuspFunction_weightTwoBasis (r : ℕ) :
    MeromorphicAt (cuspFunction 1 (weightTwoBasis r)) 0 := by
  rw [weightTwoBasis_eq]
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
    analyticAt_cuspFunction_weightTwoUnit.meromorphicAt
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow
      meromorphicAt_cuspFunction_j (r + 1))

/-- Coefficients strictly below the leading exponent of a canonical basis element vanish. -/
theorem laurentQExpansion_weightTwoBasis_coeff_eq_zero_of_lt (r : ℕ) {n : ℤ}
    (hn : n < -(r + 1 : ℕ)) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff n = 0 := by
  apply HahnSeries.le_orderTop_iff_forall.mp
    (show ((-(r + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).orderTop by
        rw [orderTop_laurentQExpansion_weightTwoBasis]
        norm_cast)
  exact WithTop.coe_lt_coe.mpr hn

/-- The coefficient at the leading exponent of a canonical basis element is `1`. -/
theorem laurentQExpansion_weightTwoBasis_coeff_leading (r : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff
      (-(r + 1 : ℕ)) = 1 := by
  let F := TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)
  have hne : F ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top]
    simp [F]
  have hord : F.order = -(r + 1 : ℕ) := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne]
    simp [F]
  rw [← leadingCoeff_laurentQExpansion_weightTwoBasis r, HahnSeries.leadingCoeff_eq, hord]

/-- The finite principal-coefficient matrix of the canonical weight-two family. -/
def weightTwoPrincipalMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i r ↦ (TauCeti.UpperHalfPlane.laurentQExpansion 1
    (weightTwoBasis r)).coeff (-(i + 1 : ℕ))

/-- The principal-coefficient matrix is upper triangular. -/
theorem weightTwoPrincipalMatrix_isUpperTriangular (N : ℕ) :
    (weightTwoPrincipalMatrix N).IsUpperTriangular := by
  intro i r hri
  change (r : ℕ) < i at hri
  exact laurentQExpansion_weightTwoBasis_coeff_eq_zero_of_lt r (by
    push_cast
    omega)

@[simp] theorem weightTwoPrincipalMatrix_diag (N : ℕ) (r : Fin N) :
    weightTwoPrincipalMatrix N r r = 1 :=
  laurentQExpansion_weightTwoBasis_coeff_leading r

@[simp] theorem weightTwoPrincipalMatrix_det (N : ℕ) :
    (weightTwoPrincipalMatrix N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (weightTwoPrincipalMatrix_isUpperTriangular N)]
  simp

/-- An `Invertible` structure on the unitriangular principal-coefficient matrix, built from its
unit determinant. -/
@[instance_reducible] noncomputable def weightTwoPrincipalMatrixInvertible (N : ℕ) :
    Invertible (weightTwoPrincipalMatrix N) :=
  Matrix.invertibleOfIsUnitDet (weightTwoPrincipalMatrix N) (by simp)

/-- The explicit inverse-matrix parameters realizing prescribed negative coefficients. -/
noncomputable def weightTwoPrincipalParameters (N : ℕ) (c : Fin N → ℂ) : Fin N → ℂ :=
  ((weightTwoPrincipalMatrix N).toLinearEquiv'
    (weightTwoPrincipalMatrixInvertible N)).symm c

@[simp] theorem weightTwoPrincipalMatrix_mulVec_parameters (N : ℕ) (c : Fin N → ℂ) :
    Matrix.mulVec (weightTwoPrincipalMatrix N) (weightTwoPrincipalParameters N c) = c := by
  change ((weightTwoPrincipalMatrix N).toLinearEquiv'
    (weightTwoPrincipalMatrixInvertible N))
      (((weightTwoPrincipalMatrix N).toLinearEquiv'
        (weightTwoPrincipalMatrixInvertible N)).symm c) = c
  exact LinearEquiv.apply_symm_apply _ c

/-- The actual weight-two weak form realizing a prescribed negative principal part. -/
noncomputable def weightTwoPrincipalForm (N : ℕ) (c : Fin N → ℂ) : ℍ → ℂ :=
  ∑ r, weightTwoPrincipalParameters N c r • weightTwoBasis r

/-- The principal-part construction is an actual full-group weak form of weight two. -/
theorem isWeakForm_weightTwoPrincipalForm (N : ℕ) (c : Fin N → ℂ) :
    IsWeakForm ⊤ 2 (weightTwoPrincipalForm N c) := by
  classical
  unfold weightTwoPrincipalForm
  exact Finset.univ.induction_on isWeakForm_zero fun r s hrs hs ↦ by
    rw [Finset.sum_insert hrs]
    exact (isWeakForm_weightTwoBasis r).smul _ |>.add hs

private theorem meromorphicAt_cuspFunction_weightTwoPrincipalForm
    (N : ℕ) (c : Fin N → ℂ) :
    MeromorphicAt (cuspFunction 1 (weightTwoPrincipalForm N c)) 0 := by
  have hf := isWeakForm_weightTwoPrincipalForm N c
  simpa using hf.meromorphicAt_cuspFunction_slash (1 : SL(2, ℤ))

private theorem laurentQExpansion_weightTwoPrincipalForm
    (N : ℕ) (c : Fin N → ℂ) :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoPrincipalForm N c) =
      ∑ r, weightTwoPrincipalParameters N c r •
        TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r) := by
  classical
  unfold weightTwoPrincipalForm
  have hmero (s : Finset (Fin N)) : MeromorphicAt
      (cuspFunction 1 (∑ r ∈ s, weightTwoPrincipalParameters N c r • weightTwoBasis r)) 0 := by
    induction s using Finset.induction_on with
    | empty =>
        exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (h := 1) (0 : ℂ)
    | @insert i t hit ih =>
        rw [Finset.sum_insert hit]
        have hi : MeromorphicAt
            (cuspFunction 1 (weightTwoPrincipalParameters N c i • weightTwoBasis i)) 0 := by
          rw [show weightTwoPrincipalParameters N c i • weightTwoBasis i =
            (fun _ : ℍ ↦ weightTwoPrincipalParameters N c i) * weightTwoBasis i by ext; simp]
          exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
            (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _)
            (meromorphicAt_cuspFunction_weightTwoBasis i)
        exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add
          hi ih
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | @insert r s hrs ih =>
      rw [Finset.sum_insert hrs, Finset.sum_insert hrs]
      have hr : MeromorphicAt
          (cuspFunction 1 (weightTwoPrincipalParameters N c r • weightTwoBasis r)) 0 := by
        rw [show weightTwoPrincipalParameters N c r • weightTwoBasis r =
          (fun _ : ℍ ↦ weightTwoPrincipalParameters N c r) * weightTwoBasis r by ext; simp]
        exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
          (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _)
          (meromorphicAt_cuspFunction_weightTwoBasis r)
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_add
        hr (hmero s)]
      · rw [TauCeti.UpperHalfPlane.laurentQExpansion_smul
          (meromorphicAt_cuspFunction_weightTwoBasis r), ih]

/-- The constructed weak form has exactly the prescribed negative coefficients. -/
theorem laurentQExpansion_weightTwoPrincipalForm_coeff
    (N : ℕ) (c : Fin N → ℂ) (i : Fin N) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoPrincipalForm N c)).coeff (-(i + 1 : ℕ)) = c i := by
  rw [laurentQExpansion_weightTwoPrincipalForm]
  have h := congrFun (weightTwoPrincipalMatrix_mulVec_parameters N c) i
  simpa [Matrix.mulVec, dotProduct, weightTwoPrincipalMatrix,
    HahnSeries.coeff_sum, HahnSeries.coeff_smul, mul_comm] using h

/-- The construction has no Laurent terms below its prescribed pole cutoff. -/
theorem laurentQExpansion_weightTwoPrincipalForm_coeff_eq_zero_of_lt
    (N : ℕ) (c : Fin N → ℂ) {n : ℤ} (hn : n < -N) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoPrincipalForm N c)).coeff n = 0 := by
  rw [laurentQExpansion_weightTwoPrincipalForm, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [HahnSeries.coeff_smul,
    laurentQExpansion_weightTwoBasis_coeff_eq_zero_of_lt r (by omega), smul_zero]

/-- The constructed weight-two weak form has zero constant Laurent coefficient. -/
@[simp] theorem laurentQExpansion_weightTwoPrincipalForm_coeff_zero
    (N : ℕ) (c : Fin N → ℂ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoPrincipalForm N c)).coeff 0 = 0 := by
  rw [laurentQExpansion_weightTwoPrincipalForm, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [HahnSeries.coeff_smul, laurentQExpansion_weightTwoBasis_coeff_zero, smul_zero]

private theorem exists_fin_eq_neg_of_neg_le {N : ℕ} {n : ℤ}
    (hN : -N ≤ n) (hn : n < 0) : ∃ i : Fin N, n = -(i + 1 : ℕ) := by
  let i : ℕ := (-n).toNat - 1
  have hi : i < N := by
    dsimp [i]
    omega
  refine ⟨⟨i, hi⟩, ?_⟩
  dsimp [i]
  omega

private theorem eq_zero_of_isWeakForm_orderTop_nonneg {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ 2 f)
    (h0 : 0 ≤ (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop) : f = 0 := by
  have hbdd : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (f ∣[(2 : ℤ)] g) := by
    intro g
    rw [hf.slash_eq g (Subgroup.mem_top g)]
    have ht := hf.tendsto_slash_atImInfty (1 : SL(2, ℤ)) (by simpa using h0)
    rw [SlashAction.slash_one] at ht
    exact Tendsto.isBigO_one ℝ ht
  obtain ⟨F, hF⟩ := exists_modularForm_coe_eq_iff.mpr ⟨hf, hbdd⟩
  have hmap : Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (⊤ : Subgroup (SL(2, ℤ))) = 𝒮ℒ := Subgroup.map_top _
  let F' : _root_.ModularForm 𝒮ℒ 2 :=
    _root_.ModularForm.mcast rfl F hmap.symm
  have hF' : ⇑F' = f := by simpa [F'] using hF
  have hF0 : F' = 0 := rank_zero_iff_forall_zero.mp
    _root_.ModularForm.levelOne_weight_two_rank_zero F'
  rw [hF0] at hF'
  simpa using hF'.symm

/-- A weight-two weak form with pole order at most `N` is the canonical construction determined
by its `N` negative Laurent coefficients. -/
theorem eq_weightTwoPrincipalForm (N : ℕ) {f : ℍ → ℂ} (hf : IsWeakForm ⊤ 2 f)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop) :
    f = weightTwoPrincipalForm N fun i ↦
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff (-(i + 1 : ℕ)) := by
  let c : Fin N → ℂ := fun i ↦
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff (-(i + 1 : ℕ))
  let g := f - weightTwoPrincipalForm N c
  have hg : IsWeakForm ⊤ 2 g := hf.sub (isWeakForm_weightTwoPrincipalForm N c)
  have hfbelow := HahnSeries.le_orderTop_iff_forall.mp hN
  have hL : TauCeti.UpperHalfPlane.laurentQExpansion 1 g =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 f -
        TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoPrincipalForm N c) := by
    exact TauCeti.UpperHalfPlane.laurentQExpansion_sub
      (by simpa using hf.meromorphicAt_cuspFunction_slash (1 : SL(2, ℤ)))
      (meromorphicAt_cuspFunction_weightTwoPrincipalForm N c)
  have hg0 : 0 ≤ (TauCeti.UpperHalfPlane.laurentQExpansion 1 g).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    rw [hL, HahnSeries.coeff_sub]
    by_cases hnN : n < -N
    · rw [hfbelow n (WithTop.coe_lt_coe.mpr hnN),
        laurentQExpansion_weightTwoPrincipalForm_coeff_eq_zero_of_lt N c hnN, sub_zero]
    · obtain ⟨i, rfl⟩ := exists_fin_eq_neg_of_neg_le (le_of_not_gt hnN)
        (WithTop.coe_lt_coe.mp hn)
      rw [laurentQExpansion_weightTwoPrincipalForm_coeff]
      change (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff
        (-(i + 1 : ℕ)) - c i = 0
      simp [c]
  have : g = 0 := eq_zero_of_isWeakForm_orderTop_nonneg hg hg0
  exact sub_eq_zero.mp this

/-- Every actual full-group weak modular form of weight two has zero constant Laurent
coefficient. -/
theorem laurentQExpansion_coeff_zero_of_isWeakForm_weight_two {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ 2 f) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff 0 = 0 := by
  have hm : MeromorphicAt (cuspFunction 1 f) 0 := by
    simpa using hf.meromorphicAt_cuspFunction_slash (1 : SL(2, ℤ))
  obtain ⟨N, hN⟩ := TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction 1 f
  have horder : ((-N : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop := by
    rwa [TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hm]
  rw [eq_weightTwoPrincipalForm N hf horder]
  exact laurentQExpansion_weightTwoPrincipalForm_coeff_zero _ _

private theorem weightTwoPrincipalForm_orderTop (N : ℕ) (c : Fin N → ℂ) :
    ((-N : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion 1
        (weightTwoPrincipalForm N c)).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro n hn
  exact laurentQExpansion_weightTwoPrincipalForm_coeff_eq_zero_of_lt N c
    (WithTop.coe_lt_coe.mp hn)

/-- Every prescribed list of `N` negative coefficients is realized by a unique actual
weight-two weak form with pole order at most `N`. -/
theorem existsUnique_isWeakForm_weightTwo_principalPart (N : ℕ) (c : Fin N → ℂ) :
    ∃! f : ℍ → ℂ, IsWeakForm ⊤ 2 f ∧
      ((-N : ℤ) : WithTop ℤ) ≤
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop ∧
      ∀ i : Fin N, (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff
        (-(i + 1 : ℕ)) = c i := by
  refine ⟨weightTwoPrincipalForm N c,
    ⟨isWeakForm_weightTwoPrincipalForm N c, weightTwoPrincipalForm_orderTop N c,
      laurentQExpansion_weightTwoPrincipalForm_coeff N c⟩, ?_⟩
  rintro f ⟨hf, horder, hcoeff⟩
  calc
    f = weightTwoPrincipalForm N (fun i ↦
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff (-(i + 1 : ℕ))) :=
      eq_weightTwoPrincipalForm N hf horder
    _ = weightTwoPrincipalForm N c := by
      congr 1
      funext i
      exact hcoeff i

/-- Data on exponents `[-N,0]` are realizable by an actual weight-two weak form exactly when
the specified constant term is zero. -/
theorem exists_isWeakForm_weightTwo_principalPart_iff (N : ℕ) (c : Fin N → ℂ) (a₀ : ℂ) :
    (∃ f : ℍ → ℂ, IsWeakForm ⊤ 2 f ∧
      ((-N : ℤ) : WithTop ℤ) ≤
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop ∧
      (∀ i : Fin N, (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff
        (-(i + 1 : ℕ)) = c i) ∧
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff 0 = a₀) ↔ a₀ = 0 := by
  constructor
  · rintro ⟨f, hf, _, _, hzero⟩
    rw [laurentQExpansion_coeff_zero_of_isWeakForm_weight_two hf] at hzero
    exact hzero.symm
  · rintro rfl
    exact ⟨weightTwoPrincipalForm N c, isWeakForm_weightTwoPrincipalForm N c,
      weightTwoPrincipalForm_orderTop N c,
      laurentQExpansion_weightTwoPrincipalForm_coeff N c,
      laurentQExpansion_weightTwoPrincipalForm_coeff_zero N c⟩

/-- At cutoff zero the principal-part construction is the zero function. -/
@[simp] theorem weightTwoPrincipalForm_zero_cutoff (c : Fin 0 → ℂ) :
    weightTwoPrincipalForm 0 c = 0 := by
  simp [weightTwoPrincipalForm]

/-- Zero principal data produce the zero weak form. -/
@[simp] theorem weightTwoPrincipalForm_zero (N : ℕ) :
    weightTwoPrincipalForm N 0 = 0 := by
  symm
  have h := eq_weightTwoPrincipalForm N
    (isWeakForm_zero : IsWeakForm ⊤ 2 (0 : ℍ → ℂ)) (by simp)
  have hc : (fun _ : Fin N ↦ (0 : ℂ)) = (0 : Fin N → ℂ) := rfl
  simpa only [TauCeti.UpperHalfPlane.laurentQExpansion_zero, HahnSeries.coeff_zero, hc] using h

/-- At cutoff one, unit principal data give the canonical seed. -/
theorem weightTwoPrincipalForm_one :
    weightTwoPrincipalForm 1 (fun _ ↦ 1) = weightTwoSeed := by
  have horder : ((-(1 : ℕ) : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed).orderTop := by
    rw [show weightTwoSeed = weightTwoBasis 0 by simp [weightTwoBasis],
      orderTop_laurentQExpansion_weightTwoBasis]
    norm_num
  have h := eq_weightTwoPrincipalForm 1 isWeakForm_weightTwoSeed horder
  calc
    weightTwoPrincipalForm 1 (fun _ ↦ 1) =
        weightTwoPrincipalForm 1 (fun i ↦
          (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed).coeff
            (-(i + 1 : ℕ))) := by
      congr 1
      funext i
      fin_cases i
      simpa [weightTwoBasis] using
        (laurentQExpansion_weightTwoBasis_coeff_leading 0).symm
    _ = weightTwoSeed := h.symm

/-- The linear construction from principal coefficients to actual functions. -/
noncomputable def weightTwoPrincipalFormLinearMap (N : ℕ) :
    (Fin N → ℂ) →ₗ[ℂ] (ℍ → ℂ) where
  toFun := weightTwoPrincipalForm N
  map_add' c d := by
    funext τ
    simp [weightTwoPrincipalForm, weightTwoPrincipalParameters, map_add,
      Finset.sum_add_distrib, add_smul]
  map_smul' a c := by
    funext τ
    simp [weightTwoPrincipalForm, weightTwoPrincipalParameters, map_smul,
      Finset.mul_sum, mul_assoc]

/-- The native space of actual level-one weight-two weak forms with pole order at most `N`. -/
def WeightTwoPoleSpace (N : ℕ) : Submodule ℂ (ℍ → ℂ) :=
  LinearMap.range (weightTwoPrincipalFormLinearMap N)

/-- A function lies in `WeightTwoPoleSpace N` iff it is a full-group weight-two weak form with
Laurent order at least `-N`. -/
theorem mem_weightTwoPoleSpace_iff (N : ℕ) (f : ℍ → ℂ) :
    f ∈ WeightTwoPoleSpace N ↔ IsWeakForm ⊤ 2 f ∧
      ((-N : ℤ) : WithTop ℤ) ≤
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop := by
  constructor
  · rintro ⟨c, rfl⟩
    change IsWeakForm ⊤ 2 (weightTwoPrincipalForm N c) ∧
      ((-N : ℤ) : WithTop ℤ) ≤
        (TauCeti.UpperHalfPlane.laurentQExpansion 1
          (weightTwoPrincipalForm N c)).orderTop
    exact ⟨isWeakForm_weightTwoPrincipalForm N c, weightTwoPrincipalForm_orderTop N c⟩
  · rintro ⟨hf, horder⟩
    exact ⟨fun i ↦ (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff
      (-(i + 1 : ℕ)), (eq_weightTwoPrincipalForm N hf horder).symm⟩

theorem weightTwoPrincipalFormLinearMap_injective (N : ℕ) :
    Function.Injective (weightTwoPrincipalFormLinearMap N) := by
  intro c d h
  change weightTwoPrincipalForm N c = weightTwoPrincipalForm N d at h
  funext i
  have hi := congrArg (fun f : ℍ → ℂ ↦
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff (-(i + 1 : ℕ))) h
  rw [laurentQExpansion_weightTwoPrincipalForm_coeff,
    laurentQExpansion_weightTwoPrincipalForm_coeff] at hi
  exact hi

/-- Principal coefficients and actual weight-two weak forms of pole order at most `N` are
complex-linearly equivalent. -/
noncomputable def weightTwoPrincipalEquiv (N : ℕ) :
    (Fin N → ℂ) ≃ₗ[ℂ] WeightTwoPoleSpace N :=
  LinearEquiv.ofBijective (weightTwoPrincipalFormLinearMap N).rangeRestrict
    ⟨(fun c d h ↦ weightTwoPrincipalFormLinearMap_injective N
        (congrArg Subtype.val h)), fun f ↦ by
      rcases f.property with ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩⟩

/-- The inverse linear equivalence is the genuine negative-principal-coefficient map. -/
@[simp] theorem weightTwoPrincipalEquiv_symm_apply (N : ℕ) (f : WeightTwoPoleSpace N)
    (i : Fin N) :
    (weightTwoPrincipalEquiv N).symm f i =
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (f : ℍ → ℂ)).coeff
        (-(i + 1 : ℕ)) := by
  let c := (weightTwoPrincipalEquiv N).symm f
  have hfun : weightTwoPrincipalForm N c = (f : ℍ → ℂ) := by
    change weightTwoPrincipalForm N ((weightTwoPrincipalEquiv N).symm f) = _
    exact congrArg Subtype.val ((weightTwoPrincipalEquiv N).apply_symm_apply f)
  calc
    (weightTwoPrincipalEquiv N).symm f i =
        (TauCeti.UpperHalfPlane.laurentQExpansion 1
          (weightTwoPrincipalForm N c)).coeff (-(i + 1 : ℕ)) := by
      symm
      exact laurentQExpansion_weightTwoPrincipalForm_coeff N c i
    _ = (TauCeti.UpperHalfPlane.laurentQExpansion 1 (f : ℍ → ℂ)).coeff
          (-(i + 1 : ℕ)) := congrArg (fun g : ℍ → ℂ ↦
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 g).coeff (-(i + 1 : ℕ))) hfun

/-- The complex dimension of the pole-`N` weight-two weak space is exactly `N`. -/
@[simp] theorem finrank_weightTwoPoleSpace (N : ℕ) :
    Module.finrank ℂ (WeightTwoPoleSpace N) = N := by
  rw [← (weightTwoPrincipalEquiv N).finrank_eq]
  simp

private theorem analyticAt_cuspFunction_qParam_mul_weightTwoSeed :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦
      Function.Periodic.qParam 1 τ * weightTwoSeed τ)) 0 := by
  have hmero : MeromorphicAt (cuspFunction 1 weightTwoSeed) 0 := by
    simpa [weightTwoBasis] using meromorphicAt_cuspFunction_weightTwoBasis 0
  simpa only [pow_one] using
    (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul (k := 1) hmero (by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmero]
    rw [show weightTwoSeed = weightTwoBasis 0 by simp [weightTwoBasis],
      orderTop_laurentQExpansion_weightTwoBasis]
    norm_num))

private theorem qExpansion_qParam_mul_weightTwoSeed_mul_discriminant :
    qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ * weightTwoSeed τ) *
        qExpansion 1 _root_.ModularForm.discriminant =
      PowerSeries.X * qExpansion 1 _root_.ModularForm.E₄ ^ 2 *
        qExpansion 1 _root_.ModularForm.E₆ := by
  have hΔ := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  let G := (_root_.ModularForm.E₄.pow 2).mul _root_.ModularForm.E₆
  have hG := ModularFormClass.analyticAt_cuspFunction_zero G one_pos
    one_mem_strictPeriods_SL
  have hq := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1
  have hfun : (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ * weightTwoSeed τ) *
      ⇑CuspForm.discriminant =
        (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) * ⇑G := by
    funext τ
    simp only [Pi.mul_apply, CuspForm.coe_discriminant, weightTwoSeed,
      G, _root_.ModularForm.coe_mul, _root_.ModularForm.coe_pow,
      Pi.pow_apply, Pi.inv_apply]
    field_simp [_root_.ModularForm.discriminant_ne_zero τ]
  rw [← CuspForm.coe_discriminant,
    ← qExpansion_mul analyticAt_cuspFunction_qParam_mul_weightTwoSeed hΔ,
    hfun, qExpansion_mul hq hG,
    TauCeti.UpperHalfPlane.qExpansion_qParam one_pos,
    _root_.ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL
      (_root_.ModularForm.E₄.pow 2) _root_.ModularForm.E₆,
    _root_.ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  simp [mul_assoc]

private theorem qExpansion_qParam_mul_weightTwoSeed_mem_intRange :
    qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ * weightTwoSeed τ) ∈
      (PowerSeries.map (Int.castRingHom ℂ)).range := by
  have h4 : qExpansion 1 _root_.ModularForm.E₄ ∈
      (PowerSeries.map (Int.castRingHom ℂ)).range :=
    ⟨_, qExpansion_E₄_eq.symm⟩
  have h6 : qExpansion 1 _root_.ModularForm.E₆ ∈
      (PowerSeries.map (Int.castRingHom ℂ)).range :=
    ⟨_, qExpansion_E₆_eq.symm⟩
  apply mem_range_map_of_qExpansion_discriminant_mul_mem (Int.castRingHom ℂ)
  rw [mul_comm, qExpansion_qParam_mul_weightTwoSeed_mul_discriminant]
  exact mul_mem (mul_mem ⟨PowerSeries.X, by simp⟩ (pow_mem h4 2)) h6

/-- Every Laurent coefficient of the canonical weight-two seed is an integer. -/
theorem exists_laurentQExpansion_weightTwoSeed_coeff_eq_intCast (n : ℤ) :
    ∃ m : ℤ,
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed).coeff n = m := by
  have hL := TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul
    (f := weightTwoSeed) (k := 1) one_pos (by
      simpa only [pow_one] using analyticAt_cuspFunction_qParam_mul_weightTwoSeed)
  rw [hL,
    HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hn
  · exact ⟨0, by simp⟩
  · rcases qExpansion_qParam_mul_weightTwoSeed_mem_intRange with ⟨Q, hQ⟩
    refine ⟨Q.coeff (n - -(1 : ℤ)).natAbs, ?_⟩
    have hcoeff := congrArg (PowerSeries.coeff (n - -(1 : ℤ)).natAbs) hQ
    simpa using hcoeff.symm

/-- Every Laurent coefficient of every canonical weight-two basis element is an integer. -/
theorem exists_laurentQExpansion_weightTwoBasis_coeff_eq_intCast (r : ℕ) (n : ℤ) :
    ∃ m : ℤ,
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff n = m := by
  have hseed : TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) :
        LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS :=
    HahnSeries.mem_map_rangeS.mpr fun n ↦ by
      obtain ⟨m, hm⟩ := exists_laurentQExpansion_weightTwoSeed_coeff_eq_intCast n
      exact ⟨m, (map_intCast (Int.castRingHom ℂ) m).trans hm.symm⟩
  have hbasis : TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r) ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) :
        LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS := by
    rw [weightTwoBasis, TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (by simpa [weightTwoBasis] using meromorphicAt_cuspFunction_weightTwoBasis 0)
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow
        meromorphicAt_cuspFunction_j r),
      TauCeti.UpperHalfPlane.laurentQExpansion_pow meromorphicAt_cuspFunction_j]
    exact mul_mem hseed (pow_mem (laurentQExpansion_j_mem_map_rangeS
      (Int.castRingHom ℂ)) r)
  obtain ⟨m, hm⟩ := HahnSeries.mem_map_rangeS.mp hbasis n
  exact ⟨m, hm.symm⟩

/-- The integral lift of the canonical principal-coefficient matrix. -/
noncomputable def weightTwoPrincipalMatrixInt (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i r ↦ Classical.choose
    (exists_laurentQExpansion_weightTwoBasis_coeff_eq_intCast r (-(i + 1 : ℕ)))

@[simp] theorem weightTwoPrincipalMatrixInt_cast (N : ℕ) (i r : Fin N) :
    (weightTwoPrincipalMatrixInt N i r : ℂ) = weightTwoPrincipalMatrix N i r := by
  exact (Classical.choose_spec
    (exists_laurentQExpansion_weightTwoBasis_coeff_eq_intCast r (-(i + 1 : ℕ)))).symm

@[simp] theorem weightTwoPrincipalMatrixInt_det (N : ℕ) :
    (weightTwoPrincipalMatrixInt N).det = 1 := by
  apply Int.cast_injective (α := ℂ)
  calc
    ((weightTwoPrincipalMatrixInt N).det : ℂ) =
        ((Int.castRingHom ℂ).mapMatrix (weightTwoPrincipalMatrixInt N)).det := by
      exact (Int.castRingHom ℂ).map_det (weightTwoPrincipalMatrixInt N)
    _ = (weightTwoPrincipalMatrix N).det := by
      congr 1
      ext i r
      exact weightTwoPrincipalMatrixInt_cast N i r
    _ = (1 : ℤ) := by simp

/-- Integral principal data give integral coefficients in the canonical basis. -/
theorem exists_weightTwoPrincipalParameters_eq_intCast (N : ℕ) (c : Fin N → ℤ) :
    ∃ p : Fin N → ℤ,
      weightTwoPrincipalParameters N (fun i ↦ (c i : ℂ)) = fun r ↦ (p r : ℂ) := by
  let M := weightTwoPrincipalMatrixInt N
  let p := Matrix.mulVec M.adjugate c
  have hp : Matrix.mulVec M p = c := by
    rw [show Matrix.mulVec M p = Matrix.mulVec (M * M.adjugate) c by
      simp only [p, Matrix.mulVec_mulVec], Matrix.mul_adjugate,
      weightTwoPrincipalMatrixInt_det, one_smul, Matrix.one_mulVec]
  refine ⟨p, ?_⟩
  apply ((weightTwoPrincipalMatrix N).toLinearEquiv'
    (weightTwoPrincipalMatrixInvertible N)).injective
  change ((weightTwoPrincipalMatrix N).toLinearEquiv'
      (weightTwoPrincipalMatrixInvertible N))
        (((weightTwoPrincipalMatrix N).toLinearEquiv'
          (weightTwoPrincipalMatrixInvertible N)).symm (fun i ↦ (c i : ℂ))) = _
  rw [LinearEquiv.apply_symm_apply]
  change (fun i ↦ (c i : ℂ)) =
    Matrix.mulVec (weightTwoPrincipalMatrix N) (fun r ↦ (p r : ℂ))
  have hM : (Int.castRingHom ℂ).mapMatrix M = weightTwoPrincipalMatrix N := by
    ext i r
    exact weightTwoPrincipalMatrixInt_cast N i r
  funext i
  rw [← hp]
  calc
    ((Matrix.mulVec M p i : ℤ) : ℂ) =
        Matrix.mulVec ((Int.castRingHom ℂ).mapMatrix M)
          ((Int.castRingHom ℂ) ∘ p) i :=
      (Int.castRingHom ℂ).map_mulVec M p i
    _ = Matrix.mulVec (weightTwoPrincipalMatrix N) (fun r ↦ (p r : ℂ)) i := by
      rw [hM]
      congr 1

/-- For integral principal data, every Laurent coefficient of the constructed actual weak form
is an integer. -/
theorem exists_laurentQExpansion_weightTwoPrincipalForm_coeff_eq_intCast
    (N : ℕ) (c : Fin N → ℤ) (n : ℤ) :
    ∃ m : ℤ, (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoPrincipalForm N fun i ↦ (c i : ℂ))).coeff n = m := by
  classical
  obtain ⟨p, hp⟩ := exists_weightTwoPrincipalParameters_eq_intCast N c
  choose b hb using fun r : Fin N ↦
    exists_laurentQExpansion_weightTwoBasis_coeff_eq_intCast r n
  refine ⟨∑ r, p r * b r, ?_⟩
  rw [laurentQExpansion_weightTwoPrincipalForm, HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_smul, hp, hb]
  push_cast
  simp [smul_eq_mul]

end TauCeti.ModularForm
