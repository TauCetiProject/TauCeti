/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Fréchet derivative of scalar and vector-valued quotients

This file provides the Fréchet quotient rule (`HasStrictFDerivAt.div`, `HasFDerivWithinAt.div`,
and `HasFDerivAt.div`) for functions taking values in a normed field `𝕜'` over a nontrivially
normed base field `𝕜`.

`HasFDerivAt.inv_smul` differentiates `t ↦ p(t)⁻¹ • P(t)` with a scalar denominator and
a numerator in a normed space. The finite weighted-sum rule
`TauCeti.hasFDerivAt_inv_smul_sum` allows independent weights in the two sums.
-/

public section

namespace TauCeti

variable {𝕜 E 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] {f g : E → 𝕜'} {f' g' : E →L[𝕜] 𝕜'} {s : Set E} {x : E}

private theorem div_fderiv_eq (hq : g x ≠ 0) :
    f x • ((-ContinuousLinearMap.mulLeftRight 𝕜 𝕜' (g x)⁻¹ (g x)⁻¹).comp g') +
      (g x)⁻¹ • f' = (g x)⁻¹ • (f' - (f x / g x) • g') := by
  ext v
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, sub_apply, smul_eq_mul]
  field_simp
  ring

/-- Fréchet quotient rule for `HasStrictFDerivAt`: if `f` and `g` have strict Fréchet derivatives
`f'` and `g'` at `x` and `g x ≠ 0`, then `f / g` has strict Fréchet derivative
`(g x)⁻¹ • (f' - (f x / g x) • g')` at `x`. -/
@[to_fun]
theorem _root_.HasStrictFDerivAt.div (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x)
    (hq : g x ≠ 0) :
    HasStrictFDerivAt (f / g) ((g x)⁻¹ • (f' - (f x / g x) • g')) x := by
  rw [div_eq_mul_inv]
  have hmul := hf.mul ((hasStrictFDerivAt_inv' hq).comp x hg)
  exact hmul.congr_fderiv (div_fderiv_eq hq)

/-- Fréchet quotient rule for `HasFDerivWithinAt`: if `f` and `g` have Fréchet derivatives `f'`
and `g'` within `s` at `x` and `g x ≠ 0`, then `f / g` has Fréchet derivative
`(g x)⁻¹ • (f' - (f x / g x) • g')` within `s` at `x`. -/
@[to_fun]
theorem _root_.HasFDerivWithinAt.div (hf : HasFDerivWithinAt f f' s x)
    (hg : HasFDerivWithinAt g g' s x) (hq : g x ≠ 0) :
    HasFDerivWithinAt (f / g) ((g x)⁻¹ • (f' - (f x / g x) • g')) s x := by
  rw [div_eq_mul_inv]
  have hmul := hf.mul ((hasFDerivAt_inv' hq).comp_hasFDerivWithinAt x hg)
  exact hmul.congr_fderiv (div_fderiv_eq hq)

/-- Fréchet quotient rule for `HasFDerivAt`: if `f` and `g` have Fréchet derivatives `f'` and `g'`
at `x` and `g x ≠ 0`, then `f / g` has Fréchet derivative
`(g x)⁻¹ • (f' - (f x / g x) • g')` at `x`. -/
@[to_fun]
theorem _root_.HasFDerivAt.div (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hq : g x ≠ 0) :
    HasFDerivAt (f / g) ((g x)⁻¹ • (f' - (f x / g x) • g')) x := by
  rw [← hasFDerivWithinAt_univ] at hf hg ⊢
  exact hf.div hg hq

open ContinuousLinearMap in
/-- Derivative of a vector-valued map scaled by the reciprocal of a scalar function
at a point where the scalar is nonzero. -/
theorem _root_.HasFDerivAt.inv_smul {𝕜' : Type*} [NormedDivisionRing 𝕜']
    [NormedAlgebra 𝕜 𝕜'] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [Module 𝕜' F] [IsBoundedSMul 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    {p : E → 𝕜'} {P : E → F} {dp : E →L[𝕜] 𝕜'} {dP : E →L[𝕜] F}
    (hp : HasFDerivAt p dp x) (hP : HasFDerivAt P dP x) (hu : p x ≠ 0) :
    HasFDerivAt (fun t ↦ (p t)⁻¹ • P t)
      ((p x)⁻¹ • dP + ((-mulLeftRight 𝕜 𝕜' (p x)⁻¹ (p x)⁻¹).comp dp).smulRight (P x)) x :=
  ((hasFDerivAt_inv' hu).comp x hp).fun_smul hP

open ContinuousLinearMap in
/-- Derivative of a weighted sum of vectors scaled by the reciprocal of a nonzero
weighted sum of scalars. The two sets of weights are constant. -/
theorem hasFDerivAt_inv_smul_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {I J : Type*} [Fintype I] [Fintype J] (a : I → 𝕜) (b : J → 𝕜)
    (p_c : I → E → 𝕜)
    (P_c : J → E → F) {s : E}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (∑ k : I, p_c k s * a k) ≠ 0) :
    HasFDerivAt (fun t ↦ (∑ k : I, p_c k t * a k)⁻¹ • (∑ k : J, b k • P_c k t))
      ((∑ k : I, p_c k s * a k)⁻¹ • (∑ k : J, b k • fderiv 𝕜 (P_c k) s) +
        ((toSpanSingleton 𝕜 (-((∑ k : I, p_c k s * a k) ^ 2)⁻¹)).comp
          (∑ k : I, a k • fderiv 𝕜 (p_c k) s)).smulRight (∑ k : J, b k • P_c k s)) s := by
  have hp_f : HasFDerivAt (fun t ↦ ∑ k : I, p_c k t * a k)
      (∑ k : I, a k • fderiv 𝕜 (p_c k) s) s :=
    HasFDerivAt.fun_sum fun k _ ↦ (hp_diff k).hasFDerivAt.mul_const (a k)
  have hP_f : HasFDerivAt (fun t ↦ ∑ k : J, b k • P_c k t)
      (∑ k : J, b k • fderiv 𝕜 (P_c k) s) s :=
    HasFDerivAt.fun_sum fun k _ ↦ (hP_diff k).hasFDerivAt.const_smul (b k)
  refine (hp_f.inv_smul hP_f hp_ne).congr_fderiv ?_
  ext v
  simp only [add_apply, smulRight_apply, ContinuousLinearMap.comp_apply, neg_apply,
    mulLeftRight_apply, toSpanSingleton_apply, smul_eq_mul]
  ring_nf

end TauCeti
