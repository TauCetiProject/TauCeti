/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Fréchet derivative of quotients into a normed field

This file provides the Fréchet quotient rule (`HasStrictFDerivAt.div`, `HasFDerivWithinAt.div`,
and `HasFDerivAt.div`) for functions taking values in a normed field `𝕜'` over a nontrivially
normed base field `𝕜`.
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
/-- Derivative of a finite power sum in a normed algebra divided by a nonzero scalar
power sum, differentiating the coefficients at a fixed parameter `z`. -/
theorem hasFDerivAt_inv_smul_sum {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → 𝔸) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (∑ k : Fin d, p_c k s * z ^ (k : ℕ)) ≠ 0) :
    let p (t : E) : 𝕜 := ∑ k : Fin d, p_c k t * z ^ (k : ℕ)
    let P (t : E) : 𝔸 := ∑ k : Fin m, z ^ (k : ℕ) • P_c k t
    HasFDerivAt (fun t ↦ (p t)⁻¹ • P t)
      ((p s)⁻¹ • (∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s) +
        ((toSpanSingleton 𝕜 (-(p s ^ 2)⁻¹)).comp
          (∑ k : Fin d, z ^ (k : ℕ) • fderiv 𝕜 (p_c k) s)).smulRight (P s)) s := by
  intro p P
  have hp_f : HasFDerivAt p (∑ k : Fin d, z ^ (k : ℕ) • fderiv 𝕜 (p_c k) s) s :=
    HasFDerivAt.fun_sum fun k _ ↦ (hp_diff k).hasFDerivAt.mul_const (z ^ (k : ℕ))
  have hP_f : HasFDerivAt P (∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s) s :=
    HasFDerivAt.fun_sum fun k _ ↦ (hP_diff k).hasFDerivAt.const_smul (z ^ (k : ℕ))
  exact ((hasFDerivAt_inv hp_ne).comp s hp_f).fun_smul hP_f

end TauCeti
