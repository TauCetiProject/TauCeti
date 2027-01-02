/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.Determinantal.SineKernel.Gram
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The sine kernel and the fifth Painlevé equation

Let `R_x` be the resolvent kernel of the sine kernel `K(ξ, η) = sin (ξ - η) / (π (ξ - η))` on the
window `(-x/2, x/2)`, that is, the kernel of `K (1 - K)⁻¹` on `L²(-x/2, x/2)`. This file studies its
values at the endpoints of the window,

`R(x) = R_x(x/2, x/2)` and `r(x) = R_x(-x/2, x/2)`,

and the function `σ(x) = -x R(x)`. They determine the Fredholm determinants of the sine kernel on
intervals, see `TauCeti.Probability.Determinantal.SineKernel.GapProbability`. We prove the theorem
of Jimbo, Miwa, Môri and Sato that `σ` solves the `σ`-form of the fifth Painlevé equation,

`(x σ'')² + 4 (x σ' - σ) (x σ' - σ + σ'²) = 0`,

together with the equation `x² ((x r)'' + x r)² = 4 (x r)² ((x r)² + (x r)'²)` for `r`, the relation
`R' = r²`, and the expansions of `r`, `R` and `σ` at `0`.

The endpoint values are defined here as `(2π)⁻¹ (⟪c, (1 - K_t)⁻¹ c⟫ ± ⟪s, (1 - K_t)⁻¹ s⟫)` with
`t = x / 2`, `c = cos (t ·)` and `s = sin (t ·)` in `L²(-1, 1)`, where `K_t` is the sine kernel
operator `TauCeti.sineKernelGram` of the window rescaled to `(-1, 1)`. This is a closed form of the
resolvent kernel at the endpoints, as `K(tξ, tη) = (2π)⁻¹ ∫_{-1}^1 cos (t u (ξ - η)) du`; that these
are the values of the solution of the resolvent equation is proved in
`TauCeti.Probability.Determinantal.SineKernel.Resolvent`. The closed form makes sense for all real
`x`, and all the equations below hold for all real `x`.

## Proof

Write `C = (1 - K_t)⁻¹ c` and `S = (1 - K_t)⁻¹ s`, and let `y` be multiplication by the variable on
`L²(-1, 1)`. Differentiating in `t`, we have `K_t' = π⁻¹ (c ⊗ c + s ⊗ s)`, `c' = -y s` and
`s' = y c`. As the commutator `y K_t - K_t y` is `π⁻¹ (s ⊗ c - c ⊗ s)`, the derivatives of `C` and
`S` are

`C' = w C - y S`, `S' = y C - w S`, `w = π⁻¹ (⟪c, C⟫ - ⟪s, S⟫)`.

Hence the values `q = C(1)` and `p = S(1)` at the endpoint of the window solve the system
`q' = w q - p`, `p' = q - w p`. The system is closed by the identity `t w = 2 π⁻¹ q p`, which comes
from integrating the derivative of `y ↦ C(y) S(y)` over `(-1, 1)`. In these terms `r = w / 2`,
`x r = 2 π⁻¹ q p` and `-σ' = R + x r² = π⁻¹ (q² + p²)`, and the differential equations for `r` and
`σ` become algebraic identities.

## Main definitions

* `TauCeti.sineResolventDiag`: the value `R(x)` of the resolvent kernel at `(x/2, x/2)`.
* `TauCeti.sineResolventAntidiag`: its value `r(x)` at `(-x/2, x/2)`.
* `TauCeti.sineKernelSigma`: the function `σ(x) = -x R(x)`.

## Main results

* `TauCeti.sineKernelSigma_jimboMiwaMoriSato`: the equation of Jimbo, Miwa, Môri and Sato.
* `TauCeti.sq_mul_deriv_deriv_mul_sineResolventAntidiag_add_sq`: the equation for `r`.
* `TauCeti.hasDerivAt_sineResolventDiag`, `TauCeti.sineResolventDiag_eq_integral`: `R' = r²` and
  `R(x) = π⁻¹ + ∫₀ˣ r(u)² du`.
* `TauCeti.contDiff_sineKernelSigma`: `σ` is smooth on `ℝ`.
* `TauCeti.isBigO_sineKernelSigma_add`: `σ(x) = -x/π - x²/π² - x³/π³ + O(x⁴)` as `x → 0`.

## References

* M. Jimbo, T. Miwa, Y. Môri and M. Sato, *Density matrix of an impenetrable Bose gas and the fifth
  Painlevé transcendent*, Physica D 1 (1980), 80–158.
* C. A. Tracy and H. Widom, *Introduction to random matrices*, in Geometric and Quantum Aspects of
  Integrable Systems, Lecture Notes in Physics 424, Springer, 1993, 103–130.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorem 3.1.2, §3.6 and Lemma 3.6.6.
-/

public noncomputable section

open MeasureTheory Set InnerProductSpace Filter
open scoped Real RealInnerProductSpace Ring Topology Interval

namespace TauCeti

/-- `L²(-1, 1)`. -/
local notation "L2I" => Lp ℝ 2 (Measure.comap (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) volume)

/-! ### The resolvent and its derivative -/

/-- `C_t = (1 - K_t)⁻¹ c_t`. -/
private def cosRes (t : ℝ) : L2I := (1 - sineKernelGram t)⁻¹ʳ (cosLp t)

/-- `S_t = (1 - K_t)⁻¹ s_t`. -/
private def sinRes (t : ℝ) : L2I := (1 - sineKernelGram t)⁻¹ʳ (sinLp t)

/-- `u = π⁻¹ ⟪c_t, C_t⟫`. -/
private def resU (t : ℝ) : ℝ := π⁻¹ * ⟪cosLp t, cosRes t⟫

/-- `v = π⁻¹ ⟪s_t, S_t⟫`. -/
private def resV (t : ℝ) : ℝ := π⁻¹ * ⟪sinLp t, sinRes t⟫

/-- The resolvent equation of `C_t`. -/
private theorem cosRes_sub (t : ℝ) : cosRes t - sineKernelGram t (cosRes t) = cosLp t := by
  simpa only [cosRes, sub_apply, one_apply_eq_self] using
    ContinuousLinearMap.apply_ringInverse_apply (isUnit_one_sub_sineKernelGram t) (cosLp t)

/-- The resolvent equation of `S_t`. -/
private theorem sinRes_sub (t : ℝ) : sinRes t - sineKernelGram t (sinRes t) = sinLp t := by
  simpa only [sinRes, sub_apply, one_apply_eq_self] using
    ContinuousLinearMap.apply_ringInverse_apply (isUnit_one_sub_sineKernelGram t) (sinLp t)

/-- The derivative of the resolvent applied to a differentiable curve. -/
private theorem hasDerivAt_resolvent {f : ℝ → L2I} {f' : L2I} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t ↦ (1 - sineKernelGram t)⁻¹ʳ (f t)) ((1 - sineKernelGram t)⁻¹ʳ f' +
      ((π⁻¹ * ⟪cosLp t, (1 - sineKernelGram t)⁻¹ʳ (f t)⟫) • cosRes t +
        (π⁻¹ * ⟪sinLp t, (1 - sineKernelGram t)⁻¹ʳ (f t)⟫) • sinRes t)) t := by
  have h := ((hasDerivAt_sineKernelGram t).const_sub 1).clm_inverse_apply_of_completeSpace
    (ContinuousLinearMap.isInvertible_iff_isUnit.2 (isUnit_one_sub_sineKernelGram t)) hf
  simp only [← ContinuousLinearMap.ringInverse_eq_inverse] at h
  refine h.congr_deriv ?_
  simp only [neg_apply, smul_apply, add_apply, rankOne_apply, map_neg, map_smul, map_add,
    sub_neg_eq_add, smul_add, smul_smul, cosRes, sinRes]

/-! ### The commutator with multiplication by `x` -/

/-- **The commutator of the sine kernel with multiplication by `x`** has rank two. -/
private theorem mulIdLp_sineKernelGram_sub (t : ℝ) (f : L2I) :
    mulIdLp (sineKernelGram t f) - sineKernelGram t (mulIdLp f) =
      π⁻¹ • (⟪cosLp t, f⟫ • sinLp t - ⟪sinLp t, f⟫ • cosLp t) := by
  have hL (t : ℝ) : HasDerivAt (fun t ↦ mulIdLp (sineKernelGram t f) - sineKernelGram t (mulIdLp f))
      (π⁻¹ • (⟪cosLp t, f⟫ • mulIdLp (cosLp t) + ⟪sinLp t, f⟫ • mulIdLp (sinLp t) -
        (⟪cosLp t, mulIdLp f⟫ • cosLp t + ⟪sinLp t, mulIdLp f⟫ • sinLp t))) t := by
    refine ((mulIdLp.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_sineKernelGram t).clm_apply (hasDerivAt_const t f))).sub
        ((hasDerivAt_sineKernelGram t).clm_apply (hasDerivAt_const t (mulIdLp f)))).congr_deriv ?_
    simp [smul_sub]
  have hR (t : ℝ) : HasDerivAt
      (fun t ↦ π⁻¹ • (⟪cosLp t, f⟫ • sinLp t - ⟪sinLp t, f⟫ • cosLp t))
      (π⁻¹ • (⟪cosLp t, f⟫ • mulIdLp (cosLp t) + ⟪sinLp t, f⟫ • mulIdLp (sinLp t) -
        (⟪cosLp t, mulIdLp f⟫ • cosLp t + ⟪sinLp t, mulIdLp f⟫ • sinLp t))) t := by
    refine ((((hasDerivAt_cosLp t).inner ℝ (hasDerivAt_const t f)).smul (hasDerivAt_sinLp t)).sub
      (((hasDerivAt_sinLp t).inner ℝ (hasDerivAt_const t f)).smul
        (hasDerivAt_cosLp t))).fun_const_smul _ |>.congr_deriv ?_
    simp only [inner_zero_right, zero_add, inner_neg_left, inner_mulIdLp_left]
    module
  have h := is_const_of_deriv_eq_zero (fun t ↦ ((hL t).sub (hR t)).differentiableAt)
    (fun t ↦ by rw [((hL t).sub (hR t)).deriv, sub_self]) t 0
  simpa [sub_eq_zero] using h

private theorem inner_sinLp_cosRes (t u : ℝ) : ⟪sinLp u, cosRes t⟫ = 0 :=
  inner_sinLp_ringInverse_cosLp t u t

private theorem inner_cosLp_sinRes (t u : ℝ) : ⟪cosLp u, sinRes t⟫ = 0 :=
  inner_cosLp_ringInverse_sinLp t u t

/-- The commutator of the resolvent `(1 - K_t)⁻¹` with multiplication by `x`. -/
private theorem resolvent_mulIdLp (t : ℝ) (f : L2I) : (1 - sineKernelGram t)⁻¹ʳ (mulIdLp f) =
    mulIdLp ((1 - sineKernelGram t)⁻¹ʳ f) -
      π⁻¹ • (⟪cosLp t, (1 - sineKernelGram t)⁻¹ʳ f⟫ • sinRes t -
        ⟪sinLp t, (1 - sineKernelGram t)⁻¹ʳ f⟫ • cosRes t) := by
  have h := mulIdLp_sineKernelGram_sub t ((1 - sineKernelGram t)⁻¹ʳ f)
  have h1 := congr(mulIdLp $(ContinuousLinearMap.apply_ringInverse_apply
    (isUnit_one_sub_sineKernelGram t) f))
  rw [sub_apply, one_apply_eq_self, map_sub] at h1
  refine (congrArg _ ?_).trans
    (ContinuousLinearMap.ringInverse_apply_apply (isUnit_one_sub_sineKernelGram t) _)
  rw [← h1, sub_apply, one_apply_eq_self, map_sub, map_smul, map_sub, map_smul, map_smul,
    ← sub_eq_zero]
  nth_rw 1 [sub_eq_iff_eq_add.1 h]
  rw [← sinRes_sub t, ← cosRes_sub t]
  module

private theorem resolvent_mulIdLp_cosLp (t : ℝ) : (1 - sineKernelGram t)⁻¹ʳ (mulIdLp (cosLp t)) =
    mulIdLp (cosRes t) - resU t • sinRes t := by
  rw [resolvent_mulIdLp, ← cosRes, inner_sinLp_cosRes, zero_smul, sub_zero, smul_smul, resU]

private theorem resolvent_mulIdLp_sinLp (t : ℝ) : (1 - sineKernelGram t)⁻¹ʳ (mulIdLp (sinLp t)) =
    mulIdLp (sinRes t) + resV t • cosRes t := by
  rw [resolvent_mulIdLp, ← sinRes, inner_cosLp_sinRes, zero_smul, zero_sub, smul_neg,
    sub_neg_eq_add, smul_smul, resV]

/-! ### The differential system -/

private theorem hasDerivAt_cosRes (t : ℝ) :
    HasDerivAt cosRes ((resU t - resV t) • cosRes t - mulIdLp (sinRes t)) t := by
  refine (hasDerivAt_resolvent (hasDerivAt_cosLp t)).congr_deriv ?_
  rw [map_neg, resolvent_mulIdLp_sinLp, ← cosRes, inner_sinLp_cosRes, ← resU]
  module

private theorem hasDerivAt_sinRes (t : ℝ) :
    HasDerivAt sinRes (mulIdLp (cosRes t) - (resU t - resV t) • sinRes t) t := by
  refine (hasDerivAt_resolvent (hasDerivAt_sinLp t)).congr_deriv ?_
  rw [resolvent_mulIdLp_cosLp, ← sinRes, inner_cosLp_sinRes, ← resV]
  module

/-- `π⁻¹ (⟪x s, C⟫ + ⟪x c, S⟫)`. -/
private def resZ (t : ℝ) : ℝ :=
  π⁻¹ * (⟪mulIdLp (sinLp t), cosRes t⟫ + ⟪mulIdLp (cosLp t), sinRes t⟫)

private theorem hasDerivAt_resU (t : ℝ) :
    HasDerivAt resU ((resU t - resV t) * resU t - resZ t) t := by
  refine (((hasDerivAt_cosLp t).inner ℝ (hasDerivAt_cosRes t)).const_mul π⁻¹).congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_right, inner_neg_left, ← inner_mulIdLp_left, resU, resZ]
  ring

private theorem hasDerivAt_resV (t : ℝ) :
    HasDerivAt resV (resZ t - (resU t - resV t) * resV t) t := by
  refine (((hasDerivAt_sinLp t).inner ℝ (hasDerivAt_sinRes t)).const_mul π⁻¹).congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_right, ← inner_mulIdLp_left, resV, resZ]
  ring

/-! ### The boundary values of `C_t` and `S_t` -/

/-- The function `k_t(y) = sin (t (1 - y)) / (π (1 - y))` in `L²(-1, 1)`. -/
private def edgeLp (t : ℝ) : L2I :=
  π⁻¹ • ∫ τ in 0..t, (Real.cos τ • cosLp τ + Real.sin τ • sinLp τ)

private theorem hasDerivAt_edgeLp (t : ℝ) :
    HasDerivAt edgeLp (π⁻¹ • (Real.cos t • cosLp t + Real.sin t • sinLp t)) t := by
  exact ((Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt).fun_const_smul _

/-- `x k_t = k_t - sin (t (1 - x)) / π`. -/
private theorem mulIdLp_edgeLp (t : ℝ) : mulIdLp (edgeLp t) =
    edgeLp t - π⁻¹ • (Real.sin t • cosLp t - Real.cos t • sinLp t) := by
  have hL (t : ℝ) := (mulIdLp.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_edgeLp t)).sub
    ((hasDerivAt_edgeLp t).sub ((((Real.hasDerivAt_sin t).smul (hasDerivAt_cosLp t)).sub
      ((Real.hasDerivAt_cos t).smul (hasDerivAt_sinLp t))).fun_const_smul π⁻¹))
  have h := is_const_of_deriv_eq_zero (fun t ↦ (hL t).differentiableAt) (fun t ↦ by
    rw [(hL t).deriv]
    simp only [map_smul, map_add]
    module) t 0
  simpa [sub_eq_zero, edgeLp] using h

/-- `q`, the value at `1` of the continuous representative `cosRep t` of `C_t` (`cosRep_one`). -/
private def edgeQ (t : ℝ) : ℝ := Real.cos t + ⟪edgeLp t, cosRes t⟫

/-- `p`, the value at `1` of the continuous representative `sinRep t` of `S_t` (`sinRep_one`). -/
private def edgeP (t : ℝ) : ℝ := Real.sin t + ⟪edgeLp t, sinRes t⟫

private theorem hasDerivAt_edgeQ (t : ℝ) :
    HasDerivAt edgeQ ((resU t - resV t) * edgeQ t - edgeP t) t := by
  refine ((Real.hasDerivAt_cos t).add
    ((hasDerivAt_edgeLp t).inner ℝ (hasDerivAt_cosRes t))).congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_right, ← inner_mulIdLp_left, mulIdLp_edgeLp]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_sinLp_cosRes,
    inner_cosLp_sinRes, edgeQ, edgeP, resU, resV]
  ring

private theorem hasDerivAt_edgeP (t : ℝ) :
    HasDerivAt edgeP (edgeQ t - (resU t - resV t) * edgeP t) t := by
  refine ((Real.hasDerivAt_sin t).add
    ((hasDerivAt_edgeLp t).inner ℝ (hasDerivAt_sinRes t))).congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_right, ← inner_mulIdLp_left, mulIdLp_edgeLp]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_sinLp_cosRes,
    inner_cosLp_sinRes, edgeQ, edgeP, resU, resV]
  ring

/-! ### The product of the boundary values -/

/-- The function `x ↦ e (t x) + π⁻¹ ∫₀ᵗ e (τ x) θ(τ) dτ` on `ℝ`, for a profile `e` and a weight `θ`.
For `e = cos` and `θ(τ) = ⟪c_τ, C⟫` it is the continuous representative of `c_t + K_t C`. -/
private def profileRep (e θ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  e (t * x) + π⁻¹ * ∫ τ in 0..t, e (τ * x) * θ τ

/-- The continuous representative of `C_t = c_t + K_t C_t`, as a function on `ℝ`. -/
private def cosRep (t : ℝ) : ℝ → ℝ := profileRep Real.cos (fun τ ↦ ⟪cosLp τ, cosRes t⟫) t

/-- The continuous representative of `S_t = s_t + K_t S_t`, as a function on `ℝ`. -/
private def sinRep (t : ℝ) : ℝ → ℝ := profileRep Real.sin (fun τ ↦ ⟪sinLp τ, sinRes t⟫) t

section ProfileRep

variable {e e' θ : ℝ → ℝ}

private theorem hasDerivAt_profileRep (he : ∀ x, HasDerivAt e (e' x) x) (he' : Continuous e')
    (hθ : Continuous θ) (t x : ℝ) : HasDerivAt (profileRep e θ t)
      (t * e' (t * x) + π⁻¹ * ∫ τ in 0..t, e' (τ * x) * (τ * θ τ)) x := by
  have hec : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have hd (τ x : ℝ) : HasDerivAt (fun x ↦ e (τ * x)) (τ * e' (τ * x)) x := by
    simpa [Function.comp_def, mul_comm] using (he (τ * x)).comp x ((hasDerivAt_id x).const_mul τ)
  have h := intervalIntegral.hasDerivAt_integral_of_continuousOn_deriv (μ := volume) (a := 0)
    (b := t) (x₀ := x) (f := fun x τ ↦ e (τ * x) * θ τ)
    (f' := fun x τ ↦ e' (τ * x) * (τ * θ τ)) univ_mem
    (Continuous.continuousOn (by unfold Function.uncurry; fun_prop))
    (fun τ _ x _ ↦ ((hd τ x).mul_const _).congr_deriv (by ring))
    (Continuous.continuousOn (by unfold Function.uncurry; fun_prop))
  exact (hd t x).add (h.const_mul π⁻¹)

/-- Fubini's theorem, in the form in which it is used below. -/
private theorem integral_mul_add_integral {F A : ℝ → ℝ} (hF : Continuous F)
    (hA : Continuous A) (he : Continuous e) (hθ : Continuous θ) (t : ℝ) :
    ∫ x in (-1 : ℝ)..1, F x * (A x + π⁻¹ * ∫ τ in 0..t, e (τ * x) * θ τ) =
      (∫ x in (-1 : ℝ)..1, F x * A x) +
        π⁻¹ * ∫ τ in 0..t, θ τ * ∫ x in (-1 : ℝ)..1, F x * e (τ * x) := by
  have hswap : ∫ x in (-1 : ℝ)..1, F x * ∫ τ in 0..t, e (τ * x) * θ τ =
      ∫ τ in 0..t, θ τ * ∫ x in (-1 : ℝ)..1, F x * e (τ * x) := by
    simp only [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral_intervalIntegral_swap]
    · simp only [mul_comm, mul_left_comm]
    · exact ((Continuous.continuousOn (by unfold Function.uncurry; fun_prop)).integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [← hswap, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1 with x
  ring

/-- If `eL` is the curve in `L²(-1, 1)` with profile `e` and `f` satisfies the equation
`f = eL t + π⁻¹ ∫₀ᵗ ⟪eL τ, f⟫ eL τ dτ`, tested against `eL u`, then `profileRep` with the weight
`⟪eL τ, f⟫` represents `f`. -/
private theorem integral_profileRep_mul {eL : ℝ → L2I} {f : L2I} (he : Continuous e)
    (heL : Continuous eL)
    (hinner : ∀ t u, ⟪eL t, eL u⟫ = ∫ x in (-1 : ℝ)..1, e (t * x) * e (u * x)) {t u : ℝ}
    (hf : ⟪eL u, f⟫ = ⟪eL u, eL t⟫ + π⁻¹ * ∫ τ in 0..t, ⟪eL τ, eL u⟫ * ⟪eL τ, f⟫) :
    ∫ x in (-1 : ℝ)..1, profileRep e (fun τ ↦ ⟪eL τ, f⟫) t x * e (u * x) = ⟪eL u, f⟫ := by
  have h := integral_mul_add_integral (F := fun x ↦ e (u * x)) (A := fun x ↦ e (t * x)) (e := e)
    (θ := fun τ ↦ ⟪eL τ, f⟫) (by fun_prop) (by fun_prop) he (by fun_prop) t
  simp only [profileRep, mul_comm _ (e (u * _))]
  rw [h, hf]
  simp only [← hinner, real_inner_comm, mul_comm]

end ProfileRep

private theorem hasDerivAt_cosRep (t x : ℝ) : HasDerivAt (cosRep t)
    (t * -Real.sin (t * x) + π⁻¹ * ∫ τ in 0..t, -Real.sin (τ * x) * (τ * ⟪cosLp τ, cosRes t⟫)) x :=
  hasDerivAt_profileRep Real.hasDerivAt_cos (by fun_prop) (by fun_prop) t x

private theorem hasDerivAt_sinRep (t x : ℝ) : HasDerivAt (sinRep t)
    (t * Real.cos (t * x) + π⁻¹ * ∫ τ in 0..t, Real.cos (τ * x) * (τ * ⟪sinLp τ, sinRes t⟫)) x :=
  hasDerivAt_profileRep Real.hasDerivAt_sin (by fun_prop) (by fun_prop) t x

private theorem continuous_cosRep (t : ℝ) : Continuous (cosRep t) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_cosRep t x).continuousAt

private theorem continuous_sinRep (t : ℝ) : Continuous (sinRep t) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_sinRep t x).continuousAt

/-- `cosRep t` represents `C_t`. -/
private theorem integral_cosRep_mul_cos (t u : ℝ) :
    ∫ x in (-1 : ℝ)..1, cosRep t x * Real.cos (u * x) = ⟪cosLp u, cosRes t⟫ := by
  refine integral_profileRep_mul Real.continuous_cos continuous_cosLp inner_cosLp_cosLp ?_
  conv_lhs => rw [← sub_add_cancel (cosRes t) (sineKernelGram t (cosRes t)), cosRes_sub]
  simp [inner_add_right, inner_sineKernelGram]

/-- `sinRep t` represents `S_t`. -/
private theorem integral_sinRep_mul_sin (t u : ℝ) :
    ∫ x in (-1 : ℝ)..1, sinRep t x * Real.sin (u * x) = ⟪sinLp u, sinRes t⟫ := by
  refine integral_profileRep_mul Real.continuous_sin continuous_sinLp inner_sinLp_sinLp ?_
  conv_lhs => rw [← sub_add_cancel (sinRes t) (sineKernelGram t (sinRes t)), sinRes_sub]
  simp [inner_add_right, inner_sineKernelGram]

private theorem inner_edgeLp (t : ℝ) (f : L2I) : ⟪edgeLp t, f⟫ =
    π⁻¹ * ∫ τ in 0..t, (Real.cos τ * ⟪cosLp τ, f⟫ + Real.sin τ * ⟪sinLp τ, f⟫) := by
  rw [edgeLp, real_inner_smul_left, real_inner_comm, ← innerSL_apply_apply ℝ,
    ← (innerSL ℝ f).intervalIntegral_comp_comm (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [innerSL_apply_apply, inner_add_right, real_inner_smul_right, real_inner_comm]

private theorem cosRep_one (t : ℝ) : cosRep t 1 = edgeQ t := by
  simp [cosRep, profileRep, edgeQ, inner_edgeLp, inner_sinLp_cosRes]

private theorem sinRep_one (t : ℝ) : sinRep t 1 = edgeP t := by
  simp [sinRep, profileRep, edgeP, inner_edgeLp, inner_cosLp_sinRes]

/-- **The closing identity**, from integrating the derivative of `cosRep t * sinRep t` over
`(-1, 1)`. -/
private theorem mul_resU_sub_resV (t : ℝ) :
    t * (resU t - resV t) = 2 * π⁻¹ * (edgeQ t * edgeP t) := by
  have hcR := continuous_cosRep t
  have hsR := continuous_sinRep t
  have hcos : cosRep t (-1) = cosRep t 1 := by simp [cosRep, profileRep]
  have hsin : sinRep t (-1) = -sinRep t 1 := by
    simp only [sinRep, profileRep, mul_neg, mul_one, Real.sin_neg, neg_mul,
      intervalIntegral.integral_neg]
    ring
  have hθ : Continuous fun τ ↦ τ * ⟪cosLp τ, cosRes t⟫ := by fun_prop
  have hθ' : Continuous fun τ ↦ τ * ⟪sinLp τ, sinRes t⟫ := by fun_prop
  have h1 := integral_mul_add_integral hsR (A := fun x ↦ t * -Real.sin (t * x)) (by fun_prop)
    (e := fun x ↦ -Real.sin x) (by fun_prop) hθ t
  have h2 := integral_mul_add_integral hcR (A := fun x ↦ t * Real.cos (t * x)) (by fun_prop)
    Real.continuous_cos hθ' t
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun x _ ↦ ((hasDerivAt_cosRep t x).mul (hasDerivAt_sinRep t x)).congr_deriv
      (congrArg₂ _ (mul_comm _ _) rfl)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h1, h2] at h3
  simp only [mul_neg, mul_left_comm _ t, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, integral_sinRep_mul_sin, integral_cosRep_mul_cos,
    Pi.mul_apply, hcos, hsin, cosRep_one, sinRep_one] at h3
  have h4 : ∫ τ in 0..t, τ * ⟪cosLp τ, cosRes t⟫ * ⟪sinLp τ, sinRes t⟫ =
      ∫ τ in 0..t, τ * ⟪sinLp τ, sinRes t⟫ * ⟪cosLp τ, cosRes t⟫ := by
    congr 1 with τ
    ring
  rw [h4] at h3
  rw [resU, resV]
  linear_combination π⁻¹ * h3

/-! ### The resolvent kernel at the endpoints of the window -/

/-- The value `R(x) = R_x(x/2, x/2)` at the endpoint of the window of the resolvent kernel `R_x` of
the sine kernel `sin (ξ - η) / (π (ξ - η))` on `L²(-x/2, x/2)`. It is given in closed form, as
`(2π)⁻¹ (⟪c, (1 - K)⁻¹ c⟫ + ⟪s, (1 - K)⁻¹ s⟫)` with `K = sineKernelGram (x / 2)`,
`c = cosLp (x / 2)` and `s = sinLp (x / 2)`; see `TauCeti.eq_sineResolventDiag_of_sub_integral_eq`
for the characterization by the resolvent equation. -/
def sineResolventDiag (x : ℝ) : ℝ :=
  (2 * π)⁻¹ * (⟪cosLp (x / 2), (1 - sineKernelGram (x / 2))⁻¹ʳ (cosLp (x / 2))⟫ +
    ⟪sinLp (x / 2), (1 - sineKernelGram (x / 2))⁻¹ʳ (sinLp (x / 2))⟫)

/-- The value `r(x) = R_x(-x/2, x/2)` at the two endpoints of the window of the resolvent kernel
`R_x` of the sine kernel `sin (ξ - η) / (π (ξ - η))` on `L²(-x/2, x/2)`. It is given in closed form,
as `(2π)⁻¹ (⟪c, (1 - K)⁻¹ c⟫ - ⟪s, (1 - K)⁻¹ s⟫)` with `K = sineKernelGram (x / 2)`,
`c = cosLp (x / 2)` and `s = sinLp (x / 2)`; see
`TauCeti.eq_sineResolventAntidiag_of_sub_integral_eq` for the characterization by the resolvent
equation. -/
def sineResolventAntidiag (x : ℝ) : ℝ :=
  (2 * π)⁻¹ * (⟪cosLp (x / 2), (1 - sineKernelGram (x / 2))⁻¹ʳ (cosLp (x / 2))⟫ -
    ⟪sinLp (x / 2), (1 - sineKernelGram (x / 2))⁻¹ʳ (sinLp (x / 2))⟫)

/-- The function `σ(x) = -x R(x)` of Jimbo, Miwa, Môri and Sato, for the sine kernel
`sin (ξ - η) / (π (ξ - η))`. It is `x` times the logarithmic derivative of the Fredholm determinant
of the kernel on `L²(-x/2, x/2)`, see
`TauCeti.fredholmDet_sineKernel_Ioo_eq_exp_integral_sineKernelSigma_div`. -/
def sineKernelSigma (x : ℝ) : ℝ := -(x * sineResolventDiag x)

theorem sineResolventDiag_def (x : ℝ) : sineResolventDiag x =
    (2 * π)⁻¹ * (⟪cosLp (x / 2), (1 - sineKernelGram (x / 2))⁻¹ʳ (cosLp (x / 2))⟫ +
      ⟪sinLp (x / 2), (1 - sineKernelGram (x / 2))⁻¹ʳ (sinLp (x / 2))⟫) := (rfl)

theorem sineResolventAntidiag_def (x : ℝ) : sineResolventAntidiag x =
    (2 * π)⁻¹ * (⟪cosLp (x / 2), (1 - sineKernelGram (x / 2))⁻¹ʳ (cosLp (x / 2))⟫ -
      ⟪sinLp (x / 2), (1 - sineKernelGram (x / 2))⁻¹ʳ (sinLp (x / 2))⟫) := (rfl)

theorem sineKernelSigma_def (x : ℝ) : sineKernelSigma x = -(x * sineResolventDiag x) := (rfl)

/-! ### Smoothness -/

private theorem contDiff_inner_resolvent {n : ℕ∞} {f : ℝ → L2I} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun x ↦ ⟪f (x / 2), (1 - sineKernelGram (x / 2))⁻¹ʳ (f (x / 2))⟫ :=
  (hf.inner ℝ (contDiff_ringInverse_one_sub_sineKernelGram.clm_apply hf)).comp
    (contDiff_id.div_const 2)

/-- The diagonal resolvent `R` is smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_sineResolventDiag {n : ℕ∞} : ContDiff ℝ n sineResolventDiag :=
  contDiff_const.mul
    ((contDiff_inner_resolvent contDiff_cosLp).add (contDiff_inner_resolvent contDiff_sinLp))

/-- The off-diagonal resolvent `r` is smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_sineResolventAntidiag {n : ℕ∞} : ContDiff ℝ n sineResolventAntidiag :=
  contDiff_const.mul
    ((contDiff_inner_resolvent contDiff_cosLp).sub (contDiff_inner_resolvent contDiff_sinLp))

/-- The function `σ` is smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_sineKernelSigma {n : ℕ∞} : ContDiff ℝ n sineKernelSigma :=
  (contDiff_id.mul contDiff_sineResolventDiag).neg

@[fun_prop]
theorem continuous_sineResolventDiag : Continuous sineResolventDiag :=
  (contDiff_sineResolventDiag (n := 0)).continuous

@[fun_prop]
theorem continuous_sineResolventAntidiag : Continuous sineResolventAntidiag :=
  (contDiff_sineResolventAntidiag (n := 0)).continuous

@[fun_prop]
theorem continuous_sineKernelSigma : Continuous sineKernelSigma :=
  (contDiff_sineKernelSigma (n := 0)).continuous

/-! ### The resolvent kernel in terms of the boundary values -/

private theorem sineResolventDiag_eq (x : ℝ) :
    sineResolventDiag x = (resU (x / 2) + resV (x / 2)) / 2 := by
  rw [sineResolventDiag, resU, resV, cosRes, sinRes, mul_inv]
  ring

private theorem sineResolventAntidiag_eq (x : ℝ) :
    sineResolventAntidiag x = (resU (x / 2) - resV (x / 2)) / 2 := by
  rw [sineResolventAntidiag, resU, resV, cosRes, sinRes, mul_inv]
  ring

private theorem resU_zero : resU 0 = 2 * π⁻¹ := by
  have h : ⟪cosLp 0, cosLp 0⟫ = 2 := by
    rw [inner_cosLp_cosLp]
    norm_num
  rw [resU, cosRes, sineKernelGram_zero, sub_zero, Ring.inverse_one, one_apply_eq_self, h, mul_comm]

private theorem resV_zero : resV 0 = 0 := by simp [resV]

private theorem resZ_zero : resZ 0 = 0 := by simp [resZ, sinRes]

private theorem edgeQ_zero : edgeQ 0 = 1 := by simp [edgeQ, edgeLp]

private theorem edgeP_zero : edgeP 0 = 0 := by simp [edgeP, edgeLp]

/-- At `x = 0` the resolvent kernel is the sine kernel itself, whose value on the diagonal is
`π⁻¹`. -/
@[simp]
theorem sineResolventDiag_zero : sineResolventDiag 0 = π⁻¹ := by
  rw [sineResolventDiag_eq, zero_div, resU_zero, resV_zero]
  ring

/-- At `x = 0` the resolvent kernel is the sine kernel itself, whose value on the diagonal is
`π⁻¹`. -/
@[simp]
theorem sineResolventAntidiag_zero : sineResolventAntidiag 0 = π⁻¹ := by
  rw [sineResolventAntidiag_eq, zero_div, resU_zero, resV_zero]
  ring

@[simp]
theorem sineKernelSigma_zero : sineKernelSigma 0 = 0 := by simp [sineKernelSigma]

private theorem hasDerivAt_comp_half {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' (x / 2)) :
    HasDerivAt (fun x ↦ f (x / 2)) (f' / 2) x := by
  simpa [Function.comp_def, div_eq_inv_mul] using hf.scomp x ((hasDerivAt_id x).div_const 2)

/-- **The derivative of the diagonal resolvent**: `R' = r²`. -/
theorem hasDerivAt_sineResolventDiag (x : ℝ) :
    HasDerivAt sineResolventDiag (sineResolventAntidiag x ^ 2) x := by
  rw [funext sineResolventDiag_eq, sineResolventAntidiag_eq]
  refine (((hasDerivAt_comp_half (hasDerivAt_resU (x / 2))).add
    (hasDerivAt_comp_half (hasDerivAt_resV (x / 2)))).div_const 2).congr_deriv ?_
  ring

private theorem hasDerivAt_sineResolventAntidiag_zero :
    HasDerivAt sineResolventAntidiag (π⁻¹ ^ 2) 0 := by
  rw [funext sineResolventAntidiag_eq]
  refine (((hasDerivAt_comp_half (hasDerivAt_resU (0 / 2))).sub
    (hasDerivAt_comp_half (hasDerivAt_resV (0 / 2)))).div_const 2).congr_deriv ?_
  rw [zero_div, resU_zero, resV_zero, resZ_zero]
  ring

/-- `x r = 2 π⁻¹ q p`. -/
private theorem mul_sineResolventAntidiag (x : ℝ) : x * sineResolventAntidiag x =
    2 * π⁻¹ * (edgeQ (x / 2) * edgeP (x / 2)) := by
  rw [← mul_resU_sub_resV, sineResolventAntidiag_eq]
  ring

/-- `(x r)' = π⁻¹ (q² - p²)`. -/
private theorem hasDerivAt_mul_sineResolventAntidiag (x : ℝ) :
    HasDerivAt (fun x ↦ x * sineResolventAntidiag x)
      (π⁻¹ * (edgeQ (x / 2) ^ 2 - edgeP (x / 2) ^ 2)) x := by
  rw [funext mul_sineResolventAntidiag]
  refine ((hasDerivAt_comp_half (hasDerivAt_edgeQ (x / 2))).mul
    (hasDerivAt_comp_half (hasDerivAt_edgeP (x / 2)))).const_mul _ |>.congr_deriv ?_
  ring

private theorem hasDerivAt_edgeQ_sq_add_edgeP_sq (x : ℝ) :
    HasDerivAt (fun x ↦ π⁻¹ * (edgeQ (x / 2) ^ 2 + edgeP (x / 2) ^ 2))
      (2 * sineResolventAntidiag x *
        (π⁻¹ * (edgeQ (x / 2) ^ 2 - edgeP (x / 2) ^ 2))) x := by
  refine (((hasDerivAt_comp_half (hasDerivAt_edgeQ (x / 2))).fun_pow 2).add
    ((hasDerivAt_comp_half (hasDerivAt_edgeP (x / 2))).fun_pow 2)).const_mul _ |>.congr_deriv ?_
  rw [sineResolventAntidiag_eq]
  ring

/-- `R + x r² = π⁻¹ (q² + p²)`, as both sides have the same derivative and the same value at `0`. -/
private theorem sineResolventDiag_add (x : ℝ) :
    sineResolventDiag x + x * sineResolventAntidiag x ^ 2 =
      π⁻¹ * (edgeQ (x / 2) ^ 2 + edgeP (x / 2) ^ 2) := by
  have hL (x : ℝ) : HasDerivAt (fun x ↦ sineResolventDiag x + x * sineResolventAntidiag x ^ 2 -
      π⁻¹ * (edgeQ (x / 2) ^ 2 + edgeP (x / 2) ^ 2)) 0 x := by
    have hr := ((contDiff_sineResolventAntidiag (n := 1)).differentiable one_ne_zero x).hasDerivAt
    have h := (((hasDerivAt_id' x).mul hr).unique (hasDerivAt_mul_sineResolventAntidiag x)).symm
    refine (((hasDerivAt_sineResolventDiag x).add ((hasDerivAt_id' x).mul (hr.fun_pow 2))).sub
      (hasDerivAt_edgeQ_sq_add_edgeP_sq x)).congr_deriv ?_
    rw [h]
    ring
  have h := is_const_of_deriv_eq_zero (fun x ↦ (hL x).differentiableAt) (fun x ↦ (hL x).deriv) x 0
  simpa [sub_eq_zero, edgeQ_zero, edgeP_zero] using h

/-! ### The differential equations -/

/-- **The second-order equation of the off-diagonal resolvent**:
`(x r)'' + x r = 2 r (R + x r²)`. -/
theorem hasDerivAt_deriv_mul_sineResolventAntidiag (x : ℝ) :
    HasDerivAt (deriv fun x ↦ x * sineResolventAntidiag x)
      (2 * sineResolventAntidiag x * (sineResolventDiag x + x * sineResolventAntidiag x ^ 2) -
        x * sineResolventAntidiag x) x := by
  rw [funext fun x ↦ (hasDerivAt_mul_sineResolventAntidiag x).deriv]
  refine (((hasDerivAt_comp_half (hasDerivAt_edgeQ (x / 2))).fun_pow 2).sub
    ((hasDerivAt_comp_half (hasDerivAt_edgeP (x / 2))).fun_pow 2)).const_mul _ |>.congr_deriv ?_
  rw [mul_sineResolventAntidiag, sineResolventDiag_add, sineResolventAntidiag_eq]
  ring

/-- The first integral `(x r)² + (x r)'² = (R + x r²)²` of the second-order equation. -/
theorem mul_sineResolventAntidiag_sq_add_deriv_sq (x : ℝ) :
    (x * sineResolventAntidiag x) ^ 2 + deriv (fun x ↦ x * sineResolventAntidiag x) x ^ 2 =
      (sineResolventDiag x + x * sineResolventAntidiag x ^ 2) ^ 2 := by
  rw [(hasDerivAt_mul_sineResolventAntidiag x).deriv, sineResolventDiag_add,
    mul_sineResolventAntidiag]
  ring

/-- **The differential equation of the off-diagonal resolvent** (Anderson–Guionnet–Zeitouni,
(3.6.36)): `x² ((x r)'' + x r)² = 4 (x r)² ((x r)² + (x r)'²)`. -/
theorem sq_mul_deriv_deriv_mul_sineResolventAntidiag_add_sq (x : ℝ) :
    x ^ 2 * (deriv (deriv fun x ↦ x * sineResolventAntidiag x) x +
        x * sineResolventAntidiag x) ^ 2 =
      4 * (x * sineResolventAntidiag x) ^ 2 * ((x * sineResolventAntidiag x) ^ 2 +
        deriv (fun x ↦ x * sineResolventAntidiag x) x ^ 2) := by
  rw [(hasDerivAt_deriv_mul_sineResolventAntidiag x).deriv,
    mul_sineResolventAntidiag_sq_add_deriv_sq]
  ring

/-- The derivative of `σ` is `-(R + x r²)`. -/
theorem hasDerivAt_sineKernelSigma (x : ℝ) : HasDerivAt sineKernelSigma
    (-(sineResolventDiag x + x * sineResolventAntidiag x ^ 2)) x :=
  ((hasDerivAt_id' x).mul (hasDerivAt_sineResolventDiag x)).neg.congr_deriv (by ring)

/-- `x σ' - σ = -(x r)²`, that is `(σ / x)' = -r²`. -/
theorem mul_deriv_sineKernelSigma_sub (x : ℝ) :
    x * deriv sineKernelSigma x - sineKernelSigma x = -(x * sineResolventAntidiag x) ^ 2 := by
  rw [(hasDerivAt_sineKernelSigma x).deriv, sineKernelSigma]
  ring

/-- The second derivative of `σ` is `-2 r (x r)'`. -/
theorem hasDerivAt_deriv_sineKernelSigma (x : ℝ) : HasDerivAt (deriv sineKernelSigma)
    (-(2 * sineResolventAntidiag x * deriv (fun x ↦ x * sineResolventAntidiag x) x)) x := by
  rw [(hasDerivAt_mul_sineResolventAntidiag x).deriv,
    funext fun x ↦ (hasDerivAt_sineKernelSigma x).deriv]
  simp only [sineResolventDiag_add]
  exact (hasDerivAt_edgeQ_sq_add_edgeP_sq x).fun_neg

/-- **The Jimbo–Miwa–Môri–Sato equation** (Anderson–Guionnet–Zeitouni, Theorem 3.1.2), the `σ`-form
of the fifth Painlevé equation: `(x σ'')² + 4 (x σ' - σ) (x σ' - σ + σ'²) = 0`, for every real
`x`. -/
theorem sineKernelSigma_jimboMiwaMoriSato (x : ℝ) :
    (x * deriv (deriv sineKernelSigma) x) ^ 2 +
      4 * (x * deriv sineKernelSigma x - sineKernelSigma x) *
        (x * deriv sineKernelSigma x - sineKernelSigma x + deriv sineKernelSigma x ^ 2) = 0 := by
  rw [mul_deriv_sineKernelSigma_sub, (hasDerivAt_deriv_sineKernelSigma x).deriv,
    (hasDerivAt_sineKernelSigma x).deriv]
  linear_combination 4 * (x * sineResolventAntidiag x) ^ 2 *
    mul_sineResolventAntidiag_sq_add_deriv_sq x

/-! ### The integral formula and the behaviour at `0` -/

/-- The diagonal resolvent is determined by the off-diagonal one: `R(x) = π⁻¹ + ∫₀ˣ r(u)² du`. -/
theorem sineResolventDiag_eq_integral (x : ℝ) :
    sineResolventDiag x = π⁻¹ + ∫ u in 0..x, sineResolventAntidiag u ^ 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun u _ ↦ hasDerivAt_sineResolventDiag u)
    ((continuous_sineResolventAntidiag.pow 2).intervalIntegrable _ _)
  rw [h, sineResolventDiag_zero]
  ring

/-- The diagonal resolvent is nondecreasing, as its derivative is a square. -/
theorem monotone_sineResolventDiag : Monotone sineResolventDiag :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_sineResolventDiag x).differentiableAt) fun x ↦ by
    rw [(hasDerivAt_sineResolventDiag x).deriv]
    positivity

/-- **The off-diagonal resolvent at `0`** (Anderson–Guionnet–Zeitouni, (3.6.37)):
`r(x) = 1/π + x/π² + O(x²)` as `x → 0`. -/
theorem isBigO_sineResolventAntidiag_sub :
    (fun x ↦ sineResolventAntidiag x - (π⁻¹ + π⁻¹ ^ 2 * x)) =O[𝓝 0]
      fun x ↦ x ^ 2 := by
  have h := taylor_isBigO (x₀ := 0) (n := 1) convex_univ
    (contDiff_sineResolventAntidiag (n := 2)).contDiffWithinAt
  simpa [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    hasDerivAt_sineResolventAntidiag_zero.deriv, mul_comm] using h

/-- **The diagonal resolvent at `0`**: `R(x) = 1/π + x/π² + x²/π³ + O(x³)` as `x → 0`. -/
theorem isBigO_sineResolventDiag_sub :
    (fun x ↦ sineResolventDiag x - (π⁻¹ + π⁻¹ ^ 2 * x + π⁻¹ ^ 3 * x ^ 2))
      =O[𝓝 0] fun x ↦ x ^ 3 := by
  have h := taylor_isBigO (x₀ := 0) (n := 2) convex_univ
    (contDiff_sineResolventDiag (n := 3)).contDiffWithinAt
  have h2 : deriv (deriv sineResolventDiag) 0 = 2 * π⁻¹ ^ 3 := by
    rw [funext fun x ↦ (hasDerivAt_sineResolventDiag x).deriv,
      (hasDerivAt_sineResolventAntidiag_zero.fun_pow 2).deriv, sineResolventAntidiag_zero]
    ring
  simp only [taylorWithinEval_univ_two, h2, (hasDerivAt_sineResolventDiag 0).deriv,
    sineResolventDiag_zero, sineResolventAntidiag_zero, nhdsWithin_univ, sub_zero] at h
  exact h.congr_left fun x ↦ by ring

/-- **The function `σ` at `0`** (Anderson–Guionnet–Zeitouni, (3.1.2)):
`σ(x) = -x/π - x²/π² - x³/π³ + O(x⁴)` as `x → 0`. -/
theorem isBigO_sineKernelSigma_add :
    (fun x ↦ sineKernelSigma x + (x / π + (x / π) ^ 2 + (x / π) ^ 3))
      =O[𝓝 0] fun x ↦ x ^ 4 := by
  have h := (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) _).mul isBigO_sineResolventDiag_sub
  refine h.neg_left.congr (fun x ↦ ?_) fun x ↦ ?_
  · rw [sineKernelSigma]
    ring
  · ring

end TauCeti
