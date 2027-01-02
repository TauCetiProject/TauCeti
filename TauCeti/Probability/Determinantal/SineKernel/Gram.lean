/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Fourier.PaleyWiener
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Compact
import TauCeti.Analysis.InnerProductSpace.Positive.Integral
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.ContinuousFunctions
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.Comap

/-!
# The sine kernel as an operator on `L²(-1, 1)`

Write `c_τ` and `s_τ` for the functions `x ↦ cos (τ x)` and `x ↦ sin (τ x)` in `L²(-1, 1)`. This
file studies the family of operators

`K_t = π⁻¹ ∫₀ᵗ (c_τ ⊗ c_τ + s_τ ⊗ s_τ) dτ`, `t ∈ ℝ`.

Since `∫₀ᵗ cos (τ (x - y)) dτ = sin (t (x - y)) / (x - y)`, this is the integral operator on
`L²(-1, 1)` with the sine kernel `sin (t (x - y)) / (π (x - y))`. The parameter `t` is the
half-width of the window, after rescaling the window `(-t, t)` to `(-1, 1)`. The two summands are
the parts of the operator on even and on odd functions, `TauCeti.cosGram` and `TauCeti.sinGram`, and
their sum is `TauCeti.sineKernelGram`. In this form `K_t` is a curve of operators whose derivative
`π⁻¹ (c_t ⊗ c_t + s_t ⊗ s_t)` has rank two, which is the source of the differential equations for
the gap probability of the sine process.

The main point is that `‖K_t‖ < 1` for every `t`, so that the resolvents `(1 - K_t)⁻¹` exist. For
`t ≥ 0` the quadratic form `⟪f, K_t f⟫` is `π⁻¹ ∫₀ᵗ |F(τ)|² dτ`, where `F` is the Fourier transform
of `f`. By Parseval's formula this is at most `‖f‖²`, and equality would force `F` to vanish on
`(t, ∞)`, which is impossible for the nonzero entire function `F`. As `K_t` is compact and positive,
its norm is attained and is less than `1`.

## Main definitions

* `TauCeti.cosLp`, `TauCeti.sinLp`: the curves `t ↦ cos (t x)` and `t ↦ sin (t x)` in `L²(-1, 1)`.
* `TauCeti.mulIdLp`: multiplication by `x` on `L²(-1, 1)`.
* `TauCeti.cosGram`, `TauCeti.sinGram`, `TauCeti.sineKernelGram`: the operators above.

## Main results

* `TauCeti.coeFn_sineKernelGram`: `K_t` is the integral operator with the sine kernel.
* `TauCeti.hasDerivAt_sineKernelGram`: the derivative of `t ↦ K_t` has rank two.
* `TauCeti.norm_sineKernelGram_lt_one`: `‖K_t‖ < 1`.
* `TauCeti.inner_sinLp_ringInverse_cosLp`, `TauCeti.inner_cosLp_ringInverse_sinLp`: the resolvents
  preserve parity.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.6.
* C. A. Tracy and H. Widom, *Introduction to random matrices*, in Geometric and Quantum Aspects of
  Integrable Systems, Lecture Notes in Physics 424, Springer, 1993, 103–130.
-/

public noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped Real RealInnerProductSpace Ring Interval

namespace TauCeti

/-- Lebesgue measure on `[-1, 1]`. -/
local notation "λ₁" => Measure.comap (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) volume

/-- `L²(-1, 1)`. -/
local notation "L2I" => Lp ℝ 2 λ₁

/-- The inclusion of `[-1, 1]` in `ℝ`, as a continuous map. -/
local notation "ι₁" => ContinuousMap.subtypeVal (Icc (-1 : ℝ) 1)

/-! ### The functions `cos (t x)` and `sin (t x)` -/

private def cosMap (t : ℝ) : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ Real.cos (t * x), by fun_prop⟩

private def sinMap (t : ℝ) : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ Real.sin (t * x), by fun_prop⟩

private theorem cosMap_apply (t : ℝ) (x : Icc (-1 : ℝ) 1) : cosMap t x = Real.cos (t * x) := rfl

private theorem sinMap_apply (t : ℝ) (x : Icc (-1 : ℝ) 1) : sinMap t x = Real.sin (t * x) := rfl

/-- The function `x ↦ cos (t x)` in `L²(-1, 1)`. -/
def cosLp (t : ℝ) : L2I := ContinuousMap.toLp 2 λ₁ ℝ (cosMap t)

/-- The function `x ↦ sin (t x)` in `L²(-1, 1)`. -/
def sinLp (t : ℝ) : L2I := ContinuousMap.toLp 2 λ₁ ℝ (sinMap t)

/-- Multiplication by `x` on `L²(-1, 1)`. -/
def mulIdLp : L2I →L[ℝ] L2I := continuousMapMultiplication λ₁ ι₁

/-- `cosLp t` is represented by `x ↦ cos (t x)`. -/
theorem coeFn_cosLp (t : ℝ) : cosLp t =ᵐ[λ₁] fun x ↦ Real.cos (t * x) :=
  ContinuousMap.coeFn_toLp _ (cosMap t)

/-- `sinLp t` is represented by `x ↦ sin (t x)`. -/
theorem coeFn_sinLp (t : ℝ) : sinLp t =ᵐ[λ₁] fun x ↦ Real.sin (t * x) :=
  ContinuousMap.coeFn_toLp _ (sinMap t)

/-- `mulIdLp f` is represented by `x ↦ x f(x)`. -/
theorem coeFn_mulIdLp (f : L2I) : mulIdLp f =ᵐ[λ₁] fun x ↦ x * f x :=
  coeFn_continuousMapMultiplication λ₁ ι₁ f

/-- Multiplication by `x` is symmetric. -/
theorem inner_mulIdLp_left (f g : L2I) : ⟪mulIdLp f, g⟫ = ⟪f, mulIdLp g⟫ := by
  rw [mulIdLp, continuousMapMultiplication_apply, Lp.inner_multiplicationOperator_left,
    star_trivial]

private theorem mulIdLp_toLp (f : C(Icc (-1 : ℝ) 1, ℝ)) :
    mulIdLp (ContinuousMap.toLp 2 λ₁ ℝ f) = ContinuousMap.toLp 2 λ₁ ℝ (ι₁ * f) := by
  rw [mulIdLp, continuousMapMultiplication_apply, Lp.multiplicationOperator_apply,
    ContinuousMap.toLp_smul_toLp, smul_eq_mul]

@[simp]
theorem cosLp_neg (t : ℝ) : cosLp (-t) = cosLp t := by
  rw [cosLp, cosLp]
  congr 1
  ext x
  simp [cosMap_apply]

@[simp]
theorem sinLp_neg (t : ℝ) : sinLp (-t) = -sinLp t := by
  rw [sinLp, sinLp, ← map_neg]
  congr 1
  ext x
  simp [sinMap_apply]

@[simp]
theorem sinLp_zero : sinLp 0 = 0 := by
  rw [sinLp, ← map_zero (ContinuousMap.toLp 2 λ₁ ℝ)]
  congr 1
  ext x
  simp [sinMap_apply]

/-- The derivative in `L²(-1, 1)` of the curve `t ↦ φ (t x)` of dilates of a profile `φ`. -/
private theorem hasDerivAt_toLp_dilate {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : Continuous φ') {F F' : ℝ → C(Icc (-1 : ℝ) 1, ℝ)} (hF : ∀ t x, F t x = φ (t * x))
    (hF' : ∀ t x, F' t x = φ' (t * x)) (t : ℝ) :
    HasDerivAt (fun t ↦ ContinuousMap.toLp 2 λ₁ ℝ (F t))
      (mulIdLp (ContinuousMap.toLp 2 λ₁ ℝ (F' t))) t := by
  have h : HasDerivAt F (ι₁ * F' t) t := by
    refine ContinuousMap.hasDerivAt_of_apply (f' := fun t ↦ ι₁ * F' t)
      (.of_forall fun u x ↦ ?_) ?_
    · simp only [hF]
      refine ((hφ _).comp u ((hasDerivAt_id' u).mul_const (x : ℝ))).congr_deriv ?_
      simp [hF', mul_comm]
    · refine (ContinuousMap.continuous_of_continuous_uncurry _ ?_).continuousAt
      simp only [Function.uncurry_def, mul_apply, ContinuousMap.subtypeVal_apply, hF']
      fun_prop
  exact ((ContinuousMap.toLp 2 λ₁ ℝ).hasFDerivAt.comp_hasDerivAt t h).congr_deriv
    (mulIdLp_toLp _).symm

/-- The derivative of `t ↦ cos (t x)` in `L²(-1, 1)` is `-x sin (t x)`. -/
theorem hasDerivAt_cosLp (t : ℝ) : HasDerivAt cosLp (-mulIdLp (sinLp t)) t := by
  refine (hasDerivAt_toLp_dilate Real.hasDerivAt_cos (by fun_prop) cosMap_apply
    (F' := fun t ↦ -sinMap t) (fun t x ↦ by simp [sinMap_apply]) t).congr_deriv ?_
  rw [map_neg, map_neg, sinLp]

/-- The derivative of `t ↦ sin (t x)` in `L²(-1, 1)` is `x cos (t x)`. -/
theorem hasDerivAt_sinLp (t : ℝ) : HasDerivAt sinLp (mulIdLp (cosLp t)) t :=
  hasDerivAt_toLp_dilate Real.hasDerivAt_sin Real.continuous_cos sinMap_apply cosMap_apply t

private theorem contDiff_cosLp_prodMk_sinLp {n : ℕ∞} :
    ContDiff ℝ n fun t ↦ (cosLp t, sinLp t) := by
  -- The pair solves the linear equation `(c, s)' = (-x s, x c)` with constant coefficients.
  have h : ContDiff ℝ (n + 1) fun t ↦ (cosLp t, sinLp t) :=
    contDiff_succ_of_hasDerivAt_clm_apply
      (A := fun _ ↦ (-(mulIdLp ∘L .snd ℝ L2I L2I)).prod (mulIdLp ∘L .fst ℝ L2I L2I))
      contDiff_const fun t ↦ (hasDerivAt_cosLp t).prodMk (hasDerivAt_sinLp t)
  exact h.of_le le_self_add

/-- `t ↦ cos (t x)` is a smooth curve in `L²(-1, 1)`. -/
@[fun_prop]
theorem contDiff_cosLp {n : ℕ∞} : ContDiff ℝ n cosLp := contDiff_cosLp_prodMk_sinLp.fst

/-- `t ↦ sin (t x)` is a smooth curve in `L²(-1, 1)`. -/
@[fun_prop]
theorem contDiff_sinLp {n : ℕ∞} : ContDiff ℝ n sinLp := contDiff_cosLp_prodMk_sinLp.snd

@[fun_prop]
theorem continuous_cosLp : Continuous cosLp := (contDiff_cosLp (n := 0)).continuous

@[fun_prop]
theorem continuous_sinLp : Continuous sinLp := (contDiff_sinLp (n := 0)).continuous

/-- The cosine transform of a function in `L²(-1, 1)`, as an integral. -/
theorem inner_cosLp_left (t : ℝ) (f : L2I) :
    ⟪cosLp t, f⟫ = ∫ x, Real.cos (t * x) * f x ∂λ₁ := by
  rw [real_inner_comm, cosLp, L2.inner_toLp_continuousMap]
  simp [cosMap_apply]

/-- The sine transform of a function in `L²(-1, 1)`, as an integral. -/
theorem inner_sinLp_left (t : ℝ) (f : L2I) :
    ⟪sinLp t, f⟫ = ∫ x, Real.sin (t * x) * f x ∂λ₁ := by
  rw [real_inner_comm, sinLp, L2.inner_toLp_continuousMap]
  simp [sinMap_apply]

/-- The inner products of the even functions `cos (t x)`. -/
theorem inner_cosLp_cosLp (t u : ℝ) :
    ⟪cosLp t, cosLp u⟫ = ∫ x in (-1 : ℝ)..1, Real.cos (t * x) * Real.cos (u * x) := by
  rw [cosLp, cosLp, ContinuousMap.inner_toLp, ← integral_comap_subtypeVal_Icc (by norm_num)]
  simp [cosMap_apply, mul_comm]

/-- The inner products of the odd functions `sin (t x)`. -/
theorem inner_sinLp_sinLp (t u : ℝ) :
    ⟪sinLp t, sinLp u⟫ = ∫ x in (-1 : ℝ)..1, Real.sin (t * x) * Real.sin (u * x) := by
  rw [sinLp, sinLp, ContinuousMap.inner_toLp, ← integral_comap_subtypeVal_Icc (by norm_num)]
  simp [sinMap_apply, mul_comm]

/-- Even and odd functions are orthogonal in `L²(-1, 1)`. -/
@[simp]
theorem inner_cosLp_sinLp (t u : ℝ) : ⟪cosLp t, sinLp u⟫ = 0 := by
  have h : ⟪cosLp t, sinLp u⟫ = ∫ x in (-1 : ℝ)..1, Real.cos (t * x) * Real.sin (u * x) := by
    rw [cosLp, sinLp, ContinuousMap.inner_toLp, ← integral_comap_subtypeVal_Icc (by norm_num)]
    simp [cosMap_apply, sinMap_apply, mul_comm]
  rw [h]
  exact intervalIntegral.integral_eq_zero_of_odd (.of_forall fun x ↦ by simp) 1

/-- Odd and even functions are orthogonal in `L²(-1, 1)`. -/
@[simp]
theorem inner_sinLp_cosLp (t u : ℝ) : ⟪sinLp t, cosLp u⟫ = 0 := by
  rw [real_inner_comm, inner_cosLp_sinLp]

/-- The addition formula `cos (x - y) = cos x cos y + sin x sin y`, integrated over `(-1, 1)`. -/
theorem inner_cosLp_add_inner_sinLp (t u : ℝ) :
    ⟪cosLp t, cosLp u⟫ + ⟪sinLp t, sinLp u⟫ = 2 * Real.sinc (t - u) := by
  rw [inner_cosLp_cosLp, inner_sinLp_sinLp, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [← Real.cos_sub, ← sub_mul]
  rw [intervalIntegral.integral_eq_two_smul_of_even (.of_forall fun u ↦ by simp),
    Real.integral_cos_mul_eq_mul_sinc]
  simp

/-! ### The operators -/

/-- The operator `π⁻¹ ∫₀ᵗ c_τ ⊗ c_τ dτ` on `L²(-1, 1)`, where `c_τ(x) = cos (τ x)`. -/
def cosGram (t : ℝ) : L2I →L[ℝ] L2I :=
  π⁻¹ • ∫ τ in 0..t, rankOne ℝ (cosLp τ) (cosLp τ)

/-- The operator `π⁻¹ ∫₀ᵗ s_τ ⊗ s_τ dτ` on `L²(-1, 1)`, where `s_τ(x) = sin (τ x)`. -/
def sinGram (t : ℝ) : L2I →L[ℝ] L2I :=
  π⁻¹ • ∫ τ in 0..t, rankOne ℝ (sinLp τ) (sinLp τ)

/-- The operator `K_t = π⁻¹ ∫₀ᵗ (c_τ ⊗ c_τ + s_τ ⊗ s_τ) dτ` on `L²(-1, 1)`, the sum of its parts
`cosGram t` on even functions and `sinGram t` on odd functions. It is the integral operator with the
sine kernel `sin (t (x - y)) / (π (x - y))`, see `TauCeti.coeFn_sineKernelGram`. -/
def sineKernelGram (t : ℝ) : L2I →L[ℝ] L2I := cosGram t + sinGram t

theorem cosGram_def (t : ℝ) :
    cosGram t = π⁻¹ • ∫ τ in 0..t, rankOne ℝ (cosLp τ) (cosLp τ) := (rfl)

theorem sinGram_def (t : ℝ) :
    sinGram t = π⁻¹ • ∫ τ in 0..t, rankOne ℝ (sinLp τ) (sinLp τ) := (rfl)

theorem sineKernelGram_def (t : ℝ) : sineKernelGram t = cosGram t + sinGram t := (rfl)

section Curve

variable {e : ℝ → L2I} (he : Continuous e)
include he

private theorem continuous_rankOne_self : Continuous fun τ ↦ rankOne ℝ (e τ) (e τ) :=
  ((rankOne ℝ).continuous.comp he).clm_apply he

private theorem inner_curveGram (f g : L2I) (t : ℝ) :
    ⟪f, (π⁻¹ • ∫ τ in 0..t, rankOne ℝ (e τ) (e τ)) g⟫ =
      π⁻¹ * ∫ τ in 0..t, ⟪e τ, f⟫ * ⟪e τ, g⟫ := by
  have h := ((innerSL ℝ f) ∘L ContinuousLinearMap.apply ℝ L2I g).intervalIntegral_comp_comm
    (μ := volume) ((continuous_rankOne_self he).intervalIntegrable 0 t)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
    rankOne_apply, real_inner_smul_right] at h
  rw [smul_apply, real_inner_smul_right, ← h]
  simp only [real_inner_comm, mul_comm]

private theorem hasDerivAt_curveGram (t : ℝ) :
    HasDerivAt (fun t ↦ π⁻¹ • ∫ τ in 0..t, rankOne ℝ (e τ) (e τ))
      (π⁻¹ • rankOne ℝ (e t) (e t)) t :=
  ((continuous_rankOne_self he).integral_hasStrictDerivAt 0 t).hasDerivAt.fun_const_smul _

omit he in
private theorem contDiff_curveGram (he : ∀ n : ℕ∞, ContDiff ℝ n e) {n : ℕ∞} :
    ContDiff ℝ n fun t ↦ π⁻¹ • ∫ τ in 0..t, rankOne ℝ (e τ) (e τ) := by
  have h : ContDiff ℝ (n + 1) fun t ↦ π⁻¹ • ∫ τ in 0..t, rankOne ℝ (e τ) (e τ) :=
    contDiff_succ_of_hasDerivAt (X := fun t _ ↦ π⁻¹ • rankOne ℝ (e t) (e t))
      ((((rankOne ℝ).contDiff.comp ((he n).comp contDiff_fst)).clm_apply
        ((he n).comp contDiff_fst)).const_smul _) (hasDerivAt_curveGram (he 0).continuous)
  exact h.of_le le_self_add

omit he in
private theorem isPositive_curveGram {t : ℝ} (ht : 0 ≤ t) :
    (π⁻¹ • ∫ τ in 0..t, rankOne ℝ (e τ) (e τ)).IsPositive := by
  rw [intervalIntegral.integral_of_le ht]
  exact (ContinuousLinearMap.isPositive_integral fun τ ↦ isPositive_rankOne_self _).smul_of_nonneg
    (by positivity)

omit he in
private theorem isCompactOperator_curveGram (t : ℝ) :
    IsCompactOperator (π⁻¹ • ∫ τ in 0..t, rankOne ℝ (e τ) (e τ)) := by
  have h := ContinuousLinearMap.isCompactOperator_integral (μ := volume.restrict (Ι 0 t))
    (.of_forall fun τ ↦ InnerProductSpace.isCompactOperator_rankOne (𝕜 := ℝ) (e τ) (e τ))
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_smul]
  exact h.smul (π⁻¹ * if 0 ≤ t then 1 else -1)

end Curve

/-- The bilinear form of `cosGram t`, in terms of the cosine transforms of `f` and `g`. -/
theorem inner_cosGram (f g : L2I) (t : ℝ) :
    ⟪f, cosGram t g⟫ = π⁻¹ * ∫ τ in 0..t, ⟪cosLp τ, f⟫ * ⟪cosLp τ, g⟫ :=
  inner_curveGram continuous_cosLp f g t

/-- The bilinear form of `sinGram t`, in terms of the sine transforms of `f` and `g`. -/
theorem inner_sinGram (f g : L2I) (t : ℝ) :
    ⟪f, sinGram t g⟫ = π⁻¹ * ∫ τ in 0..t, ⟪sinLp τ, f⟫ * ⟪sinLp τ, g⟫ :=
  inner_curveGram continuous_sinLp f g t

/-- The bilinear form of `sineKernelGram t`, in terms of the cosine and sine transforms of `f` and
`g`. -/
theorem inner_sineKernelGram (f g : L2I) (t : ℝ) : ⟪f, sineKernelGram t g⟫ =
    π⁻¹ * ∫ τ in 0..t, (⟪cosLp τ, f⟫ * ⟪cosLp τ, g⟫ + ⟪sinLp τ, f⟫ * ⟪sinLp τ, g⟫) := by
  rw [sineKernelGram, add_apply, inner_add_right, inner_cosGram, inner_sinGram, ← mul_add,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]

/-- The derivative of `cosGram` has rank one. -/
theorem hasDerivAt_cosGram (t : ℝ) :
    HasDerivAt cosGram (π⁻¹ • rankOne ℝ (cosLp t) (cosLp t)) t :=
  hasDerivAt_curveGram continuous_cosLp t

/-- The derivative of `sinGram` has rank one. -/
theorem hasDerivAt_sinGram (t : ℝ) :
    HasDerivAt sinGram (π⁻¹ • rankOne ℝ (sinLp t) (sinLp t)) t :=
  hasDerivAt_curveGram continuous_sinLp t

/-- The derivative of `t ↦ K_t` has rank two: it is `π⁻¹ (c_t ⊗ c_t + s_t ⊗ s_t)`. -/
theorem hasDerivAt_sineKernelGram (t : ℝ) : HasDerivAt sineKernelGram
    (π⁻¹ • (rankOne ℝ (cosLp t) (cosLp t) + rankOne ℝ (sinLp t) (sinLp t))) t := by
  rw [smul_add]
  exact (hasDerivAt_cosGram t).add (hasDerivAt_sinGram t)

/-- `cosGram` is a smooth curve of operators. -/
@[fun_prop]
theorem contDiff_cosGram {n : ℕ∞} : ContDiff ℝ n cosGram :=
  contDiff_curveGram fun _ ↦ contDiff_cosLp

/-- `sinGram` is a smooth curve of operators. -/
@[fun_prop]
theorem contDiff_sinGram {n : ℕ∞} : ContDiff ℝ n sinGram :=
  contDiff_curveGram fun _ ↦ contDiff_sinLp

/-- `sineKernelGram` is a smooth curve of operators. -/
@[fun_prop]
theorem contDiff_sineKernelGram {n : ℕ∞} : ContDiff ℝ n sineKernelGram :=
  contDiff_cosGram.add contDiff_sinGram

@[simp]
theorem cosGram_zero : cosGram 0 = 0 := by simp [cosGram]

@[simp]
theorem sinGram_zero : sinGram 0 = 0 := by simp [sinGram]

@[simp]
theorem sineKernelGram_zero : sineKernelGram 0 = 0 := by simp [sineKernelGram]

/-- `cosGram` is odd in the parameter, as the integral of an even function. -/
@[simp]
theorem cosGram_neg (t : ℝ) : cosGram (-t) = -cosGram t := by
  rw [cosGram, cosGram, intervalIntegral.integral_zero_neg_of_even (.of_forall fun τ ↦ by simp),
    smul_neg]

/-- `sinGram` is odd in the parameter, as the integral of an even function. -/
@[simp]
theorem sinGram_neg (t : ℝ) : sinGram (-t) = -sinGram t := by
  rw [sinGram, sinGram, intervalIntegral.integral_zero_neg_of_even (.of_forall fun τ ↦ by simp),
    smul_neg]

/-- `sineKernelGram` is odd in the parameter. -/
@[simp]
theorem sineKernelGram_neg (t : ℝ) : sineKernelGram (-t) = -sineKernelGram t := by
  rw [sineKernelGram, cosGram_neg, sinGram_neg, sineKernelGram, neg_add]

/-! ### The sine kernel -/

/-- The addition formula `cos (τ x) cos (τ y) + sin (τ x) sin (τ y) = cos (τ (x - y))`, integrated
against `f y`. -/
private theorem inner_cosLp_mul_cos_add (f : L2I) (τ x : ℝ) :
    ⟪cosLp τ, f⟫ * Real.cos (τ * x) + ⟪sinLp τ, f⟫ * Real.sin (τ * x) =
      ∫ y : Icc (-1 : ℝ) 1, Real.cos (τ * (x - y)) * f y ∂λ₁ := by
  have hf : Integrable f λ₁ := (Lp.memLp f).integrable one_le_two
  rw [inner_cosLp_left, inner_sinLp_left, ← integral_mul_const, ← integral_mul_const,
    ← integral_add
      ((hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun _ ↦ Real.abs_cos_le_one _)).mul_const _)
      ((hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun _ ↦ Real.abs_sin_le_one _)).mul_const _)]
  congr 1 with y
  rw [mul_sub, Real.cos_sub]
  ring

private theorem continuous_cosMap : Continuous cosMap := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [Function.uncurry_def, cosMap_apply]
  fun_prop

private theorem continuous_sinMap : Continuous sinMap := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [Function.uncurry_def, sinMap_apply]
  fun_prop

/-- The continuous representative of `K_t f`. -/
private def gramMap (t : ℝ) (f : L2I) : C(Icc (-1 : ℝ) 1, ℝ) :=
  π⁻¹ • ∫ τ in 0..t, (⟪cosLp τ, f⟫ • cosMap τ + ⟪sinLp τ, f⟫ • sinMap τ)

private theorem intervalIntegrable_gramMap (t : ℝ) (f : L2I) : IntervalIntegrable
    (fun τ ↦ ⟪cosLp τ, f⟫ • cosMap τ + ⟪sinLp τ, f⟫ • sinMap τ) volume 0 t := by
  have hc := continuous_cosMap
  have hs := continuous_sinMap
  exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem toLp_gramMap (t : ℝ) (f : L2I) :
    ContinuousMap.toLp 2 λ₁ ℝ (gramMap t f) = sineKernelGram t f := by
  have hc (τ : ℝ) : ContinuousMap.toLp 2 λ₁ ℝ (cosMap τ) = cosLp τ := rfl
  have hs (τ : ℝ) : ContinuousMap.toLp 2 λ₁ ℝ (sinMap τ) = sinLp τ := rfl
  rw [gramMap, map_smul, ← (ContinuousMap.toLp 2 λ₁ ℝ).intervalIntegral_comp_comm
    (intervalIntegrable_gramMap t f)]
  simp only [map_add, map_smul, hc, hs]
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [inner_sineKernelGram, real_inner_smul_right, ← innerSL_apply_apply ℝ,
    ← (innerSL ℝ g).intervalIntegral_comp_comm (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [map_add, map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_comm g, mul_comm]

private theorem gramMap_apply (t : ℝ) (f : L2I) (x : Icc (-1 : ℝ) 1) :
    gramMap t f x = ∫ y, t / π * Real.sinc (t * (x - y)) * f y ∂λ₁ := by
  have hev : gramMap t f x = π⁻¹ * ∫ τ in 0..t, ∫ y, Real.cos (τ * (x - y)) * f y ∂λ₁ := by
    rw [gramMap, smul_apply, smul_eq_mul, ← ContinuousMap.evalCLM_apply ℝ x,
      ← (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm (intervalIntegrable_gramMap t f)]
    simp only [ContinuousMap.evalCLM_apply, add_apply, smul_apply, cosMap_apply, sinMap_apply,
      smul_eq_mul, inner_cosLp_mul_cos_add]
  have : IsFiniteMeasure (volume.restrict (Ι 0 t)) :=
    isFiniteMeasure_restrict.2 measure_uIoc_lt_top.ne
  have hint : Integrable (Function.uncurry fun (τ : ℝ) (y : Icc (-1 : ℝ) 1) ↦
      Real.cos (τ * (x - y)) * f y) ((volume.restrict (Ι 0 t)).prod λ₁) :=
    (((Lp.memLp f).integrable one_le_two).comp_snd _).bdd_mul (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ ↦ Real.abs_cos_le_one _)
  rw [hev, intervalIntegral_integral_swap hint, ← integral_const_mul]
  congr 1 with y
  simp only [intervalIntegral.integral_mul_const, mul_comm _ ((x : ℝ) - y),
    Real.integral_cos_mul_eq_mul_sinc]
  ring

/-- **`sineKernelGram t` is the integral operator with the sine kernel**
`t / π * sinc (t (x - y)) = sin (t (x - y)) / (π (x - y))` on `L²(-1, 1)`. -/
theorem coeFn_sineKernelGram (t : ℝ) (f : L2I) : sineKernelGram t f =ᵐ[λ₁]
    fun x ↦ ∫ y, t / π * Real.sinc (t * (x - y)) * f y ∂λ₁ := by
  rw [← toLp_gramMap]
  exact (ContinuousMap.coeFn_toLp λ₁ _).trans (.of_forall (gramMap_apply t f))

/-! ### The operators are strict contractions -/

/-- The complex-valued extension to `ℝ` of a function in `L²(-1, 1)`. -/
private def extend (f : L2I) (x : ℝ) : ℂ := (f (projIcc (-1) 1 (by norm_num) x) : ℝ)

private theorem memLp_extend (f : L2I) : MemLp (extend f) 2 (volume.restrict (Ioc (-1) 1)) := by
  rw [restrict_Ioc_eq_restrict_Icc, memLp_restrict_iff_comap_subtypeVal measurableSet_Icc]
  simpa [extend, projIcc_val] using (Lp.memLp f).ofReal (K := ℂ)

private theorem integral_norm_extend_sq (f : L2I) :
    ∫ x in (-1 : ℝ)..1, ‖extend f x‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← integral_comap_subtypeVal_Icc (by norm_num), ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [extend, projIcc_val, sq]

private theorem ofReal_inner_cosLp (f : L2I) (t : ℝ) :
    (⟪cosLp t, f⟫ : ℂ) = ∫ x in (-1 : ℝ)..1, extend f x * Real.cos (t * x) := by
  rw [inner_cosLp_left, ← integral_comap_subtypeVal_Icc (by norm_num), ← integral_complex_ofReal]
  simp [extend, projIcc_val, mul_comm]

private theorem ofReal_inner_sinLp (f : L2I) (t : ℝ) :
    (⟪sinLp t, f⟫ : ℂ) = ∫ x in (-1 : ℝ)..1, extend f x * Real.sin (t * x) := by
  rw [inner_sinLp_left, ← integral_comap_subtypeVal_Icc (by norm_num), ← integral_complex_ofReal]
  simp [extend, projIcc_val, mul_comm]

private theorem paleyWienerFunction_extend (f : L2I) (t : ℝ) :
    paleyWienerFunction 1 (extend f) t = ⟪cosLp t, f⟫ + ⟪sinLp t, f⟫ * Complex.I := by
  have hf : IntervalIntegrable (extend f) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      ((memLp_extend f).integrable one_le_two)
  rw [paleyWienerFunction_def, ofReal_inner_cosLp, ofReal_inner_sinLp,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
      (hf.mul_continuousOn (Continuous.continuousOn (by fun_prop)))
      ((hf.mul_continuousOn (Continuous.continuousOn (by fun_prop))).mul_const _)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hx : Complex.I * x * t = (t * x : ℝ) * Complex.I := by push_cast; ring
  simp only [hx, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

private theorem norm_paleyWienerFunction_extend_sq (f : L2I) (t : ℝ) :
    ‖paleyWienerFunction 1 (extend f) t‖ ^ 2 = ⟪cosLp t, f⟫ ^ 2 + ⟪sinLp t, f⟫ ^ 2 := by
  rw [paleyWienerFunction_extend, Complex.sq_norm, Complex.normSq_add_mul_I]

private theorem eq_zero_of_paleyWienerFunction_extend {f : L2I} {t : ℝ}
    (h : ∀ u, t < u → paleyWienerFunction 1 (extend f) u = 0) : f = 0 := by
  have h0 : paleyWienerFunction 1 (extend f) = 0 :=
    (differentiable_paleyWienerFunction _ _).eq_of_ofReal_gt_eq (differentiable_const 0) h
  have h1 := integral_norm_paleyWienerFunction_sq zero_le_one (memLp_extend f)
  simpa [h0, integral_norm_extend_sq, Real.pi_ne_zero] using h1

private theorem integral_inner_sq_add_inner_sq_lt {f : L2I} (hf : f ≠ 0) (t : ℝ) :
    ∫ τ in 0..t, (⟪cosLp τ, f⟫ ^ 2 + ⟪sinLp τ, f⟫ ^ 2) < π * ‖f‖ ^ 2 := by
  set P : ℝ → ℝ := fun τ ↦ ‖paleyWienerFunction 1 (extend f) τ‖ ^ 2 with hP
  have hPf : (fun τ ↦ ⟪cosLp τ, f⟫ ^ 2 + ⟪sinLp τ, f⟫ ^ 2) = P :=
    funext fun τ ↦ (norm_paleyWienerFunction_extend_sq f τ).symm
  have hc : Continuous P := by
    rw [← hPf]
    fun_prop
  have hint : Integrable P :=
    (memLp_paleyWienerFunction zero_le_one (memLp_extend f)).integrable_norm_pow two_ne_zero
  have htot : ∫ τ, P τ = 2 * (π * ‖f‖ ^ 2) := by
    rw [hP, integral_norm_paleyWienerFunction_sq zero_le_one (memLp_extend f),
      integral_norm_extend_sq]
    ring
  have hP0 (τ : ℝ) : 0 ≤ P τ := by positivity
  simp only [congr_fun hPf]
  -- The transform has mass beyond `t`, since a band-limited function cannot vanish there.
  have hpos : 0 < ∫ τ in Ioi t, P τ := by
    refine (setIntegral_nonneg measurableSet_Ioi fun τ _ ↦ hP0 τ).lt_of_ne fun h0 ↦ hf ?_
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall hP0) hint.integrableOn).1 h0.symm
    have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hc.continuousOn continuousOn_const
    exact eq_zero_of_paleyWienerFunction_extend fun u hu ↦ by simpa [hP] using heq hu
  have heven : ∫ τ, P τ = 2 * ∫ τ in Ioi 0, P τ :=
    integral_eq_two_smul_setIntegral_Ioi_of_even (by simp) (.of_forall fun τ ↦ by simp [← hPf])
  have hsplit := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := t)
    hint.integrableOn hint.integrableOn
  linarith

/-- **The sine kernel operator is a strict contraction**: `‖K_t‖ < 1` for every `t`, as no nonzero
function on `(-1, 1)` has its Fourier transform supported in `[-t, t]`. -/
theorem norm_sineKernelGram_lt_one (t : ℝ) : ‖sineKernelGram t‖ < 1 := by
  wlog ht : 0 ≤ t generalizing t
  · simpa using this (-t) (by linarith)
  have hpos : (sineKernelGram t).IsPositive :=
    (isPositive_curveGram ht).add (isPositive_curveGram ht)
  refine hpos.norm_lt_of_isCompactOperator
    ((isCompactOperator_curveGram t).add (isCompactOperator_curveGram t)) one_pos fun f hf ↦ ?_
  have h := integral_inner_sq_add_inner_sq_lt hf t
  rw [RCLike.re_to_real, one_mul, real_inner_comm, inner_sineKernelGram,
    inv_mul_lt_iff₀ Real.pi_pos]
  simpa only [sq] using h

private theorem norm_le_norm_add {A B : L2I →L[ℝ] L2I} (hA : A.IsPositive) (hB : B.IsPositive) :
    ‖A‖ ≤ ‖A + B‖ := by
  refine ContinuousLinearMap.norm_le_norm_of_nonneg_of_le
    (ContinuousLinearMap.nonneg_iff_isPositive.2 hA) ?_
  rwa [ContinuousLinearMap.le_def, add_sub_cancel_left]

/-- The even part of the sine kernel operator is a strict contraction. -/
theorem norm_cosGram_lt_one (t : ℝ) : ‖cosGram t‖ < 1 := by
  wlog ht : 0 ≤ t generalizing t
  · simpa using this (-t) (by linarith)
  exact (norm_le_norm_add (isPositive_curveGram ht) (isPositive_curveGram ht)).trans_lt
    (norm_sineKernelGram_lt_one t)

/-- The odd part of the sine kernel operator is a strict contraction. -/
theorem norm_sinGram_lt_one (t : ℝ) : ‖sinGram t‖ < 1 := by
  wlog ht : 0 ≤ t generalizing t
  · simpa using this (-t) (by linarith)
  have h := norm_sineKernelGram_lt_one t
  rw [sineKernelGram, add_comm] at h
  exact (norm_le_norm_add (isPositive_curveGram ht) (isPositive_curveGram ht)).trans_lt h

/-- The operators `1 - K_t` are invertible. -/
theorem isUnit_one_sub_sineKernelGram (t : ℝ) : IsUnit (1 - sineKernelGram t) :=
  isUnit_one_sub_of_norm_lt_one (norm_sineKernelGram_lt_one t)

/-- The resolvent `(1 - sineKernelGram t)⁻¹` is a smooth function of `t`. -/
theorem contDiff_ringInverse_one_sub_sineKernelGram {n : ℕ∞} :
    ContDiff ℝ n fun t ↦ (1 - sineKernelGram t)⁻¹ʳ :=
  (contDiff_const.sub contDiff_sineKernelGram).inverse isUnit_one_sub_sineKernelGram

/-! ### Parity of the resolvents -/

private theorem ringInverse_one_sub_apply_sub {T : L2I →L[ℝ] L2I} (hT : ‖T‖ < 1) (f : L2I) :
    (1 - T)⁻¹ʳ f - T ((1 - T)⁻¹ʳ f) = f := by
  simpa only [sub_apply, one_apply_eq_self] using
    ContinuousLinearMap.apply_ringInverse_apply (isUnit_one_sub_of_norm_lt_one hT) f

private theorem inner_sinLp_ringInverse_one_sub_cosGram (t u v : ℝ) :
    ⟪sinLp u, (1 - cosGram t)⁻¹ʳ (cosLp v)⟫ = 0 := by
  rw [← sub_add_cancel ((1 - cosGram t)⁻¹ʳ (cosLp v)) (cosGram t _),
    ringInverse_one_sub_apply_sub (norm_cosGram_lt_one t), inner_add_right, inner_cosGram]
  simp

private theorem inner_cosLp_ringInverse_one_sub_sinGram (t u v : ℝ) :
    ⟪cosLp u, (1 - sinGram t)⁻¹ʳ (sinLp v)⟫ = 0 := by
  rw [← sub_add_cancel ((1 - sinGram t)⁻¹ʳ (sinLp v)) (sinGram t _),
    ringInverse_one_sub_apply_sub (norm_sinGram_lt_one t), inner_add_right, inner_sinGram]
  simp

/-- On the even functions `cos (u x)` the resolvent of `sineKernelGram t` is that of `cosGram t`. -/
theorem ringInverse_one_sub_sineKernelGram_cosLp (t u : ℝ) :
    (1 - sineKernelGram t)⁻¹ʳ (cosLp u) = (1 - cosGram t)⁻¹ʳ (cosLp u) := by
  have h : sinGram t ((1 - cosGram t)⁻¹ʳ (cosLp u)) = 0 := ext_inner_left ℝ fun f ↦ by
    simp [inner_sinGram, inner_sinLp_ringInverse_one_sub_cosGram]
  refine (congrArg _ ?_).trans
    (ContinuousLinearMap.ringInverse_apply_apply (isUnit_one_sub_sineKernelGram t) _)
  rw [sub_apply, one_apply_eq_self, sineKernelGram, add_apply, h, add_zero,
    ringInverse_one_sub_apply_sub (norm_cosGram_lt_one t)]

/-- On the odd functions `sin (u x)` the resolvent of `sineKernelGram t` is that of `sinGram t`. -/
theorem ringInverse_one_sub_sineKernelGram_sinLp (t u : ℝ) :
    (1 - sineKernelGram t)⁻¹ʳ (sinLp u) = (1 - sinGram t)⁻¹ʳ (sinLp u) := by
  have h : cosGram t ((1 - sinGram t)⁻¹ʳ (sinLp u)) = 0 := ext_inner_left ℝ fun f ↦ by
    simp [inner_cosGram, inner_cosLp_ringInverse_one_sub_sinGram]
  refine (congrArg _ ?_).trans
    (ContinuousLinearMap.ringInverse_apply_apply (isUnit_one_sub_sineKernelGram t) _)
  rw [sub_apply, one_apply_eq_self, sineKernelGram, add_apply, h, zero_add,
    ringInverse_one_sub_apply_sub (norm_sinGram_lt_one t)]

/-- The resolvent of `sineKernelGram t` preserves parity: it maps the even functions `cos (v x)` to
functions orthogonal to all the odd functions `sin (u x)`. -/
theorem inner_sinLp_ringInverse_cosLp (t u v : ℝ) :
    ⟪sinLp u, (1 - sineKernelGram t)⁻¹ʳ (cosLp v)⟫ = 0 := by
  rw [ringInverse_one_sub_sineKernelGram_cosLp, inner_sinLp_ringInverse_one_sub_cosGram]

/-- The resolvent of `sineKernelGram t` preserves parity: it maps the odd functions `sin (v x)` to
functions orthogonal to all the even functions `cos (u x)`. -/
theorem inner_cosLp_ringInverse_sinLp (t u v : ℝ) :
    ⟪cosLp u, (1 - sineKernelGram t)⁻¹ʳ (sinLp v)⟫ = 0 := by
  rw [ringInverse_one_sub_sineKernelGram_sinLp, inner_cosLp_ringInverse_one_sub_sinGram]

end TauCeti
