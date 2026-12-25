/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.Process.Telegraph.RandomSign
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Process.Telegraph.Moments

/-!
# The characteristic function of the telegraph process

Let `X_t` be the position of the telegraph process with speed `c`, independent exponential holding
times of rate `a` and an independent initial sign `σ = ±1`. For real `ξ` and a complex `r` with
`r² = a² - c² ξ²`,

`E e^(iξX_t) = e^(-at) (cosh (r t) + (a + i c ξ E[σ]) S)`,

where `S = sinh (r t) / r` for `r ≠ 0` and `S = t` for `r = 0`
(`TauCeti.Probability.charFun_map_telegraphPosition`). Both sides are even in `r`, so the choice of
the root does not matter.

By the telegraph equation for the cosine and the sine, `φ(t) = E e^(iξX_t)` solves
`φ'' + 2a φ' + c² ξ² φ = 0`, with `φ(0) = 1` and `φ′(0) = i c ξ E[σ]`. For a solution of this
equation the two functions

`e^(at) (φ cosh (r t) - (φ′ + a φ) S)`, `e^(at) ((φ′ + a φ) cosh (r t) - r² φ S)`

are constant in time. Their values at `0` determine `φ`, since `cosh² (r t) - r² S² = 1`.

## References

* A. D. Kolesnik, *The explicit probability distribution of the sum of two telegraph processes*,
  Section 2, equation (2.12), for the symmetric initial sign.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

/-! ### The damped oscillator -/

/-- The solution `S` of `S'' = r² S` with `S(0) = 0` and `S′(0) = 1`. -/
private noncomputable def sinhDiv (r : ℂ) (t : ℝ) : ℂ :=
  if r = 0 then (t : ℂ) else Complex.sinh (r * t) / r

private theorem mul_sinhDiv (r : ℂ) (t : ℝ) : r * sinhDiv r t = Complex.sinh (r * t) := by
  rw [sinhDiv]
  split_ifs with h
  · simp [h]
  · field_simp

private theorem hasDerivAt_mul_ofReal (r : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ r * (t : ℂ)) r t := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul r

private theorem hasDerivAt_cosh_mul (r : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cosh (r * t)) (r ^ 2 * sinhDiv r t) t := by
  refine ((Complex.hasDerivAt_cosh (r * t)).comp t (hasDerivAt_mul_ofReal r t)).congr_deriv ?_
  rw [← mul_sinhDiv]
  ring

private theorem hasDerivAt_sinhDiv (r : ℂ) (t : ℝ) :
    HasDerivAt (sinhDiv r) (Complex.cosh (r * t)) t := by
  by_cases h : r = 0
  · have : sinhDiv r = fun t : ℝ ↦ (t : ℂ) := by
      ext t
      simp [sinhDiv, h]
    rw [this, h]
    simpa using hasDerivAt_mul_ofReal 1 t
  · have : sinhDiv r = fun t : ℝ ↦ Complex.sinh (r * t) / r := by
      ext t
      simp [sinhDiv, h]
    rw [this]
    exact (((Complex.hasDerivAt_sinh (r * t)).comp t (hasDerivAt_mul_ofReal r t)).div_const
      r).congr_deriv (mul_div_cancel_right₀ _ h)

/-- The solution of `φ'' + 2a φ' + (a² - r²) φ = 0` on `[0, ∞)` with given initial values. -/
private theorem eq_of_hasDerivWithinAt {φ χ : ℝ → ℂ} {a r : ℂ}
    (hφ : ∀ t ≥ 0, HasDerivWithinAt φ (χ t) (Ici 0) t)
    (hχ : ∀ t ≥ 0, HasDerivWithinAt χ ((r ^ 2 - a ^ 2) * φ t - 2 * a * χ t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    φ t = Complex.exp (-(a * t)) *
      (φ 0 * Complex.cosh (r * t) + (χ 0 + a * φ 0) * sinhDiv r t) := by
  have hconst {W : ℝ → ℂ} (hW : ∀ s ≥ 0, HasDerivWithinAt W 0 (Ici 0) s) : W t = W 0 :=
    constant_of_has_deriv_right_zero
      (fun s hs ↦ (hW s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hW s hs.1).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht)
  have hexp (s : ℝ) : HasDerivWithinAt (fun s : ℝ ↦ Complex.exp (a * s))
      (Complex.exp (a * s) * a) (Ici 0) s :=
    ((Complex.hasDerivAt_exp (a * s)).comp s (hasDerivAt_mul_ofReal a s)).hasDerivWithinAt
  have h₁ := hconst (W := fun s ↦ Complex.exp (a * s) *
    (φ s * Complex.cosh (r * s) - (χ s + a * φ s) * sinhDiv r s)) fun s hs ↦
      ((hexp s).fun_mul (((hφ s hs).fun_mul (hasDerivAt_cosh_mul r s).hasDerivWithinAt).fun_sub
        (((hχ s hs).fun_add ((hφ s hs).const_mul a)).fun_mul
          (hasDerivAt_sinhDiv r s).hasDerivWithinAt))).congr_deriv (by ring)
  have h₂ := hconst (W := fun s ↦ Complex.exp (a * s) *
    ((χ s + a * φ s) * Complex.cosh (r * s) - r ^ 2 * (φ s * sinhDiv r s))) fun s hs ↦
      ((hexp s).fun_mul ((((hχ s hs).fun_add ((hφ s hs).const_mul a)).fun_mul
        (hasDerivAt_cosh_mul r s).hasDerivWithinAt).fun_sub (((hφ s hs).fun_mul
          (hasDerivAt_sinhDiv r s).hasDerivWithinAt).const_mul (r ^ 2)))).congr_deriv (by ring)
  have h₀ : sinhDiv r 0 = 0 := by simp [sinhDiv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.cosh_zero, h₀, mul_one,
    one_mul, sub_zero] at h₁ h₂
  have hsq : Complex.cosh (r * t) ^ 2 - (r * sinhDiv r t) ^ 2 = 1 := by
    rw [mul_sinhDiv, Complex.cosh_sq_sub_sinh_sq]
  have hexp' : Complex.exp (-(a * t)) * Complex.exp (a * t) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination Complex.exp (-(a * t)) * Complex.cosh (r * t) * h₁ +
    Complex.exp (-(a * t)) * sinhDiv r t * h₂ - φ t * hsq -
    φ t * (Complex.cosh (r * t) ^ 2 - (r * sinhDiv r t) ^ 2) * hexp'

/-! ### The characteristic function -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0} {σ : Ω → ℝ}

/-- The characteristic function of a real random variable as the means of a cosine and a sine. -/
private theorem charFun_map_eq_integral_cos_add [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (ξ : ℝ) : charFun (P.map X) ξ =
      (∫ ω, Real.cos (ξ * X ω) ∂P : ℝ) + Complex.I * (∫ ω, Real.sin (ξ * X ω) ∂P : ℝ) := by
  have hint {f : ℝ → ℝ} (hf : Continuous f) (hf₁ : ∀ y, |f y| ≤ 1) :
      Integrable (fun ω ↦ (f (ξ * X ω) : ℂ)) P :=
    (Integrable.of_bound (hf.measurable.comp_aemeasurable (hX.const_mul ξ)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ hf₁ _)).ofReal
  rw [charFun_apply_real, integral_map hX (by fun_prop), ← integral_complex_ofReal,
    ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (hint Real.continuous_cos Real.abs_cos_le_one)
      ((hint Real.continuous_sin Real.abs_sin_le_one).const_mul _)]
  congr with ω
  rw [Complex.exp_mul_I]
  simp [mul_comm]

/-- **The characteristic function of the telegraph process.** Let the holding times be independent
with exponential law of rate `a`, and let the initial sign `σ = ±1` be independent of them. For
`t ≥ 0`, real `ξ` and complex `r` with `r² = a² - c² ξ²`, the characteristic function of the
position at time `t` is `e^(-at) (cosh (r t) + (a + i c ξ E[σ]) S)` at `ξ`, where `S = sinh (r t) / r` for
`r ≠ 0` and `S = t` for `r = 0`. -/
theorem charFun_map_telegraphPosition (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) (hσm : AEMeasurable σ P)
    (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1) (hσT : IndepFun σ (fun ω n ↦ T n ω) P) (c ξ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) {r : ℂ} (hr : r ^ 2 = (a : ℂ) ^ 2 - (c : ℂ) ^ 2 * (ξ : ℂ) ^ 2) :
    charFun (P.map (telegraphPosition c σ T t)) ξ =
      Complex.exp (-(a * t)) * (Complex.cosh (r * t) +
        (a + Complex.I * c * ξ * (∫ ω, σ ω ∂P : ℝ)) *
          if r = 0 then (t : ℂ) else Complex.sinh (r * t) / r) := by
  have := hindep.isProbabilityMeasure
  let f₁ : ℝ → ℝ := fun y ↦ Real.cos (ξ * y)
  let f₂ : ℝ → ℝ := fun y ↦ Real.sin (ξ * y)
  have hf₁ : ContDiff ℝ 2 f₁ := by fun_prop
  have hf₂ : ContDiff ℝ 2 f₂ := by fun_prop
  have hlin (y : ℝ) : HasDerivAt (fun y ↦ ξ * y) ξ y := by simpa using (hasDerivAt_id y).const_mul ξ
  have hd₁ : deriv f₁ = fun y ↦ -ξ * f₂ y := deriv_eq fun y ↦ (hlin y).cos.congr_deriv (by ring)
  have hd₂ : deriv f₂ = fun y ↦ ξ * f₁ y := deriv_eq fun y ↦ (hlin y).sin.congr_deriv (by ring)
  -- The expectations of a test function and of the velocity times its derivative.
  let u (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ ω, f (0 + telegraphPosition c σ T s ω) ∂P
  let v (f : ℝ → ℝ) (s : ℝ) : ℝ :=
    ∫ ω, telegraphVelocity c σ T s ω * deriv f (0 + telegraphPosition c σ T s ω) ∂P
  have hu {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (u f) (v f s) (Ici 0) s :=
    hasDerivWithinAt_integral_comp_telegraphPosition_sign hT hσm hσ hσT hindep hlaw hf.of_succ
      c 0 hs
  have hv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hdd : deriv (deriv f) = fun y ↦ -ξ ^ 2 * f y) (s : ℝ)
      (hs : 0 ≤ s) :
      HasDerivWithinAt (v f) (-(c ^ 2 * ξ ^ 2) * u f s - 2 * a * v f s) (Ici 0) s := by
    refine (hasDerivWithinAt_telegraph_equation hT hσm hσ hσT hindep hlaw hf c 0 hs).congr_deriv ?_
    simp only [hdd, integral_const_mul, u, v]
    ring
  have hdd₁ : deriv (deriv f₁) = fun y ↦ -ξ ^ 2 * f₁ y := by
    rw [hd₁]
    exact deriv_eq fun y ↦ ((hlin y).sin.const_mul (-ξ)).congr_deriv (by ring)
  have hdd₂ : deriv (deriv f₂) = fun y ↦ -ξ ^ 2 * f₂ y := by
    rw [hd₂]
    exact deriv_eq fun y ↦ ((hlin y).cos.const_mul ξ).congr_deriv (by ring)
  have h := eq_of_hasDerivWithinAt (φ := fun s ↦ (u f₁ s : ℂ) + Complex.I * u f₂ s)
    (χ := fun s ↦ (v f₁ s : ℂ) + Complex.I * v f₂ s) (a := a) (r := r)
    (fun s hs ↦ (hu hf₁ s hs).ofReal_comp.fun_add ((hu hf₂ s hs).ofReal_comp.const_mul _))
    (fun s hs ↦ ((hv hf₁ hdd₁ s hs).ofReal_comp.fun_add
      ((hv hf₂ hdd₂ s hs).ofReal_comp.const_mul _)).congr_deriv (by rw [hr]; push_cast; ring)) ht
  have hV₀ : ∫ ω, telegraphVelocity c σ T 0 ω ∂P = c * ∫ ω, σ ω ∂P := by
    rw [integral_telegraphVelocity hT hindep hlaw hσm hσT c le_rfl]
    simp
  have h₀ : u f₁ 0 = 1 ∧ u f₂ 0 = 0 ∧ v f₁ 0 = 0 ∧ v f₂ 0 = c * (∫ ω, σ ω ∂P) * ξ := by
    simp [u, v, hd₁, hd₂, f₁, f₂, integral_mul_const, hV₀]
  calc charFun (P.map (telegraphPosition c σ T t)) ξ = (u f₁ t : ℂ) + Complex.I * u f₂ t := by
        simpa [u, f₁, f₂] using
          charFun_map_eq_integral_cos_add (aemeasurable_telegraphPosition hT hσm c t) ξ
    _ = _ := by
        rw [h, h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2, sinhDiv]
        push_cast
        ring

end TauCeti.Probability
