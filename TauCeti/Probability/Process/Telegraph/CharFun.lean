/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.Process.Telegraph.RandomSign
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.ODE.SecondOrder.ConstantCoefficients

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
`φ'' + 2a φ' + c² ξ² φ = 0`, with `φ(0) = 1` and `φ′(0) = i c ξ E[σ]`. The formula is the solution
of this equation (`TauCeti.secondOrder_const_eq_of_hasDerivWithinAt`).

## References

* A. D. Kolesnik, *The explicit probability distribution of the sum of two telegraph processes*,
  arXiv:1402.6866v1, Section 2, equation (2.12), for the symmetric initial sign.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0} {σ : Ω → ℝ}

private theorem deriv_cos_const_mul (ξ : ℝ) :
    deriv (fun y ↦ Real.cos (ξ * y)) = fun y ↦ -ξ * Real.sin (ξ * y) :=
  deriv_eq fun y ↦ ((hasDerivAt_const_mul ξ).cos).congr_deriv (by ring)

private theorem deriv_sin_const_mul (ξ : ℝ) :
    deriv (fun y ↦ Real.sin (ξ * y)) = fun y ↦ ξ * Real.cos (ξ * y) :=
  deriv_eq fun y ↦ ((hasDerivAt_const_mul ξ).sin).congr_deriv (by ring)

private theorem deriv_deriv_cos_const_mul (ξ : ℝ) :
    deriv (deriv fun y ↦ Real.cos (ξ * y)) = fun y ↦ -ξ ^ 2 * Real.cos (ξ * y) := by
  rw [deriv_cos_const_mul]
  exact deriv_eq fun y ↦ (((hasDerivAt_const_mul ξ).sin).const_mul (-ξ)).congr_deriv (by ring)

private theorem deriv_deriv_sin_const_mul (ξ : ℝ) :
    deriv (deriv fun y ↦ Real.sin (ξ * y)) = fun y ↦ -ξ ^ 2 * Real.sin (ξ * y) := by
  rw [deriv_sin_const_mul]
  exact deriv_eq fun y ↦ (((hasDerivAt_const_mul ξ).cos).const_mul ξ).congr_deriv (by ring)

/-- **The characteristic function of the telegraph process.** Let the holding times be independent
with exponential law of rate `a`, and let the initial sign `σ = ±1` be independent of them. For
`t ≥ 0`, real `ξ` and complex `r` with `r² = a² - c² ξ²`, the characteristic function of the
position at time `t` is `e^(-at) (cosh (r t) + (a + i c ξ E[σ]) S)` at `ξ`, where
`S = sinh (r t) / r` for `r ≠ 0` and `S = t` for `r = 0`. -/
theorem charFun_map_telegraphPosition (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) (hσm : AEMeasurable σ P)
    (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1) (hσT : IndepFun σ (fun ω n ↦ T n ω) P) (c ξ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) {r : ℂ} (hr : r ^ 2 = (a : ℂ) ^ 2 - (c : ℂ) ^ 2 * (ξ : ℂ) ^ 2) :
    charFun (P.map (telegraphPosition c σ T t)) ξ =
      Complex.exp (-(a * t)) * (Complex.cosh (r * t) +
        (a + Complex.I * c * ξ * (∫ ω, σ ω ∂P : ℝ)) *
          if r = 0 then (t : ℂ) else Complex.sinh (r * t) / r) := by
  have := hindep.isProbabilityMeasure
  have hT (n : ℕ) : AEMeasurable (T n) P :=
    aemeasurable_coe_nnreal_real_iff.1 (hlaw n).aemeasurable
  have hσ₁ : ∀ᵐ ω ∂P, |σ ω| ≤ 1 := hσ.mono fun ω h ↦ by rcases h with h | h <;> simp [h]
  let f₁ : ℝ → ℝ := fun y ↦ Real.cos (ξ * y)
  let f₂ : ℝ → ℝ := fun y ↦ Real.sin (ξ * y)
  have hf₁ : ContDiff ℝ 2 f₁ := by fun_prop
  have hf₂ : ContDiff ℝ 2 f₂ := by fun_prop
  have hd₁ : deriv f₁ = fun y ↦ -ξ * f₂ y := deriv_cos_const_mul ξ
  have hd₂ : deriv f₂ = fun y ↦ ξ * f₁ y := deriv_sin_const_mul ξ
  -- The expectations of a test function and of the velocity times its derivative.
  let u (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ ω, f (0 + telegraphPosition c σ T s ω) ∂P
  let v (f : ℝ → ℝ) (s : ℝ) : ℝ :=
    ∫ ω, telegraphVelocity c σ T s ω * deriv f (0 + telegraphPosition c σ T s ω) ∂P
  have hu {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) : HasDerivAt (u f) (v f s) s :=
    hasDerivAt_time_integral_comp_telegraphPosition hindep hlaw hσm hσ₁ hf.of_succ c 0 s
  have hv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hdd : deriv (deriv f) = fun y ↦ -ξ ^ 2 * f y) (s : ℝ) :
      HasDerivWithinAt (v f) (-(c ^ 2 * ξ ^ 2) * u f s - 2 * a * v f s) (Ici 0) s := by
    refine (hasDerivWithinAt_telegraph_equation hindep hlaw hσm hσ hσT hf c 0 s).congr_deriv ?_
    simp only [hdd, integral_const_mul, u, v]
    ring
  have hdd₁ : deriv (deriv f₁) = fun y ↦ -ξ ^ 2 * f₁ y := deriv_deriv_cos_const_mul ξ
  have hdd₂ : deriv (deriv f₂) = fun y ↦ -ξ ^ 2 * f₂ y := deriv_deriv_sin_const_mul ξ
  have h := secondOrder_const_eq_of_hasDerivWithinAt
    (φ := fun s ↦ (u f₁ s : ℂ) + Complex.I * u f₂ s)
    (χ := fun s ↦ (v f₁ s : ℂ) + Complex.I * v f₂ s) (a := a) (r := r)
    (fun s _ ↦ ((hu hf₁ s).ofReal_comp.fun_add
      ((hu hf₂ s).ofReal_comp.const_mul _)).hasDerivWithinAt)
    (fun s _ ↦ ((hv hf₁ hdd₁ s).ofReal_comp.fun_add
      ((hv hf₂ hdd₂ s).ofReal_comp.const_mul _)).congr_deriv (by rw [hr]; push_cast; ring)) ht
  have hv₀ {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : v f 0 = c * (∫ ω, σ ω ∂P) * deriv f 0 :=
    (hu hf 0).unique
      (hasDerivAt_time_integral_comp_telegraphPosition_zero hindep hlaw hσm hσ₁ hf.of_succ c 0)
  have h₀ : u f₁ 0 = 1 ∧ u f₂ 0 = 0 ∧ v f₁ 0 = 0 ∧ v f₂ 0 = c * (∫ ω, σ ω ∂P) * ξ := by
    simp [u, hv₀ hf₁, hv₀ hf₂, hd₁, hd₂, f₁, f₂]
  have hX : AEMeasurable (telegraphPosition c σ T t) P := by fun_prop
  have hre : (charFun (P.map (telegraphPosition c σ T t)) ξ).re = u f₁ t := by
    rw [← integral_cos_mul_eq_re_charFun, integral_map hX (by fun_prop)]
    simp [u, f₁]
  have him : (charFun (P.map (telegraphPosition c σ T t)) ξ).im = u f₂ t := by
    rw [← integral_sin_mul_eq_im_charFun, integral_map hX (by fun_prop)]
    simp [u, f₂]
  calc charFun (P.map (telegraphPosition c σ T t)) ξ = (u f₁ t : ℂ) + Complex.I * u f₂ t := by
        rw [← hre, ← him, mul_comm, Complex.re_add_im]
    _ = _ := by
        rw [h, h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2]
        push_cast
        ring

end TauCeti.Probability
