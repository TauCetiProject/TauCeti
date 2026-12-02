/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.OscillatoryIntegral
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.Decay

/-!
# Differentiation and pairing rules for oscillatory integrals

For an amplitude `b(y, ξ)` whose position derivatives have polynomial growth in the frequency,
the oscillatory integral

`I(b) = ∫∫ exp(-i ⟪y, ξ⟫) b(y, ξ) dy dξ`

(`TauCeti.oscillatoryIntegral`) is the limit of its cutoff regularizations, independently of the
cutoff. This file proves the calculus rules with which oscillatory integrals are manipulated.

* **Integration by parts in the position.** If `b'` is the derivative of `b` in the position
  along a direction `v`, then `I(b') = I(i ⟪v, ξ⟫ b)`
  (`TauCeti.oscillatoryIntegral_eq_of_hasLineDerivAt_fst`): a derivative of the amplitude in the
  position is multiplication by the frequency; iterated, it trades position derivatives of the
  amplitude for powers of the frequency. The identity holds slice by slice in the frequency, by
  integration by parts against the phase
  (`TauCeti.integral_exp_smul_eq_of_hasLineDerivAt`).
* **Integration by parts in the frequency.** If `b'` is the derivative of `b` in the frequency
  along `v`, then `I(b') = I(i ⟪y, v⟫ b)` (`TauCeti.oscillatoryIntegral_eq_of_hasLineDerivAt_snd`):
  a derivative of the amplitude in the frequency is multiplication by the position. Here neither
  side need converge absolutely, so the identity is proved for the regularizations
  `∫∫ χ(εξ) exp(-i ⟪y, ξ⟫) b'(y, ξ) dy dξ`, where the derivative of the cutoff contributes an
  error of size `O(ε)`, and passes to the limit `ε → 0`.
* **Pairing with a parameter.** If `b x` is a family of amplitudes depending on a parameter `x`
  in a measure space, with the amplitude estimates of `TauCeti.integrable_integral_exp_smul`
  holding with constants `c x` integrable in `x`, then
  `∫ I(b x) dμ(x) = I(∫ b x dμ(x))` (`TauCeti.integral_oscillatoryIntegral`). For a test
  function `φ` and `b x = φ(x) a x`, this says that the function `x ↦ I(a x)`, paired with `φ`,
  is the oscillatory integral of the paired amplitude `∫ φ(x) a x dx`: integrating in the
  parameter commutes with the oscillatory integral.
* **Differentiation in a parameter.** If `b x` depends differentiably on a parameter `x` in a real
  normed space, with derivative `b' x`, and the amplitude estimates hold for `b x₀`, and for
  `b' x` uniformly for `x` near `x₀`, then `x ↦ I(b x)` is differentiable at `x₀` with derivative
  `I(b' x₀)` (`TauCeti.hasFDerivAt_oscillatoryIntegral`): the oscillatory integral may be
  differentiated under the integral sign.

The amplitude estimates in the last three rules are those under which the oscillatory integral
converges: position derivatives through some order `N > m + dim E`, integrable in the position,
with `∫ ‖b(y, ξ)‖ dy` and `∫ ‖D_y^N b(y, ξ)‖ dy` at most `C ⟨ξ⟩ ^ m`. Under them the position
integral is at most `2 ^ (N + 1) C ⟨ξ⟩ ^ (m - N)`, integrable in the frequency
(`TauCeti.norm_integral_exp_smul_le`), which dominates the frequency integrals.

## Main results

* `TauCeti.integral_exp_smul_eq_of_hasLineDerivAt` and
  `TauCeti.oscillatoryIntegral_eq_of_hasLineDerivAt_fst`: integration by parts in the position.
* `TauCeti.oscillatoryIntegral_eq_of_hasLineDerivAt_snd`: integration by parts in the frequency.
* `TauCeti.integral_oscillatoryIntegral`: integrating the oscillatory integral in a parameter.
* `TauCeti.hasFDerivAt_oscillatoryIntegral`: differentiating it in a parameter.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §7.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §1.
-/

public section

open MeasureTheory Filter Real Module Metric
open scoped RealInnerProductSpace Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-! ### Integration by parts in the position -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The phase `y ↦ exp(-i ⟪y, ξ⟫)` has derivative `-i ⟪v, ξ⟫ exp(-i ⟪y, ξ⟫)` along `v`. -/
private lemma hasLineDerivAt_exp_neg_inner_mul_I (y ξ v : E) :
    HasLineDerivAt ℝ (fun y : E ↦ Complex.exp (-(⟪y, ξ⟫ * Complex.I)))
      (-(⟪v, ξ⟫ * Complex.I) * Complex.exp (-(⟪y, ξ⟫ * Complex.I))) y v := by
  have h : HasDerivAt (fun t : ℝ ↦ -((⟪y, ξ⟫ : ℂ) * Complex.I) + (t : ℂ) * -(⟪v, ξ⟫ * Complex.I))
      (-(⟪v, ξ⟫ * Complex.I)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-((⟪v, ξ⟫ : ℂ) * Complex.I))
      ).const_add (-((⟪y, ξ⟫ : ℂ) * Complex.I))
  have hfun : (fun t : ℝ ↦ Complex.exp (-(⟪y + t • v, ξ⟫ * Complex.I))) =
      fun t : ℝ ↦ Complex.exp (-((⟪y, ξ⟫ : ℂ) * Complex.I) + (t : ℂ) * -(⟪v, ξ⟫ * Complex.I)) := by
    ext t
    rw [inner_add_left, real_inner_smul_left]
    push_cast
    ring_nf
  rw [HasLineDerivAt, hfun]
  convert h.cexp using 1
  simp [mul_comm]

/-- **Integration by parts against the phase.** If `g'` is the derivative of `g` along `v`, and
`g` and `g'` are integrable, then
`∫ exp(-i ⟪y, ξ⟫) g'(y) dy = i ⟪v, ξ⟫ ∫ exp(-i ⟪y, ξ⟫) g(y) dy`. -/
theorem integral_exp_smul_eq_of_hasLineDerivAt {g g' : E → W} {v : E} (hg : Integrable g)
    (hg' : Integrable g') (hgd : ∀ y, HasLineDerivAt ℝ g (g' y) y v) (ξ : E) :
    ∫ y, Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • g' y =
      (⟪v, ξ⟫ * Complex.I) • ∫ y, Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • g y := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ) (μ := volume)
    (f := fun y : E ↦ Complex.exp (-(⟪y, ξ⟫ * Complex.I)))
    (f' := fun y ↦ -(⟪v, ξ⟫ * Complex.I) * Complex.exp (-(⟪y, ξ⟫ * Complex.I)))
    (g := g) (g' := g')
    (by simpa only [ContinuousLinearMap.lsmul_apply, mul_smul, Pi.smul_def] using
      (integrable_exp_neg_inner_smul hg ξ).smul (-(⟪v, ξ⟫ * Complex.I) : ℂ))
    (by simpa only [ContinuousLinearMap.lsmul_apply] using integrable_exp_neg_inner_smul hg' ξ)
    (by simpa only [ContinuousLinearMap.lsmul_apply] using integrable_exp_neg_inner_smul hg ξ)
    (fun y _ ↦ hasLineDerivAt_exp_neg_inner_mul_I y ξ v) (fun y _ ↦ hgd y)
  simp only [ContinuousLinearMap.lsmul_apply, mul_smul, integral_smul] at h
  rw [h, neg_smul, neg_neg]

/-- **Integration by parts in the position for oscillatory integrals.** If `b'(·, ξ)` is the
derivative of `b(·, ξ)` along `v` for every frequency `ξ`, and the position slices of `b` and `b'`
are integrable, then `∫∫ exp(-i ⟪y, ξ⟫) b'(y, ξ) dy dξ = ∫∫ exp(-i ⟪y, ξ⟫) i ⟪v, ξ⟫ b(y, ξ) dy dξ`.
A position derivative of the amplitude is multiplication by `i ⟪v, ξ⟫`. -/
theorem oscillatoryIntegral_eq_of_hasLineDerivAt_fst {b b' : E × E → W} {v : E}
    (hb : ∀ ξ, Integrable fun y ↦ b (y, ξ)) (hb' : ∀ ξ, Integrable fun y ↦ b' (y, ξ))
    (hbd : ∀ y ξ, HasLineDerivAt ℝ (fun y ↦ b (y, ξ)) (b' (y, ξ)) y v) :
    oscillatoryIntegral b' = oscillatoryIntegral fun p ↦ (⟪v, p.2⟫ * Complex.I) • b p := by
  simp only [oscillatoryIntegral_def]
  congr 1 with ξ
  rw [integral_exp_smul_eq_of_hasLineDerivAt (hb ξ) (hb' ξ) (fun y ↦ hbd y ξ) ξ,
    ← integral_smul]
  simp only [smul_comm (⟪v, ξ⟫ * Complex.I : ℂ)]

/-! ### Amplitude estimates -/

section Estimates

variable {m C : ℝ} {N : ℕ}

/-- The order-zero hypothesis of the amplitude estimates makes the position slice integrable. -/
private lemma integrable_of_integrable_iteratedFDeriv_zero {g : E → W}
    (h : Integrable (iteratedFDeriv ℝ 0 g)) : Integrable g := by
  rwa [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.integrable_comp_iff] at h

/-- The frequency weight `⟨ξ⟩ ^ (m - N)` is integrable when `N > m + dim E`. -/
private lemma integrable_one_add_norm_sq_rpow_sub' (hNm : m + finrank ℝ E < N) :
    Integrable fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ ((m - N) / 2) := by
  have hr : (finrank ℝ E : ℝ) < N - m := by linarith
  simpa only [show -((N : ℝ) - m) / 2 = (m - N) / 2 by ring] using
    integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) hr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The phase factor has norm `1`. -/
private lemma norm_exp_neg_inner_mul_I' (y ξ : E) :
    ‖Complex.exp (-(⟪y, ξ⟫ * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The phase factor of the position integral is a continuous function of `(y, ξ)`. -/
private lemma continuous_exp_neg_inner_mul_I :
    Continuous fun p : E × E ↦ Complex.exp (-(⟪p.1, p.2⟫ * Complex.I)) := by
  fun_prop

/-- The position integral of an a.e. strongly measurable amplitude is a.e. strongly measurable in
the frequency. -/
private lemma aestronglyMeasurable_integral_exp_smul {a : E × E → W} (ha : AEStronglyMeasurable a) :
    AEStronglyMeasurable fun ξ ↦ ∫ y, Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • a (y, ξ) := by
  have h : AEStronglyMeasurable (fun p : E × E ↦ Complex.exp (-(⟪p.1, p.2⟫ * Complex.I)) • a p)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact continuous_exp_neg_inner_mul_I.aestronglyMeasurable.smul ha
  exact h.prod_swap.integral_prod_right'

end Estimates

/-! ### Pairing with a parameter -/

section Pairing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {b : X → E × E → W}
  {c : X → ℝ} {m : ℝ} {N : ℕ}

/-- **Integrating an oscillatory integral in a parameter.** Let `b x` be amplitudes depending on a
parameter `x` of an s-finite measure space, jointly strongly measurable, which satisfy the
amplitude estimates with a constant `c x` integrable in `x`: position derivatives below order `N`
differentiable, through order `N` integrable, and `∫ ‖b x (y, ξ)‖ dy` and
`∫ ‖D_y^N b x (y, ξ)‖ dy` at most `c x ⟨ξ⟩ ^ m`, with `N > m + dim E`. Then
`∫ I(b x) dμ(x) = I(∫ b x dμ(x))`. -/
theorem integral_oscillatoryIntegral (hb : StronglyMeasurable (Function.uncurry b))
    (hdiff : ∀ x ξ, ∀ k < N, Differentiable ℝ (iteratedFDeriv ℝ k fun y ↦ b x (y, ξ)))
    (hint : ∀ x ξ, ∀ k ≤ N, Integrable (iteratedFDeriv ℝ k fun y ↦ b x (y, ξ)))
    (h₀ : ∀ x ξ, ∫ y, ‖b x (y, ξ)‖ ≤ c x * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hN : ∀ x ξ, ∫ y, ‖iteratedFDeriv ℝ N (fun y ↦ b x (y, ξ)) y‖ ≤
      c x * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hc : Integrable c μ) (hNm : m + finrank ℝ E < N) :
    ∫ x, oscillatoryIntegral (b x) ∂μ = oscillatoryIntegral fun p ↦ ∫ x, b x p ∂μ := by
  by_cases hW : CompleteSpace W
  swap
  · simp only [oscillatoryIntegral_def, integral_of_not_completeSpace hW]
  have hslice (x : X) (ξ : E) : Integrable fun y ↦ b x (y, ξ) :=
    integrable_of_integrable_iteratedFDeriv_zero (hint x ξ 0 (Nat.zero_le _))
  -- The integrand `exp(-i ⟪y, ξ⟫) b x (y, ξ)`, as a function of `((x, ξ), y)` and of `(x, y)`.
  have hK : StronglyMeasurable fun q : (X × E) × E ↦
      Complex.exp (-(⟪q.2, q.1.2⟫ * Complex.I)) • b q.1.1 (q.2, q.1.2) :=
    (continuous_exp_neg_inner_mul_I.stronglyMeasurable.comp_measurable
        (by fun_prop : Measurable fun q : (X × E) × E ↦ (q.2, q.1.2))).smul
      (hb.comp_measurable (by fun_prop : Measurable fun q : (X × E) × E ↦ (q.1.1, (q.2, q.1.2))))
  have hKξ (ξ : E) : StronglyMeasurable fun q : X × E ↦
      Complex.exp (-(⟪q.2, ξ⟫ * Complex.I)) • b q.1 (q.2, ξ) :=
    hK.comp_measurable (by fun_prop : Measurable fun q : X × E ↦ ((q.1, ξ), q.2))
  -- Fubini in `(x, ξ)`: the position integrals are dominated by `2 ^ (N + 1) c x ⟨ξ⟩ ^ (m - N)`.
  have hG : Integrable (Function.uncurry fun x ξ ↦
      ∫ y, Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • b x (y, ξ)) (μ.prod volume) := by
    refine (((hc.const_mul (2 ^ (N + 1))).mul_prod
      (integrable_one_add_norm_sq_rpow_sub' hNm))).mono'
      (hK.integral_prod_right' (ν := volume)).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    simpa only [Function.uncurry, mul_assoc] using
      norm_integral_exp_smul_le (hdiff q.1) (hint q.1) (h₀ q.1) (hN q.1) q.2
  -- Fubini in `(x, y)` at a fixed frequency `ξ`.
  have hKint (ξ : E) : Integrable (Function.uncurry fun x y ↦
      Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • b x (y, ξ)) (μ.prod volume) := by
    refine (integrable_prod_iff (hKξ ξ).aestronglyMeasurable).2
      ⟨ae_of_all _ fun x ↦ integrable_exp_neg_inner_smul (hslice x ξ) ξ, ?_⟩
    refine (hc.mul_const ((1 + ‖ξ‖ ^ 2) ^ (m / 2))).mono'
      (hKξ ξ).norm.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simpa only [Function.uncurry, norm_smul, norm_exp_neg_inner_mul_I', one_mul] using h₀ x ξ
  simp only [oscillatoryIntegral_def]
  rw [integral_integral_swap hG]
  congr 1 with ξ
  rw [integral_integral_swap (hKint ξ)]
  simp only [integral_smul]

end Pairing

/-! ### Differentiation in a parameter -/

section Parameter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {b : X → E × E → W}
  {b' : X → E × E → X →L[ℝ] W} {x₀ : X} {r m C : ℝ} {N : ℕ}

/-- **Differentiating an oscillatory integral in a parameter.** Let `b x` be amplitudes depending
on a parameter `x` of a real normed space, with derivatives `b' x` in the parameter for `x` in the
ball of radius `r` around `x₀`. Suppose that

* on this ball, `b x` is a.e. strongly measurable with integrable position slices, and `b' x`
  satisfies the amplitude estimates with a constant `C`: position derivatives below order `N`
  differentiable, through order `N` integrable, and the integrals in `y` of `‖b' x (y, ξ)‖` and of
  `‖D_y^N b' x (y, ξ)‖` at most `C ⟨ξ⟩ ^ m`, with `N > m + dim E`;
* `b x₀` satisfies the same amplitude estimates, and `b' x₀` is a.e. strongly measurable;
* the derivatives are dominated in the position: `‖b' x (y, ξ)‖ ≤ g ξ y` on the ball, for an
  integrable `g ξ`.

Then `x ↦ I(b x)` has derivative `I(b' x₀)` at `x₀`. -/
theorem hasFDerivAt_oscillatoryIntegral (hr : 0 < r)
    (hb : ∀ x ∈ ball x₀ r, AEStronglyMeasurable (b x))
    (hbi : ∀ x ∈ ball x₀ r, ∀ ξ, Integrable fun y ↦ b x (y, ξ))
    (hb' : AEStronglyMeasurable (b' x₀))
    (hbd : ∀ x ∈ ball x₀ r, ∀ p, HasFDerivAt (fun x ↦ b x p) (b' x p) x)
    (hdiff : ∀ ξ, ∀ k < N, Differentiable ℝ (iteratedFDeriv ℝ k fun y ↦ b x₀ (y, ξ)))
    (hint : ∀ ξ, ∀ k ≤ N, Integrable (iteratedFDeriv ℝ k fun y ↦ b x₀ (y, ξ)))
    (h₀ : ∀ ξ, ∫ y, ‖b x₀ (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hN : ∀ ξ, ∫ y, ‖iteratedFDeriv ℝ N (fun y ↦ b x₀ (y, ξ)) y‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hdiff' : ∀ x ∈ ball x₀ r, ∀ ξ, ∀ k < N,
      Differentiable ℝ (iteratedFDeriv ℝ k fun y ↦ b' x (y, ξ)))
    (hint' : ∀ x ∈ ball x₀ r, ∀ ξ, ∀ k ≤ N,
      Integrable (iteratedFDeriv ℝ k fun y ↦ b' x (y, ξ)))
    (h₀' : ∀ x ∈ ball x₀ r, ∀ ξ, ∫ y, ‖b' x (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hN' : ∀ x ∈ ball x₀ r, ∀ ξ, ∫ y, ‖iteratedFDeriv ℝ N (fun y ↦ b' x (y, ξ)) y‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    {g : E → E → ℝ} (hg : ∀ ξ, Integrable (g ξ))
    (hbg : ∀ x ∈ ball x₀ r, ∀ y ξ, ‖b' x (y, ξ)‖ ≤ g ξ y) (hNm : m + finrank ℝ E < N) :
    HasFDerivAt (fun x ↦ oscillatoryIntegral (b x)) (oscillatoryIntegral (b' x₀)) x₀ := by
  have hx₀ : x₀ ∈ ball x₀ r := mem_ball_self hr
  have hslice' (x : X) (hx : x ∈ ball x₀ r) (ξ : E) : Integrable fun y ↦ b' x (y, ξ) :=
    integrable_of_integrable_iteratedFDeriv_zero (hint' x hx ξ 0 (Nat.zero_le _))
  -- The position integrals are differentiable in the parameter, at every point of the ball.
  have hinner (ξ : E) (x : X) (hx : x ∈ ball x₀ r) :
      HasFDerivAt (fun x ↦ ∫ y, Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • b x (y, ξ))
        (∫ y, Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • b' x (y, ξ)) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := g ξ) (isOpen_ball.mem_nhds hx)
      (eventually_of_mem (isOpen_ball.mem_nhds hx) fun x' hx' ↦
        (integrable_exp_neg_inner_smul (hbi x' hx' ξ) ξ).aestronglyMeasurable)
      (integrable_exp_neg_inner_smul (hbi x hx ξ) ξ)
      (integrable_exp_neg_inner_smul (hslice' x hx ξ) ξ).aestronglyMeasurable
      (ae_of_all _ fun y x' hx' ↦ by
        rw [norm_smul, norm_exp_neg_inner_mul_I', one_mul]
        exact hbg x' hx' y ξ)
      (hg ξ)
      (ae_of_all _ fun y x' hx' ↦ (hbd x' hx' (y, ξ)).const_smul _)
  simp only [oscillatoryIntegral_def]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun ξ ↦ 2 ^ (N + 1) * C * (1 + ‖ξ‖ ^ 2) ^ ((m - N) / 2))
    (isOpen_ball.mem_nhds hx₀)
    (eventually_of_mem (isOpen_ball.mem_nhds hx₀) fun x hx ↦
      aestronglyMeasurable_integral_exp_smul (hb x hx))
    (integrable_integral_exp_smul (hb x₀ hx₀) hdiff hint h₀ hN hNm)
    (aestronglyMeasurable_integral_exp_smul hb')
    (ae_of_all _ fun ξ x hx ↦ norm_integral_exp_smul_le (hdiff' x hx) (hint' x hx) (h₀' x hx)
      (hN' x hx) ξ)
    ((integrable_one_add_norm_sq_rpow_sub' hNm).const_mul _)
    (ae_of_all _ fun ξ x hx ↦ hinner ξ x hx)

end Parameter

/-! ### Integration by parts in the frequency -/

section Frequency

variable {m C : ℝ} {N : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The regularized phase `ξ ↦ χ(εξ) exp(-i ⟪y, ξ⟫)` has derivative
`ε χ'(εξ) v exp(-i ⟪y, ξ⟫) - i ⟪y, v⟫ χ(εξ) exp(-i ⟪y, ξ⟫)` along `v`. -/
private lemma hasLineDerivAt_cutoff_mul_exp {χ : E → ℂ} {χ' : E → E →L[ℝ] ℂ}
    (hχ : ∀ ζ, HasFDerivAt χ (χ' ζ) ζ) (ε : ℝ) (y ξ v : E) :
    HasLineDerivAt ℝ (fun ξ ↦ χ (ε • ξ) * Complex.exp (-(⟪y, ξ⟫ * Complex.I)))
      (ε * χ' (ε • ξ) v * Complex.exp (-(⟪y, ξ⟫ * Complex.I)) +
        χ (ε • ξ) * (-(⟪y, v⟫ * Complex.I) * Complex.exp (-(⟪y, ξ⟫ * Complex.I)))) ξ v := by
  have h₁ : HasLineDerivAt ℝ (fun ξ ↦ χ (ε • ξ)) (ε * χ' (ε • ξ) v) ξ v := by
    have h := ((hχ (ε • ξ)).comp ξ ((hasFDerivAt_id ξ).const_smul ε)).hasLineDerivAt v
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, Complex.real_smul] at h
    exact h
  have h₂ : HasLineDerivAt ℝ (fun ξ : E ↦ Complex.exp (-(⟪y, ξ⟫ * Complex.I)))
      (-(⟪y, v⟫ * Complex.I) * Complex.exp (-(⟪y, ξ⟫ * Complex.I))) ξ v := by
    simpa only [real_inner_comm y] using hasLineDerivAt_exp_neg_inner_mul_I ξ y v
  unfold HasLineDerivAt at h₁ h₂ ⊢
  convert h₁.mul h₂ using 1
  simp

/-- **Integration by parts in the frequency, at a fixed position.** For a cutoff `χ` and its
derivative `χ'`, both compactly supported, and `ε ≠ 0`,
`∫ χ(εξ) exp(-i ⟪y, ξ⟫) g'(ξ) dξ = i ⟪y, v⟫ ∫ χ(εξ) exp(-i ⟪y, ξ⟫) g(ξ) dξ
  - ε ∫ χ'(εξ) v exp(-i ⟪y, ξ⟫) g(ξ) dξ` when `g'` is the continuous derivative of the
continuous function `g` along `v`. -/
private lemma integral_cutoff_smul_eq_of_hasLineDerivAt {g g' : E → W} {v y : E}
    (hg : Continuous g) (hg' : Continuous g') (hgd : ∀ ξ, HasLineDerivAt ℝ g (g' ξ) ξ v)
    {χ : E → ℂ} {χ' : E → E →L[ℝ] ℂ} (hχ : ∀ ζ, HasFDerivAt χ (χ' ζ) ζ) (hχc : Continuous χ)
    (hχs : HasCompactSupport χ) (hχ'c : Continuous fun ζ ↦ χ' ζ v)
    (hχ's : HasCompactSupport fun ζ ↦ χ' ζ v) {ε : ℝ} (hε : ε ≠ 0) :
    ∫ ξ, χ (ε • ξ) • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • g' ξ =
      (⟪y, v⟫ * Complex.I) • (∫ ξ, χ (ε • ξ) • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • g ξ) -
        (ε : ℂ) • ∫ ξ, χ' (ε • ξ) v • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • g ξ := by
  have hφ : Continuous fun ξ : E ↦ Complex.exp (-(⟪y, ξ⟫ * Complex.I)) := by fun_prop
  have hχε : HasCompactSupport fun ξ : E ↦ χ (ε • ξ) := hχs.comp_smul hε
  have hχ'ε : HasCompactSupport fun ξ : E ↦ χ' (ε • ξ) v := hχ's.comp_smul hε
  have hχεc : Continuous fun ξ : E ↦ χ (ε • ξ) := hχc.comp (continuous_const_smul ε)
  have hχ'εc : Continuous fun ξ : E ↦ χ' (ε • ξ) v := hχ'c.comp (continuous_const_smul ε)
  have hint (k : E → W) (hk : Continuous k) {a : E → ℂ} (ha : Continuous a)
      (has : HasCompactSupport a) :
      Integrable fun ξ ↦ a ξ • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • k ξ :=
    ((ha.smul (hφ.smul hk))).integrable_of_hasCompactSupport has.smul_right
  set c : ℂ := -(⟪y, v⟫ * Complex.I)
  have I₁ : Integrable fun ξ ↦ (ε : ℂ) • χ' (ε • ξ) v • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • g ξ :=
    (hint g hg hχ'εc hχ'ε).smul (ε : ℂ)
  have I₂ : Integrable fun ξ ↦ χ (ε • ξ) • c • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • g ξ :=
    (hint (fun ξ ↦ c • g ξ) (hg.const_smul c) hχεc hχε).congr (ae_of_all _ fun ξ ↦ by
      simp only [smul_comm (Complex.exp (-(⟪y, ξ⟫ * Complex.I))) c (g ξ)])
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ) (μ := volume)
    (f := fun ξ ↦ χ (ε • ξ) * Complex.exp (-(⟪y, ξ⟫ * Complex.I)))
    (f' := fun ξ ↦ ε * χ' (ε • ξ) v * Complex.exp (-(⟪y, ξ⟫ * Complex.I)) +
        χ (ε • ξ) * (c * Complex.exp (-(⟪y, ξ⟫ * Complex.I))))
    (g := g) (g' := g')
    (by
      simpa only [ContinuousLinearMap.lsmul_apply, add_smul, mul_smul, Pi.add_def] using I₁.add I₂)
    (by simpa only [ContinuousLinearMap.lsmul_apply, mul_smul] using hint g' hg' hχεc hχε)
    (by simpa only [ContinuousLinearMap.lsmul_apply, mul_smul] using hint g hg hχεc hχε)
    (fun ξ _ ↦ hasLineDerivAt_cutoff_mul_exp hχ ε y ξ v) (fun ξ _ ↦ hgd ξ)
  simp only [ContinuousLinearMap.lsmul_apply, add_smul, mul_smul] at h
  have e₂ : ∫ ξ, χ (ε • ξ) • c • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • g ξ =
      c • ∫ ξ, χ (ε • ξ) • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • g ξ := by
    rw [← integral_smul]
    congr 1 with ξ
    exact smul_comm _ _ _
  rw [h, integral_add I₁ I₂, integral_smul, e₂, neg_add, neg_smul, neg_neg, sub_eq_neg_add]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth compactly supported cutoff `χ` with `χ 0 = 1`, with its derivative `χ'`, whose
derivative `χ'(·) v` along `v` is again continuous and compactly supported. -/
private lemma exists_cutoff (v : E) :
    ∃ (χ : E → ℂ) (χ' : E → E →L[ℝ] ℂ), (∀ ζ, HasFDerivAt χ (χ' ζ) ζ) ∧ Continuous χ ∧
      HasCompactSupport χ ∧ χ 0 = 1 ∧ Continuous (fun ζ ↦ χ' ζ v) ∧
      HasCompactSupport (fun ζ ↦ χ' ζ v) := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf1 : ContDiff ℝ 1 f := f.contDiff
  refine ⟨fun ζ ↦ (f ζ : ℂ), fun ζ ↦ Complex.ofRealCLM.comp (fderiv ℝ f ζ),
    fun ζ ↦ Complex.ofRealCLM.hasFDerivAt.comp ζ ((hf1.differentiable one_ne_zero) ζ).hasFDerivAt,
    Complex.continuous_ofReal.comp f.continuous,
    f.hasCompactSupport.comp_left Complex.ofReal_zero, ?_,
    Complex.continuous_ofReal.comp ((hf1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const),
    (f.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v).comp_left Complex.ofReal_zero⟩
  simp [f.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))]

variable {χ : E → ℂ} {χ' : E → E →L[ℝ] ℂ}

/-- **Integration by parts in the frequency for the regularizations.** With a cutoff `χ` as in
`exists_cutoff` and `ε ≠ 0`, the regularized double integral of `b'` is that of `i ⟪y, v⟫ b`,
minus `ε` times the regularized double integral of `b` with the cutoff `χ'(·) v`. -/
private lemma integral_cutoff_smul_eq_sub_of_hasLineDerivAt_snd {b b' : E × E → W} {v : E}
    (hb : Continuous b) (hb' : Continuous b')
    (hbd : ∀ y ξ, HasLineDerivAt ℝ (fun ξ ↦ b (y, ξ)) (b' (y, ξ)) ξ v)
    (hbi : ∀ ξ, Integrable fun y ↦ b (y, ξ)) (hb'i : ∀ ξ, Integrable fun y ↦ b' (y, ξ))
    (hbvi : ∀ ξ, Integrable fun y ↦ (⟪y, v⟫ * Complex.I) • b (y, ξ))
    (h₀ : ∀ ξ, ∫ y, ‖b (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (h₀' : ∀ ξ, ∫ y, ‖b' (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (h₀v : ∀ ξ, ∫ y, ‖(⟪y, v⟫ * Complex.I) • b (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hχ : ∀ ζ, HasFDerivAt χ (χ' ζ) ζ) (hχc : Continuous χ) (hχs : HasCompactSupport χ)
    (hψc : Continuous fun ζ ↦ χ' ζ v) (hψs : HasCompactSupport fun ζ ↦ χ' ζ v) {ε : ℝ}
    (hε : ε ≠ 0) :
    ∫ p : E × E, χ (ε • p.2) • Complex.exp (-(⟪p.1, p.2⟫ * Complex.I)) • b' p =
      (∫ p : E × E, χ (ε • p.2) • Complex.exp (-(⟪p.1, p.2⟫ * Complex.I)) •
        (⟪p.1, v⟫ * Complex.I) • b p) -
        (ε : ℂ) • ∫ p : E × E, χ' (ε • p.2) v • Complex.exp (-(⟪p.1, p.2⟫ * Complex.I)) • b p := by
  set bv : E × E → W := fun p ↦ (⟪p.1, v⟫ * Complex.I) • b p
  have h₁ := Measure.volume_eq_prod E E ▸
    integrable_cutoff_smul hb'.aestronglyMeasurable hb'i h₀' hχc hχs hε
  have h₂ := Measure.volume_eq_prod E E ▸
    integrable_cutoff_smul (b := bv) (by fun_prop : Continuous bv).aestronglyMeasurable hbvi h₀v
      hχc hχs hε
  have h₃ := Measure.volume_eq_prod E E ▸
    integrable_cutoff_smul hb.aestronglyMeasurable hbi h₀ hψc hψs hε
  have h₂' : Integrable fun y : E ↦
      ∫ ξ, χ (ε • ξ) • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • bv (y, ξ) :=
    h₂.integral_prod_left
  have h₃' : Integrable fun y : E ↦
      (ε : ℂ) • ∫ ξ, χ' (ε • ξ) v • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • b (y, ξ) :=
    h₃.integral_prod_left.smul (ε : ℂ)
  calc ∫ p : E × E, χ (ε • p.2) • Complex.exp (-(⟪p.1, p.2⟫ * Complex.I)) • b' p
      = ∫ y, ∫ ξ, χ (ε • ξ) • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • b' (y, ξ) := by
        rw [Measure.volume_eq_prod, integral_prod _ h₁]
    _ = ∫ y, ((∫ ξ, χ (ε • ξ) • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • bv (y, ξ)) -
          (ε : ℂ) • ∫ ξ, χ' (ε • ξ) v • Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • b (y, ξ)) := by
        congr 1 with y
        rw [integral_cutoff_smul_eq_of_hasLineDerivAt (y := y) (g := fun ξ ↦ b (y, ξ))
          (g' := fun ξ ↦ b' (y, ξ)) (by fun_prop) (by fun_prop) (hbd y) hχ hχc hχs hψc hψs hε,
          ← integral_smul]
        congr 2 with ξ
        simp only [bv]
        rw [smul_comm (Complex.exp _) (⟪y, v⟫ * Complex.I : ℂ),
          smul_comm (χ (ε • ξ)) (⟪y, v⟫ * Complex.I : ℂ)]
    _ = _ := by
        rw [integral_sub h₂' h₃', integral_smul, Measure.volume_eq_prod, integral_prod _ h₂,
          integral_prod _ h₃]

/-- The regularized double integral with a bounded cutoff `ψ` is bounded by
`sup ‖ψ‖ ∫ ‖∫ exp(-i ⟪y, ξ⟫) b(y, ξ) dy‖ dξ`, uniformly in `ε ≠ 0`. -/
private lemma norm_integral_cutoff_smul_le {b : E × E → W} (hb : AEStronglyMeasurable b)
    (hbi : ∀ ξ, Integrable fun y ↦ b (y, ξ))
    (h₀ : ∀ ξ, ∫ y, ‖b (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) {ψ : E → ℂ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) {M : ℝ} (hM : ∀ ζ, ‖ψ ζ‖ ≤ M)
    (hF : Integrable fun ξ ↦ ∫ y, Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • b (y, ξ)) {ε : ℝ}
    (hε : ε ≠ 0) :
    ‖∫ p : E × E, ψ (ε • p.2) • Complex.exp (-(⟪p.1, p.2⟫ * Complex.I)) • b p‖ ≤
      M * ∫ ξ, ‖∫ y, Complex.exp (-(⟪y, ξ⟫ * Complex.I)) • b (y, ξ)‖ := by
  have h := Measure.volume_eq_prod E E ▸ integrable_cutoff_smul hb hbi h₀ hψ hψs hε
  rw [Measure.volume_eq_prod, integral_prod_symm _ h, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hF.norm.const_mul M) (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [integral_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-- **Integration by parts in the frequency for oscillatory integrals.** Let `b` and `b'` be
continuous amplitudes, with `b'(y, ·)` the derivative of `b(y, ·)` along `v` for every position
`y`. If `b`, `b'` and the amplitude `i ⟪y, v⟫ b(y, ξ)` satisfy the amplitude estimates (position
derivatives below order `N` differentiable, through order `N` integrable, and the integrals in
`y` of the norms of the amplitude and of its `N`-th position derivative at most `C ⟨ξ⟩ ^ m`, with
`N > m + dim E`), then
`∫∫ exp(-i ⟪y, ξ⟫) b'(y, ξ) dy dξ = ∫∫ exp(-i ⟪y, ξ⟫) i ⟪y, v⟫ b(y, ξ) dy dξ`.
A frequency derivative of the amplitude is multiplication by `i ⟪y, v⟫`.

Neither side is an absolutely convergent double integral in general; the identity is proved for
the regularizations by a cutoff `χ(εξ)`, where the derivative of the cutoff contributes a term of
size `O(ε)`, and passes to the limit `ε → 0`. -/
theorem oscillatoryIntegral_eq_of_hasLineDerivAt_snd {b b' : E × E → W} {v : E}
    (hb : Continuous b) (hb' : Continuous b')
    (hbd : ∀ y ξ, HasLineDerivAt ℝ (fun ξ ↦ b (y, ξ)) (b' (y, ξ)) ξ v)
    (hdiff : ∀ ξ, ∀ k < N, Differentiable ℝ (iteratedFDeriv ℝ k fun y ↦ b (y, ξ)))
    (hint : ∀ ξ, ∀ k ≤ N, Integrable (iteratedFDeriv ℝ k fun y ↦ b (y, ξ)))
    (h₀ : ∀ ξ, ∫ y, ‖b (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hN : ∀ ξ, ∫ y, ‖iteratedFDeriv ℝ N (fun y ↦ b (y, ξ)) y‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hdiff' : ∀ ξ, ∀ k < N, Differentiable ℝ (iteratedFDeriv ℝ k fun y ↦ b' (y, ξ)))
    (hint' : ∀ ξ, ∀ k ≤ N, Integrable (iteratedFDeriv ℝ k fun y ↦ b' (y, ξ)))
    (h₀' : ∀ ξ, ∫ y, ‖b' (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hN' : ∀ ξ, ∫ y, ‖iteratedFDeriv ℝ N (fun y ↦ b' (y, ξ)) y‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hdiffv : ∀ ξ, ∀ k < N, Differentiable ℝ
      (iteratedFDeriv ℝ k fun y ↦ (⟪y, v⟫ * Complex.I) • b (y, ξ)))
    (hintv : ∀ ξ, ∀ k ≤ N,
      Integrable (iteratedFDeriv ℝ k fun y ↦ (⟪y, v⟫ * Complex.I) • b (y, ξ)))
    (h₀v : ∀ ξ, ∫ y, ‖(⟪y, v⟫ * Complex.I) • b (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hNv : ∀ ξ, ∫ y, ‖iteratedFDeriv ℝ N (fun y ↦ (⟪y, v⟫ * Complex.I) • b (y, ξ)) y‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (hNm : m + finrank ℝ E < N) :
    oscillatoryIntegral b' = oscillatoryIntegral fun p ↦ (⟪p.1, v⟫ * Complex.I) • b p := by
  by_cases hW : CompleteSpace W
  swap
  · simp only [oscillatoryIntegral_def, integral_of_not_completeSpace hW]
  have hslice {a : E × E → W} (ha : ∀ ξ, ∀ k ≤ N, Integrable (iteratedFDeriv ℝ k fun y ↦ a (y, ξ)))
      (ξ : E) : Integrable fun y ↦ a (y, ξ) :=
    integrable_of_integrable_iteratedFDeriv_zero (ha ξ 0 (Nat.zero_le _))
  obtain ⟨χ, χ', hχ, hχc, hχs, hχ0, hψc, hψs⟩ := exists_cutoff v
  obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hψs
  -- The regularizations of `b'` and of `i ⟪y, v⟫ b` converge to their oscillatory integrals, and
  -- the term carrying the derivative of the cutoff is `O(ε)`.
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℝ)) (norm ∘ fun ε : ℝ ↦
      ∫ p : E × E, χ' (ε • p.2) v • Complex.exp (-(⟪p.1, p.2⟫ * Complex.I)) • b p) :=
    isBoundedUnder_of_eventually_le (eventually_nhdsWithin_of_forall fun ε hε ↦
      norm_integral_cutoff_smul_le hb.aestronglyMeasurable (hslice hint) h₀ hψc hψs hM
        (integrable_integral_exp_smul hb.aestronglyMeasurable hdiff hint h₀ hN hNm) hε)
  have hε : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_integral_cutoff_smul_oscillatoryIntegral
    (by fun_prop : Continuous fun p : E × E ↦ (⟪p.1, v⟫ * Complex.I) • b p).aestronglyMeasurable
    hdiffv hintv h₀v hNv hNm hχc hχs hχ0).sub (hε.zero_smul_isBoundedUnder_le hbdd)
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique (tendsto_integral_cutoff_smul_oscillatoryIntegral
    hb'.aestronglyMeasurable hdiff' hint' h₀' hN' hNm hχc hχs hχ0)
    (hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦
      (integral_cutoff_smul_eq_sub_of_hasLineDerivAt_snd hb hb' hbd (hslice hint) (hslice hint')
        (hslice (a := fun p ↦ (⟪p.1, v⟫ * Complex.I) • b p) hintv) h₀ h₀' h₀v hχ hχc hχs hψc
        hψs hε).symm))

end Frequency

end TauCeti
