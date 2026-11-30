/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Kernel
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.BallAverage
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The Biot–Savart law in every dimension

Let `E` be a finite-dimensional real inner product space of dimension `d`. A velocity field is
recovered from its vorticity tensor `Ω = ∇u - (∇u)†` by convolution with the divergence kernel
`G x = x / (d μ(B(0, 1)) ‖x‖ᵈ)` (`TauCeti.divergenceKernel`):

`u x = ∫ Ω y (G (x - y)) dy` for almost every `x`,

whenever `u ∈ Lᵖ` for some `1 ≤ p < ∞`, `u` is solenoidal, and `Ω` is integrable. The operator
`Ω y` is applied to the vector `G (x - y)`, so the right-hand side is the convolution of `Ω` and
`G` for the evaluation pairing. In an oriented plane `Ω = ω J` with the quarter turn `J`, and in
three dimensions `Ω h = ω × h`; these give the classical laws with the kernels
`J x / (2π ‖x‖²)` and `x / (4π ‖x‖³)`.

Some decay of `u` is needed: a nonzero constant field is solenoidal with `Ω = 0`, and it is
excluded because `p < ∞`.

## Main results

* `TauCeti.IsSolenoidalOn.ae_eq_convolution_divergenceKernel`: the law for a field whose
  vorticity is an integrable function in the sense of distributions, with no weak derivative.
* `TauCeti.HasWeakFDerivOn.ae_eq_convolution_divergenceKernel`: the law for a field with a weak
  derivative `U` and vorticity `U - U†`.

## The argument

Let `φ` be a test function and `W = φ ⋆ G`. Its derivative is symmetric with trace `φ`, and
`W = O(‖y‖ ^ (1 - d))` at infinity. Since `G` is odd, pairing the right-hand side of the law with
`φ` gives `-∫ Ω W`, so the claim is `∫ ⟪Ω W, e⟫ = -∫ φ ⟪u, e⟫` for every vector `e`. If `W` had
compact support, integration by parts would give

`∫ ⟪Ω W, e⟫ = ∫ ⟪u, DW e⟫ - ∫ (tr DW) ⟪u, e⟫`,

where `DW e = ∇⟪W, e⟫` by symmetry, so the first term vanishes because `u` is solenoidal. In
general, this is applied to `χ W` for a cutoff `χ` at scale `r`. The remaining terms are at most
a multiple of `∫ ‖Dχ‖ ‖W‖ ‖u‖`. On the shell `r < ‖x‖ ≤ 2 r` the factor `‖Dχ‖ ‖W‖` is
`O(r ^ (-d))`, so they are bounded by the average of `‖u‖` over a ball of radius `3 r`, which
tends to zero as `r → ∞` because `u ∈ Lᵖ` with `p < ∞`.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Propositions 2.1 and 2.16 (the laws in two and three dimensions, for smooth
  decaying vorticity).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped Convolution ContDiff Distributions ENNReal Gradient InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {u : E → E} {A : E → E →L[ℝ] E}

/-- The distributional identity `⟪A a, b⟫ = ∂_a ⟪u, b⟫ - ∂_b ⟪u, a⟫` for the vorticity, tested
against a vector field instead of a scalar function. -/
private theorem integral_inner_apply_testField
    (hu : LocallyIntegrable u μ) (hA : LocallyIntegrable A μ)
    (hcurl : ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (a b : E), ∫ x, φ x * ⟪A x a, b⟫_ℝ ∂μ =
      ∫ x, (fderiv ℝ φ x b * ⟪u x, a⟫_ℝ - fderiv ℝ φ x a * ⟪u x, b⟫_ℝ) ∂μ)
    (Φ : 𝓓((⊤ : Opens E), E)) (e : E) :
    ∫ x, ⟪A x (Φ x), e⟫_ℝ ∂μ = ∫ x, (⟪u x, fderiv ℝ Φ x e⟫_ℝ -
      LinearMap.trace ℝ E (fderiv ℝ Φ x) * ⟪u x, e⟫_ℝ) ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  set φ : Fin (finrank ℝ E) → 𝓓((⊤ : Opens E), ℝ) :=
    fun i ↦ TestFunction.postcompCLM (innerSL ℝ (b i)) Φ
  have hφ (i) (x : E) : φ i x = ⟪b i, Φ x⟫_ℝ := by simp [φ]
  have hdφ (i) (x w : E) : fderiv ℝ (φ i) x w = ⟪b i, fderiv ℝ Φ x w⟫_ℝ := by
    have hΦ : DifferentiableAt ℝ Φ x := Φ.contDiff.differentiable (by simp) x
    have : (φ i : E → ℝ) = innerSL ℝ (b i) ∘ Φ := funext fun x ↦ by simp [φ]
    rw [this, ((innerSL ℝ (b i)).hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv]
    simp
  have hint₁ (i) : Integrable (fun x ↦ φ i x * ⟪A x (b i), e⟫_ℝ) μ := by
    have hAi : LocallyIntegrable (fun x ↦ ⟪A x (b i), e⟫_ℝ) μ := by
      refine LocallyIntegrable.inner_const (𝕜 := ℝ) (locallyIntegrableOn_univ.1 ?_) e
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ E (b i)).locallyIntegrableOn_comp
          (hA.locallyIntegrableOn univ)
    exact hAi.integrable_smul_left_of_hasCompactSupport (φ i).continuous (φ i).hasCompactSupport
  have hD (i) (v w : E) : Integrable (fun x ↦ fderiv ℝ (φ i) x v * ⟪u x, w⟫_ℝ) μ :=
    (hu.inner_const (𝕜 := ℝ) w).integrable_smul_left_of_hasCompactSupport
      ((((φ i).contDiff.of_le (by simp) : ContDiff ℝ 1 (φ i)).continuous_fderiv
        one_ne_zero).clm_apply continuous_const)
      ((φ i).hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  have hint₂ (i) : Integrable (fun x ↦ fderiv ℝ (φ i) x e * ⟪u x, b i⟫_ℝ -
      fderiv ℝ (φ i) x (b i) * ⟪u x, e⟫_ℝ) μ := (hD i e (b i)).sub (hD i (b i) e)
  calc ∫ x, ⟪A x (Φ x), e⟫_ℝ ∂μ = ∫ x, ∑ i, φ i x * ⟪A x (b i), e⟫_ℝ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        conv_lhs => rw [← b.sum_repr' (Φ x)]
        simp [hφ, sum_inner, real_inner_smul_left]
    _ = ∫ x, ∑ i, (fderiv ℝ (φ i) x e * ⟪u x, b i⟫_ℝ -
          fderiv ℝ (φ i) x (b i) * ⟪u x, e⟫_ℝ) ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ hint₁ i,
          integral_finsetSum _ fun i _ ↦ hint₂ i]
        exact Finset.sum_congr rfl fun i _ ↦ hcurl (φ i) (b i) e
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, LinearMap.trace_eq_sum_inner _ b]
        simp only [hdφ, ContinuousLinearMap.coe_coe, mul_comm ⟪b _, fderiv ℝ Φ x e⟫_ℝ,
          b.sum_inner_mul_inner]

variable [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The terms left over by the cutoff are at most `3 ‖e‖ ‖Dχ‖ ‖W‖ ‖u‖`. -/
private theorem norm_cutoff_terms_le (L : E →L[ℝ] ℝ) (e u W : E) :
    ‖L e * ⟪u, W⟫_ℝ - L W * ⟪u, e⟫_ℝ - ⟪W, e⟫_ℝ * L u‖ ≤ 3 * ‖e‖ * (‖L‖ * ‖W‖ * ‖u‖) := by
  have h (v w z : E) : ‖L v * ⟪w, z⟫_ℝ‖ ≤ ‖L‖ * ‖v‖ * (‖w‖ * ‖z‖) := by
    rw [norm_mul]
    exact mul_le_mul (L.le_opNorm _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [mul_comm ⟪W, e⟫_ℝ]
  linarith [h e u W, h W u e, h u W e]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise identity behind the localized law: if `DW` is symmetric with trace `φ`, then
in the combination on the left all second-order terms cancel, and only terms with a derivative on
the cutoff `χ` remain. -/
private theorem cutoff_terms_eq {W : E → E} {χ : E → ℝ} {x : E} {t : ℝ}
    (hW : DifferentiableAt ℝ W x) (hχ : DifferentiableAt ℝ χ x)
    (hsymm : ∀ v w, ⟪fderiv ℝ W x w, v⟫_ℝ = ⟪fderiv ℝ W x v, w⟫_ℝ)
    (htr : LinearMap.trace ℝ E (fderiv ℝ W x) = t) (e u : E) :
    ⟪u, fderiv ℝ (fun y ↦ χ y • W y) x e -
        LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ χ y • W y) x) • e⟫_ℝ +
      ⟪u, (χ x * t) • e⟫_ℝ - ⟪u, ∇ (fun y ↦ χ y * ⟪W y, e⟫_ℝ) x⟫_ℝ =
    fderiv ℝ χ x e * ⟪u, W x⟫_ℝ - fderiv ℝ χ x (W x) * ⟪u, e⟫_ℝ -
      ⟪W x, e⟫_ℝ * fderiv ℝ χ x u := by
  have hd : fderiv ℝ (fun y ↦ χ y • W y) x =
      χ x • fderiv ℝ W x + (fderiv ℝ χ x).smulRight (W x) :=
    (hχ.hasFDerivAt.smul hW.hasFDerivAt).fderiv
  have hdψ : fderiv ℝ (fun y ↦ χ y * ⟪W y, e⟫_ℝ) x u =
      χ x * ⟪fderiv ℝ W x u, e⟫_ℝ + ⟪W x, e⟫_ℝ * fderiv ℝ χ x u := by
    have h : HasFDerivAt (fun y ↦ χ y * ⟪W y, e⟫_ℝ) _ x :=
      hχ.hasFDerivAt.mul (hW.hasFDerivAt.inner ℝ (hasFDerivAt_const e x))
    rw [h.fderiv]
    simp
  have ht : LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ χ y • W y) x) =
      χ x * t + fderiv ℝ χ x (W x) := by
    rw [hd, ← htr]
    simp [LinearMap.trace_smulRight]
  simp only [ht]
  simp only [inner_gradient_right, conj_trivial, hdψ, hsymm e u, hd, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_comm u (fderiv ℝ W x e)]
  ring

omit [μ.IsAddHaarMeasure] in
/-- **The localized law.** Let `W` be a smooth field whose derivative is symmetric with trace `φ`.
For a solenoidal field `u` with distributional vorticity `A` and a cutoff `χ`, the sum of
`∫ χ ⟪A W, e⟫` and `∫ χ φ ⟪u, e⟫` only involves the derivative of the cutoff. -/
private theorem integral_cutoff_add_eq (hul : LocallyIntegrable u μ) (hu : IsSolenoidalOn μ ⊤ u)
    (hA : LocallyIntegrable A μ)
    (hcurl : ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (a b : E), ∫ x, φ x * ⟪A x a, b⟫_ℝ ∂μ =
      ∫ x, (fderiv ℝ φ x b * ⟪u x, a⟫_ℝ - fderiv ℝ φ x a * ⟪u x, b⟫_ℝ) ∂μ)
    {W : E → E} {φ χ : E → ℝ} (hW : ContDiff ℝ ∞ W)
    (hsymm : ∀ x v w, ⟪fderiv ℝ W x w, v⟫_ℝ = ⟪fderiv ℝ W x v, w⟫_ℝ)
    (htr : ∀ x, LinearMap.trace ℝ E (fderiv ℝ W x) = φ x) (hφ : Continuous φ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (e : E) :
    ∫ x, χ x * ⟪A x (W x), e⟫_ℝ ∂μ + ∫ x, χ x * (φ x * ⟪u x, e⟫_ℝ) ∂μ =
      ∫ x, (fderiv ℝ χ x e * ⟪u x, W x⟫_ℝ - fderiv ℝ χ x (W x) * ⟪u x, e⟫_ℝ -
        ⟪W x, e⟫_ℝ * fderiv ℝ χ x (u x)) ∂μ := by
  -- The test field `χ W` and the test function `χ ⟪W, e⟫`.
  let Φ : 𝓓((⊤ : Opens E), E) := ⟨fun x ↦ χ x • W x, hχ.smul hW, hχc.smul_right, by simp⟩
  let ψ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ χ x * ⟪W x, e⟫_ℝ, hχ.mul (hW.inner ℝ contDiff_const), hχc.mul_right, by simp⟩
  -- All integrands are pairings of `u` with continuous compactly supported fields.
  have hpair {g : E → E} (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun x ↦ ⟪u x, g x⟫_ℝ) μ := by
    simpa only [real_inner_comm] using
      (hul.locallyIntegrableOn univ).integrable_inner_left_of_hasCompactSupport (𝕜 := ℝ)
        hg.continuousOn hgc (subset_univ _)
  have hcΦ : Continuous (fderiv ℝ Φ) := Φ.contDiff.continuous_fderiv (by simp)
  have hct : Continuous fun x ↦ LinearMap.trace ℝ E (fderiv ℝ Φ x) := by
    simpa only [Function.comp_def, traceCLM_apply] using (traceCLM ℝ E).continuous.comp hcΦ
  have hi₁ : Integrable (fun x ↦
      ⟪u x, fderiv ℝ Φ x e - LinearMap.trace ℝ E (fderiv ℝ Φ x) • e⟫_ℝ) μ :=
    hpair ((hcΦ.clm_apply continuous_const).sub (hct.smul continuous_const))
      ((Φ.hasCompactSupport.fderiv ℝ).comp_left
        (g := fun L : E →L[ℝ] E ↦ L e - LinearMap.trace ℝ E L • e) (by simp))
  have hi₂ : Integrable (fun x ↦ ⟪u x, (χ x * φ x) • e⟫_ℝ) μ :=
    hpair ((hχ.continuous.mul hφ).smul continuous_const) hχc.mul_right.smul_right
  have hi₃ := hpair (TestFunction.gradientCLM ψ).continuous
    (TestFunction.gradientCLM ψ).hasCompactSupport
  have h₁ := integral_inner_apply_testField hul hA hcurl Φ e
  have h₃ := (isSolenoidalOn_iff.1 hu).2 ψ
  simp only [TestFunction.gradientCLM_apply] at hi₃
  calc _ = ∫ x, ⟪u x, fderiv ℝ Φ x e - LinearMap.trace ℝ E (fderiv ℝ Φ x) • e⟫_ℝ ∂μ +
        ∫ x, ⟪u x, (χ x * φ x) • e⟫_ℝ ∂μ - ∫ x, ⟪u x, ∇ (ψ : E → ℝ) x⟫_ℝ ∂μ := by
        rw [h₃, sub_zero]
        simpa [Φ, real_inner_smul_left, real_inner_smul_right, inner_sub_right, mul_assoc] using h₁
    _ = _ := by
        rw [← integral_add hi₁ hi₂, ← integral_sub (by exact hi₁.add hi₂) hi₃]
        exact integral_congr_ae (ae_of_all _ fun x ↦ cutoff_terms_eq
          (hW.differentiable (by simp) x) (hχ.differentiable (by simp) x) (hsymm x) (htr x) e (u x))

/-- **The error of the localized law at scale `r`.** If `‖W y‖ ≤ C ‖y‖ ^ (1 - d)` for `‖y‖ ≥ r`
and `χ` is a cutoff with `‖Dχ‖ ≤ D / r` and `Dχ = 0` outside the shell `r < ‖x‖ ≤ 2 r`, then
`∫ ‖Dχ‖ ‖W‖ ‖u‖` is at most a multiple of the average of `‖u‖` over the ball of radius `3 r`. -/
private theorem integral_cutoff_error_le [Nontrivial E] (hul : LocallyIntegrable u μ)
    {W : E → E} {χ : E → ℝ} {C D r : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < r)
    (hW : ∀ y, r ≤ ‖y‖ → ‖W y‖ ≤ C * ‖y‖ ^ (1 - (finrank ℝ E : ℝ)))
    (hχ : ∀ x, ‖x‖ ≤ r ∨ 2 * r < ‖x‖ → fderiv ℝ χ x = 0)
    (hχD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D * r⁻¹) :
    ∫ x, ‖fderiv ℝ χ x‖ * ‖W x‖ * ‖u x‖ ∂μ ≤
      D * C * 3 ^ finrank ℝ E * μ.real (ball (0 : E) 1) *
        ballAverage μ (3 * r) (fun x ↦ ‖u x‖) 0 := by
  set d := finrank ℝ E
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 finrank_pos
  have hui : IntegrableOn (fun x ↦ ‖u x‖) (ball 0 (3 * r)) μ :=
    ((hul.integrableOn_isCompact (isCompact_closedBall 0 (3 * r))).mono_set
      ball_subset_closedBall).norm
  have hle (x : E) : ‖fderiv ℝ χ x‖ * ‖W x‖ * ‖u x‖ ≤
      (ball (0 : E) (3 * r)).indicator (fun x ↦ D * C * (r ^ d)⁻¹ * ‖u x‖) x := by
    by_cases hx : ‖x‖ ≤ r ∨ 2 * r < ‖x‖
    · rw [hχ x hx, norm_zero, zero_mul, zero_mul]
      exact indicator_nonneg (fun _ _ ↦ by positivity) x
    simp only [not_or, not_le, not_lt] at hx
    rw [indicator_of_mem (by rw [mem_ball_zero_iff]; linarith [hx.2])]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hWx : ‖W x‖ ≤ C * r ^ (1 - (d : ℝ)) := (hW x hx.1.le).trans <| by
      gcongr C * ?_
      exact Real.rpow_le_rpow_of_nonpos hr hx.1.le (by linarith)
    refine (mul_le_mul (hχD x) hWx (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_natCast]
    field_simp
  have hvol : μ.real (ball (0 : E) (3 * r)) = 3 ^ d * r ^ d * μ.real (ball (0 : E) 1) := by
    simp only [measureReal_def]
    rw [Measure.addHaar_ball μ _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), mul_pow]
  have hm : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  refine (integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity)
    ((integrable_indicator_iff measurableSet_ball).2 (hui.const_mul _))
    (ae_of_all _ hle)).trans_eq ?_
  rw [integral_indicator measurableSet_ball, integral_const_mul, ballAverage_apply,
    setAverage_eq, hvol, smul_eq_mul]
  field_simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Cutoffs `χ r` equal to `1` on the ball of radius `r` can be removed from the integral of an
integrable function in the limit `r → ∞`. -/
private theorem tendsto_integral_cutoff_mul {g : E → ℝ} (hg : Integrable g μ) {χ : ℝ → E → ℝ}
    (hχ : ∀ r, 0 < r → Continuous (χ r)) (hχ01 : ∀ r, 0 < r → ∀ x, 0 ≤ χ r x ∧ χ r x ≤ 1)
    (hχ1 : ∀ r, 0 < r → ∀ x, ‖x‖ ≤ r → χ r x = 1) :
    Tendsto (fun r ↦ ∫ x, χ r x * g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖) ?_ ?_ hg.norm
    (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact (hχ r hr).measurable.aestronglyMeasurable.mul hg.1
  · filter_upwards [eventually_gt_atTop 0] with r hr
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (hχ01 r hr x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 r hr x).2
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ‖x‖] with r hr hxr
    rw [hχ1 r hr x hxr, one_mul]

/-- **Removing the cutoff.** Let `W` be a smooth field whose derivative is symmetric with trace
`φ`, with `W = O(‖y‖ ^ (1 - d))` at infinity. If `u ∈ Lᵖ`, `1 ≤ p < ∞`, is solenoidal with
distributional vorticity `A`, then `∫ ⟪A W, e⟫ = -∫ φ ⟪u, e⟫`. -/
private theorem integral_inner_apply_add_eq_zero [Nontrivial E] (hu : IsSolenoidalOn μ ⊤ u)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hup : MemLp u p μ) (hA : LocallyIntegrable A μ)
    (hcurl : ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (a b : E), ∫ x, φ x * ⟪A x a, b⟫_ℝ ∂μ =
      ∫ x, (fderiv ℝ φ x b * ⟪u x, a⟫_ℝ - fderiv ℝ φ x a * ⟪u x, b⟫_ℝ) ∂μ)
    {W : E → E} {φ : E → ℝ} (hW : ContDiff ℝ ∞ W)
    (hsymm : ∀ x v w, ⟪fderiv ℝ W x w, v⟫_ℝ = ⟪fderiv ℝ W x v, w⟫_ℝ)
    (htr : ∀ x, LinearMap.trace ℝ E (fderiv ℝ W x) = φ x) (hφ : Continuous φ) {C R : ℝ}
    (hC : 0 ≤ C) (hdecay : ∀ y, R ≤ ‖y‖ → ‖W y‖ ≤ C * ‖y‖ ^ (1 - (finrank ℝ E : ℝ))) (e : E)
    (hAW : Integrable (fun x ↦ ⟪A x (W x), e⟫_ℝ) μ)
    (hφu : Integrable (fun x ↦ φ x * ⟪u x, e⟫_ℝ) μ) :
    ∫ x, ⟪A x (W x), e⟫_ℝ ∂μ + ∫ x, φ x * ⟪u x, e⟫_ℝ ∂μ = 0 := by
  have hul : LocallyIntegrable u μ := hup.locallyIntegrable hp
  obtain ⟨D, hD, hcut⟩ := exists_cutoff_fderiv_bound (E := E)
  choose! χ χ' hχ hχ01 hχ1 hχ0 hdχ hχD _ hχ'0 using hcut 0
  simp only [dist_zero_right, mem_closedBall] at hχ1 hχ0 hχ'0
  have hlim {g : E → ℝ} (hg : Integrable g μ) :=
    tendsto_integral_cutoff_mul hg (fun r hr ↦ (hχ r hr ⊤).continuous) hχ01 hχ1
  refine tendsto_nhds_unique ((hlim hAW).add (hlim hφu)) ?_
  -- The error is bounded by averages of `‖u‖` over large balls.
  have havg := ((tendsto_ballAverage_atTop (mu := μ) hup.norm hp hp' 0).comp
    (tendsto_id.const_mul_atTop (zero_lt_three (α := ℝ)))).const_mul
      (3 * ‖e‖ * (D * C * 3 ^ finrank ℝ E * μ.real (ball (0 : E) 1)))
  rw [mul_zero] at havg
  refine squeeze_zero_norm' ?_ havg
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop R] with r hr hRr
  have hχc : HasCompactSupport (χ r) :=
    .intro (isCompact_closedBall 0 (2 * r)) fun x hx ↦ hχ0 r hr x (by simpa using hx)
  have hχ' (x : E) (hx : ‖x‖ ≤ r ∨ 2 * r < ‖x‖) : fderiv ℝ (χ r) x = 0 := by
    rcases hx with hx | hx
    · refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y ↦ ?_)
      rw [hχ1 r hr x hx]
      exact (hχ01 r hr y).2
    · rw [(hdχ r hr x).fderiv, hχ'0 r hr x hx]
  rw [integral_cutoff_add_eq hul hu hA hcurl hW hsymm htr hφ (hχ r hr ⊤) hχc e]
  have hint := ((hul.integrable_smul_left_of_hasCompactSupport
    (((hχ r hr ⊤).continuous_fderiv (by simp)).norm.mul hW.continuous.norm)
    (hχc.fderiv ℝ).norm.mul_right).norm).const_mul (3 * ‖e‖)
  simp only [Pi.mul_apply, norm_smul, norm_mul, norm_norm] at hint
  refine (norm_integral_le_of_norm_le hint
    (ae_of_all _ fun x ↦ norm_cutoff_terms_le _ _ _ _)).trans ?_
  rw [integral_const_mul, mul_assoc (3 * ‖e‖)]
  gcongr
  exact integral_cutoff_error_le hul hC hD hr (fun y hy ↦ hdecay y (hRr.trans hy)) hχ'
    fun x ↦ (hdχ r hr x).fderiv ▸ hχD r hr x

/-- **The Biot–Savart law for distributional vorticity.** Let `u ∈ Lᵖ`, `1 ≤ p < ∞`, be
solenoidal, and let its vorticity be an integrable operator field `A` in the sense of
distributions: `⟪A a, b⟫ = ∂_a ⟪u, b⟫ - ∂_b ⟪u, a⟫` for all vectors `a` and `b`. Then
`u x = ∫ A y (G (x - y)) dy` for almost every `x`, where `G` is the divergence kernel. -/
theorem IsSolenoidalOn.ae_eq_convolution_divergenceKernel (hu : IsSolenoidalOn μ ⊤ u)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hup : MemLp u p μ) (hA : Integrable A μ)
    (hcurl : ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (a b : E), ∫ x, φ x * ⟪A x a, b⟫_ℝ ∂μ =
      ∫ x, (fderiv ℝ φ x b * ⟪u x, a⟫_ℝ - fderiv ℝ φ x a * ⟪u x, b⟫_ℝ) ∂μ) :
    u =ᵐ[μ] A ⋆[ContinuousLinearMap.id ℝ (E →L[ℝ] E), μ] divergenceKernel μ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ae_of_all _ fun x ↦ Subsingleton.elim _ _
  refine ae_eq_of_integral_contDiff_smul_eq (hup.locallyIntegrable hp)
    (hA.locallyIntegrable_convolution_divergenceKernel _) fun φ hφ hφc ↦ ?_
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  -- The potential `W = φ ⋆ G` satisfies the hypotheses of `integral_inner_apply_add_eq_zero`.
  set W : E → E := φ ⋆[lsmul ℝ ℝ, μ] divergenceKernel μ
  have hAW : Integrable (fun y ↦ A y (W y)) μ :=
    hA.integrable_clm_apply_convolution_divergenceKernel
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hφ.continuous hφc
  have hφu : Integrable (fun x ↦ φ x • u x) μ :=
    (hup.locallyIntegrable hp).integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  obtain ⟨C, R, hC, -, hdecay⟩ :=
    exists_norm_convolution_divergenceKernel_le μ hφ.continuous hφc
  rw [hA.integral_smul_convolution_divergenceKernel _ hφ.continuous hφc]
  refine eq_neg_of_add_eq_zero_left (ext_inner_right ℝ fun e ↦ ?_)
  have key := integral_inner_apply_add_eq_zero hu hp hp' hup hA.locallyIntegrable hcurl
    (hφc.contDiff_convolution_left _ hφ (locallyIntegrable_divergenceKernel μ))
    (inner_fderiv_convolution_divergenceKernel_comm hφ1 hφc)
    (trace_fderiv_convolution_divergenceKernel hφ1 hφc) hφ.continuous hC hdecay e
    (hAW.inner_const (𝕜 := ℝ) e)
    (by simpa only [real_inner_smul_left] using hφu.inner_const (𝕜 := ℝ) e)
  have hφe : ⟪∫ x, φ x • u x ∂μ, e⟫_ℝ = ∫ x, φ x * ⟪u x, e⟫_ℝ ∂μ := by
    rw [real_inner_comm, ← integral_inner hφu]
    simp only [real_inner_smul_right, real_inner_comm]
  have hAe : ⟪∫ x, A x (W x) ∂μ, e⟫_ℝ = ∫ x, ⟪A x (W x), e⟫_ℝ ∂μ := by
    rw [real_inner_comm, ← integral_inner hAW]
    simp only [real_inner_comm]
  simp only [ContinuousLinearMap.id_apply]
  rw [inner_zero_left, inner_add_left, hφe, hAe, add_comm, key]

/-- **The Biot–Savart law** in every dimension. Let `u ∈ Lᵖ`, `1 ≤ p < ∞`, be a solenoidal field
with weak derivative `U`, and suppose that its vorticity `Ω = U - U†` is integrable. Then
`u x = ∫ Ω y (G (x - y)) dy` for almost every `x`, where `G` is the divergence kernel. -/
theorem HasWeakFDerivOn.ae_eq_convolution_divergenceKernel {U : E → E →L[ℝ] E}
    (hU : HasWeakFDerivOn μ ⊤ u U) (hu : IsSolenoidalOn μ ⊤ u) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hup : MemLp u p μ)
    (hΩ : Integrable (fun x ↦ U x - ContinuousLinearMap.adjoint (U x)) μ) :
    u =ᵐ[μ] (fun x ↦ U x - ContinuousLinearMap.adjoint (U x))
      ⋆[ContinuousLinearMap.id ℝ (E →L[ℝ] E), μ] divergenceKernel μ := by
  refine hu.ae_eq_convolution_divergenceKernel hp hp' hup hΩ fun φ a b ↦ ?_
  have hφ : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hul : LocallyIntegrable u μ := hup.locallyIntegrable hp
  -- The components of `u` have weak derivatives the components of `U`.
  have hcomp (v w : E) : HasWeakLineDerivOn μ ⊤ (fun x ↦ ⟪u x, w⟫_ℝ) (fun x ↦ ⟪U x v, w⟫_ℝ) v := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (hU.hasWeakLineDerivOn v).clm_comp (innerSL ℝ w)
  have hparts (v w : E) : ∫ x, fderiv ℝ φ x v * ⟪u x, w⟫_ℝ ∂μ = -∫ x, φ x * ⟪U x v, w⟫_ℝ ∂μ := by
    simpa only [smul_eq_mul] using
      (hcomp v w).integral_fderiv_smul_eq_neg_integral_smul hφ φ.hasCompactSupport (by simp)
  have hint₁ (v w : E) : Integrable (fun x ↦ φ x * ⟪U x v, w⟫_ℝ) μ :=
    (locallyIntegrableOn_univ.1 (by simpa using
      (hcomp v w).locallyIntegrableOn_deriv)).integrable_smul_left_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport
  have hint₂ (v w : E) : Integrable (fun x ↦ fderiv ℝ φ x v * ⟪u x, w⟫_ℝ) μ :=
    (hul.inner_const (𝕜 := ℝ) w).integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  rw [integral_sub (hint₂ b a) (hint₂ a b), hparts, hparts, neg_sub_neg,
    ← integral_sub (hint₁ a b) (hint₁ b a)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [sub_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, mul_sub,
    real_inner_comm a]

end TauCeti
