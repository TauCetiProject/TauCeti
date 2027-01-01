/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.Kinetic.Langevin.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.Probability.OrnsteinUhlenbeck.Isotropic
import TauCeti.Topology.Algebra.Support

/-!
# Microscopic coercivity of the Langevin dynamics

Let `S f = (α / β) Δ_ω f - α ω · ∇_ω f` be the symmetric part of the generator of the Langevin
dynamics with friction `α` and inverse temperature `β`, and `μ_{Φ,β} = μ_Φ ⊗ N(0, β⁻¹ I)` its
invariant measure. This file proves that `S` is given by the Dirichlet form in the velocity,
`∫ g · S f dμ_{Φ,β} = -(α / β) ∫ ⟪∇_ω g, ∇_ω f⟫ dμ_{Φ,β}` for `β ≥ 0`, so that it is symmetric, and
that for `α, β ≥ 0` it is coercive on the functions with velocity average zero:

`α ∫ (f - f_S)² dμ_{Φ,β} ≤ -∫ (S f) f dμ_{Φ,β}`.

This is the *microscopic coercivity* of the method of Dolbeault, Mouhot and Schmeiser for proving
exponential convergence to equilibrium. The dissipation of `S` controls the distance of `f` to its
velocity average `f_S`, which is a function of the position alone; the decay of `f_S` has to come
from the transport part of the generator. The constant is the friction, and depends neither on the
potential nor on the temperature or the dimension.

## Main results

* `TauCeti.mul_integral_sub_velocityAverage_sq_le`: the inequality in the velocity, at a fixed
  position, for functions of polynomial growth.
* `TauCeti.integral_mul_langevinSym`: the Dirichlet form of `S`.
* `TauCeti.integral_mul_langevinSym_comm`: `S` is symmetric for `β ≥ 0`.
* `TauCeti.integral_langevinSym_eq_zero`: `∫ S f dμ_{Φ,β} = 0` for `β ≥ 0`.
* `TauCeti.langevin_microscopic_coercivity`: microscopic coercivity.

## References

* J. Dolbeault, C. Mouhot and C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828,
  [arXiv:1005.1495](https://arxiv.org/abs/1005.1495).
* M. Grothaus and P. Stilgenbauer, *Hilbert space hypocoercivity for the Langevin dynamics
  revisited*, Methods Funct. Anal. Topology 22 (2016), 152–168,
  [arXiv:1608.07889](https://arxiv.org/abs/1608.07889), Proposition 3.8.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Laplacian
open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {X ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ℝ}

omit [DecidableEq ι] in
/-- `S f` at fixed position is `α` times the Ornstein–Uhlenbeck operator at temperature `β⁻¹`. -/
private theorem langevinSym_eq_mul (f : X × EuclideanSpace ℝ ι → ℝ) (x : X)
    (v : EuclideanSpace ℝ ι) :
    langevinSym α β f (x, v) =
      α * (β⁻¹ * Δ (fun w ↦ f (x, w)) v - fderiv ℝ (fun w ↦ f (x, w)) v v) := by
  rw [langevinSym_def]
  ring

/-- **Microscopic coercivity at a fixed position.** Let `α, β ≥ 0`, and let `v ↦ f (x, v)` be
twice differentiable with second derivative of polynomial growth. Then
`α ∫ (f(x, v) - f_S(x))² ≤ -∫ (S f)(x, v) f(x, v)`, for integrals over the Gaussian law
`N(0, β⁻¹ I)` of the velocity `v`. -/
theorem mul_integral_sub_velocityAverage_sq_le (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {f : X × EuclideanSpace ℝ ι → ℝ} {x : X} (hf : Differentiable ℝ fun v ↦ f (x, v))
    (hf' : Differentiable ℝ (fderiv ℝ fun v ↦ f (x, v))) {C : ℝ} {m : ℕ}
    (hC : ∀ v, ‖iteratedFDeriv ℝ 2 (fun w ↦ f (x, w)) v‖ ≤ C * (1 + ‖v‖) ^ m) :
    α * ∫ v, (f (x, v) - velocityAverage β f x) ^ 2
        ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) ≤
      -∫ v, langevinSym α β f (x, v) * f (x, v)
        ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) := by
  have h := hf.variance_le_neg_integral_mul_laplacian_sub_fderiv_multivariateGaussian
    (inv_nonneg.2 hβ) hf' hC
  rw [variance_eq_integral hf.continuous.aemeasurable, ← velocityAverage_def] at h
  refine (mul_le_mul_of_nonneg_left h hα).trans_eq ?_
  rw [mul_neg, ← integral_const_mul]
  simp_rw [langevinSym_eq_mul]
  congr 2 with v
  ring

section PhaseSpace

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] [OpensMeasurableSpace X]
  {Φ : X → ℝ} {f g : X × EuclideanSpace ℝ ι → ℝ}

/-- **The Dirichlet form of the symmetric part of the Langevin generator.** For `β ≥ 0`, `g` of
class `C¹` and `f` of class `C²` with compact support,
`∫ g · S f dμ_{Φ,β} = -(α / β) ∫ ⟪∇_ω g, ∇_ω f⟫ dμ_{Φ,β}`, where `∇_ω` is the gradient in the
velocity. -/
theorem integral_mul_langevinSym (α : ℝ) (hβ : 0 ≤ β) (Φ : X → ℝ) (hg : ContDiff ℝ 1 g)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ z, g z * langevinSym α β f z ∂langevinMeasure Φ β =
      -(α / β * ∫ z, ⟪∇ (fun w ↦ g (z.1, w)) z.2, ∇ (fun w ↦ f (z.1, w)) z.2⟫
        ∂langevinMeasure Φ β) := by
  have hgrad : Continuous fun z : X × EuclideanSpace ℝ ι ↦
      ⟪∇ (fun w ↦ g (z.1, w)) z.2, ∇ (fun w ↦ f (z.1, w)) z.2⟫ :=
    (continuous_gradient_slice_right (f := fun x w ↦ g (x, w)) hg).inner
      (continuous_gradient_slice_right (f := fun x w ↦ f (x, w)) (hf.of_le one_le_two))
  have hgradc : HasCompactSupport fun z : X × EuclideanSpace ℝ ι ↦
      ⟪∇ (fun w ↦ g (z.1, w)) z.2, ∇ (fun w ↦ f (z.1, w)) z.2⟫ := by
    refine hfc.mono' fun z hz ↦ ?_
    by_contra h
    have h0 : fderiv ℝ (fun w ↦ f (z.1, w)) z.2 = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun p : X × EuclideanSpace ℝ ι ↦ fderiv ℝ (fun w ↦ f (p.1, w)) p.2)
      fun h' ↦ h (tsupport_fderiv_slice_right_subset (𝕜 := ℝ) (fun x w ↦ f (x, w)) h')
    exact hz (by simp [gradient, h0])
  have hS : Integrable (fun z ↦ g z * langevinSym α β f z) (langevinMeasure Φ β) :=
    (hg.continuous.mul (hf.continuous_langevinSym α β)).integrable_of_hasCompactSupport
      (hfc.langevinSym α β).mul_left
  have hD := hgrad.integrable_of_hasCompactSupport (μ := langevinMeasure Φ β) hgradc
  rw [langevinMeasure_def] at hS hD ⊢
  rw [integral_prod _ hS, integral_prod _ hD, ← integral_const_mul, ← integral_neg]
  congr 1 with x
  have h := Probability.integral_mul_laplacian_sub_fderiv_multivariateGaussian_of_hasCompactSupport
    (inv_nonneg.2 hβ) (hg.comp (contDiff_prodMk_right x)) (hf.comp (contDiff_prodMk_right x))
    (hfc.comp_prodMk_right x)
  simp only [Function.comp_def] at h
  simp_rw [langevinSym_eq_mul, mul_left_comm _ α, integral_const_mul, h]
  ring

/-- **The symmetric part of the Langevin generator is symmetric** in `L²(μ_{Φ,β})`:
`∫ g · S f dμ_{Φ,β} = ∫ f · S g dμ_{Φ,β}` for `β ≥ 0`, `f` of class `C²` with compact support and
`g` of class `C²` at every point of the support of `f`. No condition is imposed on `g` elsewhere. -/
theorem integral_mul_langevinSym_comm (α : ℝ) (hβ : 0 ≤ β) (Φ : X → ℝ)
    (hg : ∀ z ∈ tsupport f, ContDiffAt ℝ 2 g z) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ z, g z * langevinSym α β f z ∂langevinMeasure Φ β =
      ∫ z, f z * langevinSym α β g z ∂langevinMeasure Φ β := by
  -- Phase space has finite dimension if `f` is not zero.
  obtain rfl | hfin := hfc.eq_zero_or_finiteDimensional ℝ hf.continuous
  · have h0 : langevinSym α β (0 : X × EuclideanSpace ℝ ι → ℝ) = 0 :=
      langevinSym_comp_fst α β fun _ ↦ 0
    simp [h0]
  -- Replace `g` by a compactly supported function that agrees with it near the support of `f`.
  obtain ⟨g', hg', hgc', heq⟩ := hfc.isCompact.exists_contDiff_eventuallyEq 2 hg
  have h : ∫ z, g' z * langevinSym α β f z ∂langevinMeasure Φ β =
      ∫ z, f z * langevinSym α β g' z ∂langevinMeasure Φ β := by
    rw [integral_mul_langevinSym α hβ Φ (hg'.of_le (by norm_num)) hf hfc,
      integral_mul_langevinSym α hβ Φ (hf.of_le (by norm_num)) hg' hgc']
    simp_rw [real_inner_comm]
  convert h using 3 with z z
  · by_cases hz : z ∈ tsupport f
    · rw [(heq z hz).eq_of_nhds]
    · have h0 : langevinSym α β f z = 0 := by
        rw [langevinSym_congr α β (notMem_tsupport_iff_eventuallyEq.1 hz)]
        exact congrFun (langevinSym_comp_fst α β fun _ ↦ 0) z
      rw [h0, mul_zero, mul_zero]
  · by_cases hz : z ∈ tsupport f
    · rw [langevinSym_congr α β (heq z hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]

/-- The symmetric part of the Langevin generator has integral zero: `∫ S f dμ_{Φ,β} = 0` for `β ≥ 0`
and `f` of class `C²` with compact support. So the invariant measure is infinitesimally invariant
under `S`. -/
theorem integral_langevinSym_eq_zero (α : ℝ) (hβ : 0 ≤ β) (Φ : X → ℝ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) : ∫ z, langevinSym α β f z ∂langevinMeasure Φ β = 0 := by
  simpa using integral_mul_langevinSym (g := fun _ ↦ 1) α hβ Φ contDiff_const hf hfc

/-- **Microscopic coercivity of the Langevin dynamics.** For friction `α ≥ 0`, inverse temperature
`β ≥ 0`, any potential `Φ`, and `f` of class `C²` with compact support on phase space,
`α ∫ (f - f_S)² dμ_{Φ,β} ≤ -∫ (S f) f dμ_{Φ,β}`, where `f_S` is the velocity average of `f`. -/
theorem langevin_microscopic_coercivity (hα : 0 ≤ α) (hβ : 0 ≤ β) (Φ : X → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    α * ∫ z, (f z - velocityAverage β f z.1) ^ 2 ∂langevinMeasure Φ β ≤
      -∫ z, langevinSym α β f z * f z ∂langevinMeasure Φ β := by
  have hS : Integrable (fun z ↦ langevinSym α β f z * f z) (langevinMeasure Φ β) :=
    ((hf.continuous_langevinSym α β).mul hf.continuous).integrable_of_hasCompactSupport
      hfc.mul_left
  rw [langevinMeasure_def] at hS ⊢
  have hf₂ : MemLp f 2
      ((gibbsMeasure Φ).prod (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)))) :=
    hf.continuous.memLp_of_hasCompactSupport hfc
  have hsq : Integrable (fun z ↦ (f z - velocityAverage β f z.1) ^ 2)
      ((gibbsMeasure Φ).prod (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)))) := by
    simpa only [velocityAverage_def, Pi.sub_apply] using
      (hf₂.sub ((hf₂.integral_prod_left one_le_two).comp_fst _)).integrable_sq
  rw [integral_prod _ hsq, integral_prod _ hS, ← integral_const_mul, ← integral_neg]
  refine integral_mono (hsq.integral_prod_left.const_mul α) hS.integral_prod_left.neg fun x ↦ ?_
  have hfx : ContDiff ℝ 2 fun v ↦ f (x, v) := hf.comp (contDiff_prodMk_right x)
  obtain ⟨M, hM⟩ := ((hfc.comp_prodMk_right x).iteratedFDeriv 2).exists_bound_of_continuous
    (hfx.continuous_iteratedFDeriv le_rfl)
  exact mul_integral_sub_velocityAverage_sq_le hα hβ (hfx.differentiable two_ne_zero)
    ((hfx.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (C := M) (m := 0)
    (by simpa using hM)

end PhaseSpace

end TauCeti
