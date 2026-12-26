/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Kernel
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Decay
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded

/-!
# Norm estimates for the potential `φ ⋆ G` of the divergence kernel

Let `μ` be an additive Haar measure on a finite-dimensional real inner product space `E` of
dimension `d ≥ 1`, let `G x = x / (d μ(B(0, 1)) ‖x‖ᵈ)` be the divergence kernel
(`TauCeti.divergenceKernel`), and let `φ` be a compactly supported `C¹` function. The field
`u = φ ⋆ G` is a `C¹` solution of `div u = φ`. This file bounds it by `φ` without loss:

* its derivative satisfies `∫ |Du|² = ∫ φ²`, with `|Du|` the Hilbert–Schmidt norm
  (`TauCeti.integral_sq_hilbertSchmidtNorm_fderiv_convolution_divergenceKernel`), so that
  `‖Du‖_{L²} ≤ ‖φ‖_{L²}`;
* on a bounded set `Ω` off which `φ` vanishes, `‖u‖_{Lᵖ(Ω)} ≤ diam(Ω) ‖φ‖_{Lᵖ(Ω)}` for every
  `1 ≤ p ≤ ∞` (`TauCeti.eLpNorm_convolution_divergenceKernel_restrict_le`).

The second bound comes from the pointwise comparison with a Riesz potential
(`TauCeti.enorm_convolution_divergenceKernel_le`).

Neither constant depends on the shape of `Ω`. So on compactly supported `C¹` functions in a bounded
open set `Ω`, the map `φ ↦ φ ⋆ G` is a right inverse of the divergence that is bounded from `L²(Ω)`
to `H¹(Ω)`, whatever the boundary of `Ω`; no boundary condition is imposed on `u`.

The energy identity is the Pythagorean theorem for the Helmholtz–Weyl decomposition. For a unit
vector `e`, the field `∂_e u` is the gradient part of `φ e`
(`TauCeti.coeFn_lerayProjection_smul_const`), so `∫ ‖∂_e u‖² = ∫ φ ⟪e, ∂_e u⟫`; summed over an
orthonormal basis the right-hand side is `∫ φ div u = ∫ φ²`.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Section III.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Lemma 7.12 (potential estimates) and Theorem 9.9 (the energy identity).
-/

public section

open MeasureTheory Metric Module Set
open scoped Convolution ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {φ : E → ℝ}

/-- For a compactly supported `C¹` function `φ` and a vector `e`, the derivative of the potential
`u = φ ⋆ G` satisfies `∫ ‖∂_e u‖² = ∫ φ ⟪e, ∂_e u⟫`. -/
theorem integral_sq_norm_fderiv_convolution_divergenceKernel_apply (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (e : E) :
    ∫ x, ‖fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x e‖ ^ 2 ∂μ =
      ∫ x, φ x *
        ⟪e, fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x e⟫ ∂μ := by
  set W := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ
  have hm : MemLp (fun x ↦ φ x • e) 2 μ :=
    (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hφc.smul_right
  set u : Lp E 2 μ := hm.toLp _
  have hP : ⇑(u - lerayProjection μ u) =ᵐ[μ] fun x ↦ fderiv ℝ W x e := by
    filter_upwards [Lp.coeFn_sub u (lerayProjection μ u), hm.coeFn_toLp,
      coeFn_lerayProjection_smul_const hφ hφc e hm.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₃, h₂, sub_sub_cancel]
  -- The gradient part `u - ℙu` is orthogonal to `ℙu`.
  have horth : ⟪u - lerayProjection μ u, u - lerayProjection μ u⟫ =
      ⟪u, u - lerayProjection μ u⟫ := by
    rw [inner_sub_left, inner_lerayProjection_left_eq_right, map_sub,
      lerayProjection_lerayProjection, sub_self, inner_zero_right, sub_zero]
  rw [L2.inner_def, L2.inner_def] at horth
  calc ∫ x, ‖fderiv ℝ W x e‖ ^ 2 ∂μ
      = ∫ x, ⟪(u - lerayProjection μ u) x, (u - lerayProjection μ u) x⟫ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hP] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
    _ = ∫ x, ⟪u x, (u - lerayProjection μ u) x⟫ ∂μ := horth
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hP, hm.coeFn_toLp] with x hx hx'
        rw [hx, hx', real_inner_smul_left]

/-- **The energy identity for the potential of the divergence kernel.** For a compactly supported
`C¹` function `φ`, the potential `u = φ ⋆ G`, which solves `div u = φ`, satisfies
`∫ |Du|² = ∫ φ²`, where `|Du|` is the Hilbert–Schmidt norm of the derivative. -/
theorem integral_sq_hilbertSchmidtNorm_fderiv_convolution_divergenceKernel [Nontrivial E]
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, (fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      divergenceKernel μ) x).hilbertSchmidtNorm ^ 2 ∂μ = ∫ x, φ x ^ 2 ∂μ := by
  set W := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ
  set b := stdOrthonormalBasis ℝ E
  have hD : MemLp (fderiv ℝ W) 2 μ :=
    memLp_fderiv_convolution_divergenceKernel (by norm_num) hφ hφc
  have hDi (i) : MemLp (fun x ↦ fderiv ℝ W x (b i)) 2 μ :=
    (ContinuousLinearMap.apply ℝ E (b i)).comp_memLp' hD
  have hφ₂ : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  calc ∫ x, (fderiv ℝ W x).hilbertSchmidtNorm ^ 2 ∂μ
      = ∫ x, ∑ i, ‖fderiv ℝ W x (b i)‖ ^ 2 ∂μ := by
        simp only [ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_sum _ b]
    _ = ∑ i, ∫ x, φ x * ⟪b i, fderiv ℝ W x (b i)⟫ ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ (hDi i).integrable_norm_pow two_ne_zero]
        exact Finset.sum_congr rfl fun i _ ↦
          integral_sq_norm_fderiv_convolution_divergenceKernel_apply hφ hφc (b i)
    _ = ∫ x, ∑ i, φ x * ⟪b i, fderiv ℝ W x (b i)⟫ ∂μ :=
        (integral_finsetSum _ fun i _ ↦ hφ₂.integrable_mul ((hDi i).const_inner (b i))).symm
    _ = ∫ x, φ x ^ 2 ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have htr := trace_fderiv_convolution_divergenceKernel (μ := μ) hφ hφc x
        rw [LinearMap.trace_eq_sum_inner _ b] at htr
        simp only [← Finset.mul_sum, sq]
        exact congrArg (φ x * ·) htr

/-- For a compactly supported `C¹` function `φ`, the derivative of the potential `φ ⋆ G` of the
divergence kernel is bounded by `φ` in `L²`, with constant one. -/
theorem eLpNorm_fderiv_convolution_divergenceKernel_le (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    eLpNorm (fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ)) 2 μ ≤
      eLpNorm φ 2 μ := by
  set W := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim (fderiv ℝ W) 0, eLpNorm_zero]
    exact zero_le
  have hD : MemLp (fderiv ℝ W) 2 μ :=
    memLp_fderiv_convolution_divergenceKernel (by norm_num) hφ hφc
  have hφ₂ : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  rw [hD.eLpNorm_two_eq_ofReal_sqrt_integral, hφ₂.eLpNorm_two_eq_ofReal_sqrt_integral]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  simp only [Real.norm_eq_abs (φ _), sq_abs]
  rw [← integral_sq_hilbertSchmidtNorm_fderiv_convolution_divergenceKernel hφ hφc]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    hD.hilbertSchmidtNorm.integrable_sq (.of_forall fun x ↦ ?_)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ E
  exact pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b
      (ContinuousLinearMap.hilbertSchmidtEnergy_ne_top _ b)) 2

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The potential `φ ⋆ G` of the divergence kernel is pointwise at most `(d μ(B(0, 1)))⁻¹` times the
Riesz potential of order one of `φ`. -/
theorem enorm_convolution_divergenceKernel_le (φ : E → ℝ) (x : E) :
    ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x‖ₑ ≤
      (((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹.toNNReal : ℝ≥0∞) *
        rieszPotential μ 1 φ x := by
  rw [rieszPotential_def, convolution_lsmul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_smul, mul_comm, ← mul_assoc]
  gcongr
  rcases eq_or_ne (x - y) 0 with hy | hy
  · simp [hy]
  · rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy),
      ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (norm_divergenceKernel_le μ _)

/-- Let `φ` vanish off the bounded set `Ω`. The potential `φ ⋆ G` of the divergence kernel is almost
everywhere strongly measurable on `Ω` as soon as `φ ∈ Lᵖ(Ω)` for some `1 ≤ p ≤ ∞`. -/
private theorem aestronglyMeasurable_convolution_divergenceKernel {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) (hφΩ : ∀ x ∉ Ω, φ x = 0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hφ : MemLp φ p (μ.restrict Ω)) :
    AEStronglyMeasurable (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) μ := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ.measure_lt_top⟩
  have hi : Integrable φ μ := (integrableOn_iff_integrable_of_support_subset
    (Function.support_subset_iff'.2 hφΩ)).1 (hφ.integrable hp)
  exact (hi.locallyIntegrable_convolution_divergenceKernel _).aestronglyMeasurable

/-- **The potential of the divergence kernel on a bounded set.** If `φ` vanishes off the bounded
set `Ω`, then `‖φ ⋆ G‖_{Lᵖ(Ω)} ≤ diam(Ω) ‖φ‖_{Lᵖ(Ω)}` for every `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_convolution_divergenceKernel_restrict_le {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) (hφΩ : ∀ x ∉ Ω, φ x = 0) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) p (μ.restrict Ω) ≤
      ENNReal.ofReal (diam Ω) * eLpNorm φ p (μ.restrict Ω) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) 0,
      eLpNorm_zero]
    exact zero_le
  -- If `φ ∉ Lᵖ(Ω)`, then either `Ω` has at most one point or the right-hand side is infinite.
  by_cases hφ : MemLp φ p (μ.restrict Ω)
  swap
  · rcases (diam_nonneg (s := Ω)).eq_or_lt with h0 | h0
    · have hs : Ω.Subsingleton := by
        rwa [eq_comm, diam, ENNReal.toReal_eq_zero_iff, or_iff_left hΩ.ediam_ne_top,
          ediam_eq_zero_iff] at h0
      rw [Measure.restrict_eq_zero.2 (hs.measure_zero μ), eLpNorm_measure_zero]
      exact zero_le
    · have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
      rw [not_lt_top_iff.1 fun h ↦ hφ ((memLp_iff_eLpNorm_of_ne_zero hp0).2 h),
        ENNReal.mul_top (ENNReal.ofReal_pos.2 h0).ne']
      exact le_top
  have hmeas := (aestronglyMeasurable_convolution_divergenceKernel hΩ hφΩ hp hφ).restrict (s := Ω)
  set c : ℝ := ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹
  have hω : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.2 finrank_pos
  -- Off `Ω` the datum vanishes, so its Riesz potential only integrates over `Ω`.
  have hriesz : rieszPotential μ 1 φ = rieszPotential (μ.restrict Ω) 1 φ := by
    ext x
    rw [rieszPotential_def, rieszPotential_def, setLIntegral_eq_of_support_subset]
    intro y hy
    by_contra hyΩ
    simp [hφΩ y hyΩ] at hy
  calc eLpNorm (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) p (μ.restrict Ω)
      ≤ c.toNNReal * eLpNorm (rieszPotential (μ.restrict Ω) 1 φ) p (μ.restrict Ω) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hmeas (ae_of_all _ fun x ↦ by
          rw [eNorm_eq_self, ← hriesz]
          exact enorm_convolution_divergenceKernel_le φ x) _
    _ ≤ c.toNNReal * (ENNReal.ofReal (finrank ℝ E * μ.real (ball 0 1) / 1 * diam Ω ^ (1 : ℝ)) *
          eLpNorm φ p (μ.restrict Ω)) := by
        gcongr
        exact eLpNorm_rieszPotential_restrict_le hΩ one_pos hp φ
    _ = ENNReal.ofReal (diam Ω) * eLpNorm φ p (μ.restrict Ω) := by
        rw [← mul_assoc, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity),
          Real.rpow_one, div_one, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end TauCeti
