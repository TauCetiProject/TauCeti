/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.LebesguePoint
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Fourier transforms of mollifiers

If an integrable function `f` is supported in the closed ball of radius `r` about `0`, then its
Fourier transform at `b` is within `2π ‖b‖ r ∫ ‖f‖` of its integral
(`Real.norm_fourier_sub_integral_le`). So the Fourier transforms of functions with bounded `L¹`
norms whose supports shrink to `0` converge at every frequency to the limit of their integrals
(`Real.tendsto_fourier_of_support_subset`). In particular, the Fourier transforms of mollifiers,
nonnegative functions of integral one, concentrating at `0` tend to one at every frequency: in the
Fourier picture, they approximate the point mass. For the normalized bump functions
`ContDiffBump.normed` this is `ContDiffBump.tendsto_fourier_normed`, and their Fourier transforms
are bounded by one (`ContDiffBump.norm_fourier_normed_le`).

Without any support condition, the Fourier and inverse Fourier transforms of the dilations
`η_δ = δ⁻ᵈ η (δ⁻¹ •)` of an integrable kernel `η` tend to `∫ η` at every point as `δ → 0⁺`
(`MeasureTheory.Integrable.tendsto_fourier_comp_inv_smul` and
`MeasureTheory.Integrable.tendsto_fourierInv_comp_inv_smul`): the transform of `η_δ` at `x` is the
transform of `η` at `δ • x`, which tends to its value `∫ η` at `0`.

At a prescribed Banach-valued Lebesgue value `v` of `g` at `a`, compactly supported continuous
frequency windows satisfy `𝓕⁻ (φ(·) • g(a + ε • ·)) → 𝓕⁻ φ • v` pointwise as `ε → 0⁺`
(`TauCeti.tendsto_fourierInv_smul_comp_add_smul_of_tendsto_average_norm_sub`). This identifies
the limit of frequency packets concentrating at a Lebesgue point of a multiplier symbol.
-/

public section

noncomputable section

open Complex Filter Function Metric Set MeasureTheory
open scoped Topology FourierTransform RealInnerProductSpace Real

namespace Real

variable {D F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Fourier transform at `b` of a function supported in the closed ball of radius `r` about
`0` is within `2π ‖b‖ r ∫ ‖f‖` of its integral. -/
theorem norm_fourier_sub_integral_le {f : D → F} {r : ℝ} (hf : support f ⊆ closedBall 0 r)
    (b : D) : ‖𝓕 f b - ∫ y, f y‖ ≤ 2 * π * ‖b‖ * r * ∫ y, ‖f y‖ := by
  rcases lt_or_ge r 0 with hr | hr
  · have h0 : f = 0 := by
      ext y
      by_contra hy
      exact (closedBall_eq_empty.2 hr).subset (hf hy)
    simp [h0, Real.fourier_eq]
  by_cases hint : Integrable f
  swap
  · rw [Real.fourier_eq, integral_undef ((Real.fourierIntegral_convergent_iff b).not.2 hint),
      integral_undef hint, sub_zero, norm_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [Real.fourier_eq, ← integral_sub ((Real.fourierIntegral_convergent_iff b).2 hint) hint,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.norm.const_mul _) (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : f y = 0
  · simp [hy]
  have hyr : ‖y‖ ≤ r := by simpa using hf hy
  -- `‖𝐞 ⟪-b, y⟫ • f y - 𝐞 ⟪-b, 0⟫ • f y‖ ≤ 2π ‖-b‖ ‖y - 0‖ ‖f y‖`.
  have h := norm_fourierChar_smul_sub_fourierChar_smul_le (-b) y 0 (f y)
  rw [inner_zero_right, AddChar.map_zero_eq_one, one_smul, inner_neg_left, real_inner_comm y b,
    norm_neg, sub_zero] at h
  exact h.trans (by gcongr)

/-- If the supports of `f i` shrink to `0`, their `L¹` norms stay bounded and their integrals
tend to `v`, then their Fourier transforms tend to `v` at every frequency. -/
theorem tendsto_fourier_of_support_subset {ι : Type*} {l : Filter ι} {f : ι → D → F}
    {r : ι → ℝ} {M : ℝ} {v : F} (hfr : ∀ᶠ i in l, support (f i) ⊆ closedBall 0 (r i))
    (hr : Tendsto r l (𝓝 0)) (hM : ∀ᶠ i in l, ∫ y, ‖f i y‖ ≤ M)
    (hv : Tendsto (fun i ↦ ∫ y, f i y) l (𝓝 v)) (b : D) :
    Tendsto (fun i ↦ 𝓕 (f i) b) l (𝓝 v) := by
  have hlim : Tendsto (fun i ↦ 2 * π * ‖b‖ * |r i| * M) l (𝓝 0) := by
    simpa using (hr.abs.const_mul (2 * π * ‖b‖)).mul_const M
  have hsub : Tendsto (fun i ↦ 𝓕 (f i) b - ∫ y, f i y) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [hfr, hM] with i hi hMi
    refine (norm_fourier_sub_integral_le hi b).trans ?_
    calc 2 * π * ‖b‖ * r i * ∫ y, ‖f i y‖ ≤ 2 * π * ‖b‖ * |r i| * ∫ y, ‖f i y‖ := by
          gcongr
          exact le_abs_self _
      _ ≤ 2 * π * ‖b‖ * |r i| * M := by gcongr
  simpa using hsub.add hv

end Real

namespace ContDiffBump

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

/-- The Fourier transform of a normalized bump function is bounded by one. -/
theorem norm_fourier_normed_le {c : D} (σ : ContDiffBump c) (b : D) :
    ‖𝓕 (fun y ↦ (σ.normed volume y : ℂ)) b‖ ≤ 1 := by
  refine (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_
  simp [abs_of_nonneg (σ.nonneg_normed _), σ.integral_normed]

/-- The Fourier transforms of normalized bump functions whose radii shrink to `0` tend to one at
every frequency. -/
theorem tendsto_fourier_normed {ι : Type*} {l : Filter ι} {σ : ι → ContDiffBump (0 : D)}
    (hσ : Tendsto (fun i ↦ (σ i).rOut) l (𝓝 0)) (b : D) :
    Tendsto (fun i ↦ 𝓕 (fun y ↦ ((σ i).normed volume y : ℂ)) b) l (𝓝 1) := by
  refine Real.tendsto_fourier_of_support_subset (r := fun i ↦ (σ i).rOut) (M := 1)
    (Eventually.of_forall fun i y hy ↦ ?_) hσ (Eventually.of_forall fun i ↦ ?_) ?_ b
  · refine ball_subset_closedBall ((σ i).support_normed_eq (μ := volume) ▸ ?_)
    exact fun h ↦ hy (by simp [h])
  · simp [abs_of_nonneg ((σ i).nonneg_normed _), (σ i).integral_normed]
  · simp only [integral_complex_ofReal, ContDiffBump.integral_normed, Complex.ofReal_one]
    exact tendsto_const_nhds

end ContDiffBump

namespace MeasureTheory.Integrable

open Module

variable {D F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F] {η : D → F}

/-- The Fourier transforms of the dilations `η_δ = δ⁻ᵈ η (δ⁻¹ •)` of an integrable kernel
converge pointwise to `∫ η` as `δ → 0⁺`. -/
theorem tendsto_fourier_comp_inv_smul (hη : Integrable η) (x : D) :
    Tendsto (fun δ : ℝ ↦ 𝓕 (fun ξ ↦ (δ ^ finrank ℝ D)⁻¹ • η (δ⁻¹ • ξ)) x)
      (𝓝[>] 0) (𝓝 (∫ ξ, η ξ)) := by
  -- For `δ > 0`, the transform of `η_δ` at `x` is the transform of `η` at `δ • x`.
  have h : Tendsto (fun δ : ℝ ↦ 𝓕 η (δ • x)) (𝓝[>] 0) (𝓝 (𝓕 η ((0 : ℝ) • x))) :=
    ((hη.continuous_fourier.comp (continuous_id.smul continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [zero_smul, Real.fourier_apply_zero] at h
  exact h.congr' (eventually_nhdsWithin_of_forall fun δ hδ ↦
    (TauCeti.fourier_inv_pow_finrank_smul_comp_inv_smul η hδ x).symm)

/-- The inverse Fourier transforms of the dilations `η_δ = δ⁻ᵈ η (δ⁻¹ •)` of an integrable kernel
converge pointwise to `∫ η` as `δ → 0⁺`. -/
theorem tendsto_fourierInv_comp_inv_smul (hη : Integrable η) (x : D) :
    Tendsto (fun δ : ℝ ↦ 𝓕⁻ (fun ξ ↦ (δ ^ finrank ℝ D)⁻¹ • η (δ⁻¹ • ξ)) x)
      (𝓝[>] 0) (𝓝 (∫ ξ, η ξ)) := by
  simpa only [Real.fourierInv_eq_fourier_neg] using hη.tendsto_fourier_comp_inv_smul (-x)

end MeasureTheory.Integrable

namespace TauCeti

variable {D F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A compactly supported frequency window, multiplied by a function viewed at shrinking scales
about a Lebesgue point, has inverse Fourier transform tending to the transform of the window
times the Lebesgue value. The convergence holds at every spatial point. -/
theorem tendsto_fourierInv_smul_comp_add_smul_of_tendsto_average_norm_sub
    {φ : D → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {g : D → F} {a : D} (hg : IntegrableAtFilter g (𝓝 a) volume) {v : F}
    (hv : Tendsto (fun r ↦ ⨍ ξ in ball a r, ‖g ξ - v‖) (𝓝[>] 0) (𝓝 0)) (z : D) :
    Tendsto (fun ε : ℝ ↦ 𝓕⁻ (fun ξ ↦ φ ξ • g (a + ε • ξ)) z)
      (𝓝[>] 0) (𝓝 (𝓕⁻ φ z • v)) := by
  let k : D → ℂ := fun ξ ↦ (𝐞 (-⟪ξ, z⟫) : ℂ) * φ (-ξ)
  have hkc : HasCompactSupport k := (hφc.comp_homeomorph (Homeomorph.neg D)).mul_left
  have hk : Continuous k := by fun_prop
  obtain ⟨K, hK⟩ := hkc.exists_bound_of_continuous hk
  have h := convolution_tendsto_right_of_tendsto_average_norm_sub k hk.aestronglyMeasurable
    hkc (ae_of_all _ hK) hg hv
  have hmass : ∫ ξ, k ξ = 𝓕⁻ φ z := by
    rw [← integral_neg_eq_self (fun ξ ↦ k ξ)]
    simp [k, Real.fourierInv_eq, Circle.smul_def]
  rw [hmass] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [integral_comp_inv_smul_smul hε k (fun y ↦ g (a - y))]
  -- The change of variable ξ ↦ -ξ turns the reflected convolution kernel into the
  -- inverse Fourier character, with the original frequency window.
  rw [← integral_neg_eq_self (fun ξ ↦ k ξ • g (a - ε • ξ))]
  simp [k, Real.fourierInv_eq, Circle.smul_def, mul_smul]

end TauCeti
