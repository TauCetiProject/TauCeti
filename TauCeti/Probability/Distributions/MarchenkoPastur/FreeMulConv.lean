/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Silverstein.Basic
public import TauCeti.Probability.FreeProbability.Law.S.Transform
import Mathlib.Analysis.Complex.Convex
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Distributions.MarchenkoPastur.SSeries

/-!
# Free multiplicative convolution with the Marchenko–Pastur law

Let `ν` be a compactly supported probability measure on `ℝ` of nonzero mean, and let
`μ = MP_y ⊠ ν` be its free multiplicative convolution with the Marchenko–Pastur law `MP_y`. When
`ν` is the limiting spectral law of population covariance matrices `T_p` and `p / n → y`,
Silverstein and Bai characterize the limiting spectral law of `T_p^{1/2} X Xᴴ T_p^{1/2} / n` by
Silverstein's equation for its companion transform (`TauCeti.Probability.IsSilversteinSolution`).
This file shows that `μ` satisfies that equation.

Since S-transforms are multiplicative and `S_{MP_y}(w) = 1 / (1 + y w)`, the S-transform of `μ` is
`S_μ(w) = S_ν(w) / (1 + y w)` near `0`. Inverting the ψ-transforms turns this into the
*subordination identity* `ψ_ν(z (1 + y ψ_μ(z))) = ψ_μ(z)` near `0`.

In terms of the resolvent transform `m_μ(ζ) = ∫ (x - ζ)⁻¹ dμ(x)` and the *companion transform*
`c(ζ) = y m_μ(ζ) - (1 - y) ζ⁻¹`, the substitution `z = ζ⁻¹` turns the subordination identity into
Silverstein's equation `ζ = -c(ζ)⁻¹ + y ∫ t / (1 + t c(ζ)) dν(t)`, at first only for `ζ` off the
real axis and large. On the upper half-plane the equation has a unique solution `s(ζ)`
(`TauCeti.Probability.existsUnique_isSilversteinSolution`), which depends analytically on `ζ`
(`TauCeti.Probability.exists_analyticOnNhd_isSilversteinSolution`). Since `i T c(i T) → -1` as
`T → ∞`, far up the imaginary axis `c` lies in the upper half-plane, so there it is the solution
`s`. Both `c` and `s` are analytic on the upper half-plane, so by the identity theorem `c = s`
there: for every `y ≥ 0`, the companion transform of `MP_y ⊠ ν` maps the upper half-plane into
itself and is the unique solution of Silverstein's equation.

## Main results

* `TauCeti.Probability.sTransform_marchenkoPastur_freeMulConv_eventuallyEq`:
  `S_{MP_y ⊠ ν}(w) = S_ν(w) / (1 + y w)` near `0`.
* `TauCeti.Probability.eventually_psiTransform_mul_one_add_mul_psiTransform`: the subordination
  identity `ψ_ν(z (1 + y ψ_μ(z))) = ψ_μ(z)` near `0`.
* `TauCeti.Probability.eventually_cobounded_eq_neg_inv_add_mul_integral`: Silverstein's equation
  for the companion transform of `MP_y ⊠ ν` at every large `ζ` off the real axis.
* `TauCeti.Probability.isSilversteinSolution_marchenkoPastur_freeMulConv`: for `Im ζ > 0`, the
  companion transform of `MP_y ⊠ ν` at `ζ` solves Silverstein's equation.

## References

* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), §3.1.3, (3.9).
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, §3.6.
* J. W. Silverstein, Z. D. Bai, *On the empirical distribution of eigenvalues of a class of large
  dimensional random matrices*, J. Multivariate Anal. 54 (1995), 175–192.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped NNReal Topology

namespace TauCeti.Probability

variable {y : ℝ≥0} {ν : Measure ℝ}

/-- The mean of `MP_y ⊠ ν` is the mean of `ν`. -/
private theorem integral_id_marchenkoPastur_freeMulConv [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) :
    ∫ x, x ∂((marchenkoPastur y).freeMulConv ν) = ∫ x, x ∂ν := by
  rw [Measure.integral_id_freeMulConv (isCompact_support_marchenkoPastur y)
    (ae_nonneg_marchenkoPastur y) hν, integral_id_marchenkoPastur, one_mul]

/-- **The S-transform of `MP_y ⊠ ν`.** For a compactly supported probability measure `ν` of
nonzero mean, the free multiplicative convolution `MP_y ⊠ ν` has S-transform
`S_{MP_y ⊠ ν}(w) = S_ν(w) / (1 + y w)` near `0`. -/
theorem sTransform_marchenkoPastur_freeMulConv_eventuallyEq (y : ℝ≥0) [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (hνm : ∫ x, x ∂ν ≠ 0) :
    ((marchenkoPastur y).freeMulConv ν).sTransform
        (by rwa [integral_id_marchenkoPastur_freeMulConv hν]) =ᶠ[𝓝 0]
      fun w ↦ ν.sTransform hνm w / (1 + y * w) := by
  have hy : ∀ᶠ w in 𝓝 (0 : ℂ), (y : ℝ) * ‖w‖ < 1 :=
    ((continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds one_pos)
  filter_upwards [Measure.sTransform_freeMulConv_eventuallyEq
    (isCompact_support_marchenkoPastur y) (ae_nonneg_marchenkoPastur y) hν (by simp) hνm, hy]
    with w hw hyw
  rw [hw, sTransform_marchenkoPastur y hyw, div_eq_mul_inv, mul_comm]

/-- **Subordination for `MP_y ⊠ ν`.** For a compactly supported probability measure `ν` of nonzero
mean and `μ = MP_y ⊠ ν`, `ψ_ν(z (1 + y ψ_μ(z))) = ψ_μ(z)` for `z` near `0`. -/
theorem eventually_psiTransform_mul_one_add_mul_psiTransform [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (hνm : ∫ x, x ∂ν ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ν.psiTransform
        (z * (1 + ((y : ℝ) : ℂ) * ((marchenkoPastur y).freeMulConv ν).psiTransform z)) =
      ((marchenkoPastur y).freeMulConv ν).psiTransform z := by
  have := Measure.isProbabilityMeasure_freeMulConv (isCompact_support_marchenkoPastur y)
    (ae_nonneg_marchenkoPastur y) hν
  have hμc := Measure.isCompact_support_freeMulConv (marchenkoPastur y) ν
  have hμm : ∫ x, x ∂((marchenkoPastur y).freeMulConv ν) ≠ 0 := by
    rwa [integral_id_marchenkoPastur_freeMulConv hν]
  have hψ : Tendsto ((marchenkoPastur y).freeMulConv ν).psiTransform (𝓝 0) (𝓝 0) := by
    simpa using (Measure.analyticAt_psiTransform hμc).continuousAt.tendsto
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w ≠ 0 ∧ 1 + ((y : ℝ) : ℂ) * w ≠ 0 :=
    ((continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)).and
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
        (by simp))
  filter_upwards [Measure.eventually_psiTransform_mul_sTransform_psiTransform hμc hμm,
    hψ.eventually (sTransform_marchenkoPastur_freeMulConv_eventuallyEq y hν hνm),
    hψ.eventually (Measure.eventually_psiTransform_mul_sTransform_div hν hνm),
    hψ.eventually h1] with z hz hSz hνz ⟨h1z, h2z⟩
  set w := ((marchenkoPastur y).freeMulConv ν).psiTransform z
  -- Substituting `S_μ(w) = S_ν(w) / (1 + y w)` into `w S_μ(w) = (1 + w) z` gives
  -- `z (1 + y w) = w S_ν(w) / (1 + w)`, at which `ψ_ν` takes the value `w`.
  rw [hSz, mul_div_assoc', div_eq_iff h2z] at hz
  have key : z * (1 + ((y : ℝ) : ℂ) * w) = w * ν.sTransform hνm w / (1 + w) := by
    rw [eq_div_iff h1z, hz]
    ring
  rw [key, hνz]

/-- **Silverstein's equation near infinity.** Let `ν` be a compactly supported probability measure
of nonzero mean and `μ = MP_y ⊠ ν`. For every large `ζ` off the real axis, the companion transform
`c = y m_μ(ζ) - (1 - y) ζ⁻¹` of `μ` satisfies `ζ = -c⁻¹ + y ∫ t / (1 + t c) dν(t)`. -/
theorem eventually_cobounded_eq_neg_inv_add_mul_integral [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (hνm : ∫ x, x ∂ν ≠ 0) :
    ∀ᶠ ζ : ℂ in Bornology.cobounded ℂ, ζ.im ≠ 0 →
      ζ = -((y : ℝ) * resolventTransform ((marchenkoPastur y).freeMulConv ν) ζ -
          (1 - (y : ℝ)) * ζ⁻¹)⁻¹ +
        (y : ℝ) * ∫ t, (t : ℂ) / (1 + t * ((y : ℝ) *
          resolventTransform ((marchenkoPastur y).freeMulConv ν) ζ - (1 - (y : ℝ)) * ζ⁻¹)) ∂ν := by
  have := Measure.isProbabilityMeasure_freeMulConv (isCompact_support_marchenkoPastur y)
    (ae_nonneg_marchenkoPastur y) hν
  filter_upwards [tendsto_inv₀_cobounded.eventually
    (eventually_psiTransform_mul_one_add_mul_psiTransform (y := y) hν hνm)] with ζ hζ hζim
  set μ := (marchenkoPastur y).freeMulConv ν
  obtain ⟨m, hm⟩ : ∃ m, m = ((y : ℝ) : ℂ) * resolventTransform μ ζ - (1 - ((y : ℝ) : ℂ)) * ζ⁻¹ :=
    ⟨_, rfl⟩
  rw [← hm]
  have hζ0 : ζ ≠ 0 := fun h ↦ hζim (by simp [h])
  have hζζ : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
  -- `ψ_μ(ζ⁻¹) = -1 - ζ m_μ(ζ)`, so the argument `ζ⁻¹ (1 + y ψ_μ(ζ⁻¹))` of `ψ_ν` is `-m`.
  have hψμ : μ.psiTransform ζ⁻¹ = -1 - ζ * resolventTransform μ ζ := by
    simp [Measure.psiTransform_inv hζim]
  have harg : ζ⁻¹ * (1 + ((y : ℝ) : ℂ) * μ.psiTransform ζ⁻¹) = -m := by
    rw [hψμ, hm]
    linear_combination -(((y : ℝ) : ℂ) * resolventTransform μ ζ) * hζζ
  -- `ψ_ν(-m) = -m ∫ t / (1 + t m) dν(t)`.
  have hψν : ν.psiTransform (-m) = -m * ∫ t, (t : ℂ) / (1 + t * m) ∂ν := by
    rw [Measure.psiTransform_def, ← integral_const_mul]
    congr 1 with t
    ring
  rw [harg, hψν, hψμ] at hζ
  -- So `-m I = -1 - ζ m_μ(ζ)` for `I = ∫ t / (1 + t m) dν(t)`, that is `ζ m = y m I - 1`.
  have hlin : ζ * m = ((y : ℝ) : ℂ) * m * ∫ t, (t : ℂ) / (1 + t * m) ∂ν - 1 := by
    linear_combination ((y : ℝ) : ℂ) * hζ + ζ * hm - (1 - ((y : ℝ) : ℂ)) * hζζ
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hlin
  linear_combination m⁻¹ * hlin -
    (ζ - ((y : ℝ) : ℂ) * ∫ t, (t : ℂ) / (1 + t * m) ∂ν) * mul_inv_cancel₀ hm0

/-- For a probability measure `μ`, the companion transform `c(ζ) = y m_μ(ζ) - (1 - y) ζ⁻¹`
satisfies `i T c(i T) → -1` as `T → ∞`. -/
private theorem tendsto_mul_I_mul_companion (y : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun T : ℝ ↦ T * Complex.I * (((y : ℝ) : ℂ) * resolventTransform μ (T * Complex.I) -
      (1 - ((y : ℝ) : ℂ)) * (T * Complex.I)⁻¹)) atTop (𝓝 (-1)) := by
  have h := ((tendsto_mul_I_mul_resolventTransform (μ := μ)).const_mul ((y : ℝ) : ℂ)).sub_const
    (1 - ((y : ℝ) : ℂ))
  have hval : ((y : ℝ) : ℂ) * -1 - (1 - ((y : ℝ) : ℂ)) = -1 := by ring
  rw [probReal_univ, Complex.ofReal_one, hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT : (T : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hT.ne') Complex.I_ne_zero
  linear_combination (1 - ((y : ℝ) : ℂ)) * mul_inv_cancel₀ hT

/-- **The companion transform of `MP_y ⊠ ν` solves Silverstein's equation.** Let `ν` be a
compactly supported probability measure of nonzero mean and `μ = MP_y ⊠ ν`. For `ζ` in the upper
half-plane, the companion transform `y m_μ(ζ) - (1 - y) ζ⁻¹` of `μ` lies in the upper half-plane
and solves Silverstein's equation for `ν`, `y` and `ζ`; by
`TauCeti.Probability.IsSilversteinSolution.unique` it is the only solution. -/
theorem isSilversteinSolution_marchenkoPastur_freeMulConv [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (hνm : ∫ x, x ∂ν ≠ 0) {ζ : ℂ} (hζ : 0 < ζ.im) :
    IsSilversteinSolution ν y ζ (((y : ℝ) : ℂ) *
      resolventTransform ((marchenkoPastur y).freeMulConv ν) ζ - (1 - ((y : ℝ) : ℂ)) * ζ⁻¹) := by
  have := Measure.isProbabilityMeasure_freeMulConv (isCompact_support_marchenkoPastur y)
    (ae_nonneg_marchenkoPastur y) hν
  set μ := (marchenkoPastur y).freeMulConv ν
  set c : ℂ → ℂ := fun ζ ↦ ((y : ℝ) : ℂ) * resolventTransform μ ζ - (1 - ((y : ℝ) : ℂ)) * ζ⁻¹
  set U : Set ℂ := {ζ | 0 < ζ.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  -- Silverstein's equation has a solution `s ζ` at every `ζ ∈ U`, analytic in `ζ`.
  obtain ⟨s, hsA, hs⟩ := exists_analyticOnNhd_isSilversteinSolution (y := y)
    ((Measure.IsMomentDeterminate.of_isCompact_of_measure_compl_eq_zero hν
      Measure.measure_compl_support).integrable_pow 2)
  -- The companion transform `c` is analytic on `U`.
  have hcA : AnalyticOnNhd ℂ c U := fun ζ hζ ↦
    (analyticAt_const.mul (analyticOnNhd_resolventTransform_setOf_im_pos ζ hζ)).sub
      (analyticAt_const.mul (analyticAt_inv fun h ↦ by simp [U, h] at hζ))
  -- Since `iT c(iT) → -1` as `T → ∞`, far up the imaginary axis `c` lies in the upper half-plane.
  have hlim : Tendsto (fun T : ℝ ↦ T * Complex.I * c (T * Complex.I)) atTop (𝓝 (-1)) :=
    tendsto_mul_I_mul_companion y μ
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1
    (eventually_cobounded_eq_neg_inv_add_mul_integral (y := y) hν hνm)
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  rw [Complex.neg_re, Complex.one_re] at hre
  obtain ⟨T, ⟨hTre, hTR⟩, hT0⟩ := ((hre.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).and
    (eventually_gt_atTop R)).and (eventually_gt_atTop 0) |>.exists
  set ζ₁ : ℂ := T * Complex.I
  have hζ₁ : ζ₁ ∈ U := by simpa [U, ζ₁] using hT0
  have hc₁ : 0 < (c ζ₁).im := by
    have hre₁ : (ζ₁ * c ζ₁).re = -(T * (c ζ₁).im) := by simp [ζ₁, Complex.mul_re]
    have h1 : (ζ₁ * c ζ₁).re < 0 := hTre
    nlinarith
  -- Near `ζ₁`, `c` solves Silverstein's equation in the upper half-plane, so it agrees with `s`.
  have hcs : c =ᶠ[𝓝 ζ₁] s := by
    have hnorm : ζ₁ ∈ {w : ℂ | R < ‖w‖} := by
      simpa [ζ₁, abs_of_pos hT0] using hTR
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm,
      hUo.mem_nhds hζ₁, continuousAt_const.eventually_lt
        (Complex.continuous_im.continuousAt.comp (hcA ζ₁ hζ₁).continuousAt) hc₁]
      with w hwR hwU hwc
    exact IsSilversteinSolution.unique ⟨hwc, hR (x := w) hwR.le hwU.ne'⟩ (hs w hwU) hwU
  -- By the identity theorem `c = s` on the connected set `U`.
  have hcs' := hcA.eqOn_of_preconnected_of_eventuallyEq hsA
    (convex_halfSpace_im_gt 0).isPreconnected hζ₁ hcs hζ
  have h := hs ζ hζ
  rw [← hcs'] at h
  exact h

end TauCeti.Probability
