/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.PointPair.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.TestFunction
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.LogSingularity

/-!
# The point-pair invariant is a fundamental solution of `Δ - s (1 - s)`

For `0 < re s` the point-pair invariant `g_s(z, w) = -2 Q_{s-1}(cosh d(z, w))` of Gross and Zagier
satisfies `Δ g_s = s (1 - s) g_s` off the diagonal, where `Δ = -y² (∂ₓ² + ∂ᵧ²)`. On the diagonal it
has a logarithmic singularity: as `w → z`,

`g_s(z, w) = log |z - w|² + 2 (ψ(s) - ψ(1)) - log (2 Im z)² + o(1)`,

with `ψ` the digamma function. This file computes the resulting point source. In the sense of
distributions, for the invariant measure `dμ = dx dy / y²`,

`(Δ_w - s (1 - s)) g_s(z, w) = -4π δ_z`:

for every smooth function `φ` with compact support in `ℍ`,
`∫ g_s(z, w) (Δ φ - s (1 - s) φ)(w) dμ(w) = -4π φ(z)`. So `-(4π)⁻¹ g_s` is the kernel that inverts
`Δ - s (1 - s)` on test functions. The normalization of the Green functions of the quotients
`Γ \ ℍ`, which are sums of `g_s` over orbits, rests on the constant `-4π`.

The factor `y²` of `Δ` cancels the density of `μ`, so the statement is one about the Euclidean
Laplacian of `w ↦ g_s(z, w)`, and it follows from the distributional Laplacian of a function with a
logarithmic singularity (`ContDiffOn.integral_laplacian_smul_eq_add_of_tendsto_sub_log_complex`).

## Main results

* `TauCeti.UpperHalfPlane.tendsto_pointPairInvariant_sub_log`: the expansion of `g_s` at the
  diagonal.
* `TauCeti.UpperHalfPlane.locallyIntegrable_pointPairInvariant_right`: `g_s(z, ·)` is locally
  integrable on `ℍ`.
* `TauCeti.UpperHalfPlane.integral_pointPairInvariant_mul_hyperbolicLaplacian_sub`: the point
  source, `(Δ - s (1 - s)) g_s(z, ·) = -4π δ_z`.

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
  Chapter II, §2, (2.4) and (2.7)–(2.9).
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §1.9 (the Green function of the free space).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate Distributions Laplacian Real

namespace TauCeti.UpperHalfPlane

variable {s : ℂ}

/-- **The logarithmic singularity of the point-pair invariant.** For `0 < re s`,
`g_s(z, w) - log |z - w|²` tends to `2 (ψ(s) - ψ(1)) - log (2 Im z)²` as `w → z`, where `ψ` is the
digamma function. -/
theorem tendsto_pointPairInvariant_sub_log (hs : 0 < s.re) (z : ℍ) :
    Tendsto (fun w : ℍ ↦ pointPairInvariant s z w - Real.log (dist (z : ℂ) w ^ 2)) (𝓝[≠] z)
      (𝓝 (2 * (digamma s - digamma 1) - Real.log ((2 * z.im) ^ 2))) := by
  have hν : -1 < (s - 1).re := by simp; linarith
  -- `g_s - g_1` has a limit, by the comparison of `Q_{s-1}` with `Q₀`.
  have ht : Tendsto (fun w : ℍ ↦ Real.cosh (dist z w)) (𝓝[≠] z) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun w : ℍ ↦ Real.cosh (dist z w) := by fun_prop
      simpa using (h.tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact Real.one_lt_cosh.2 (dist_pos.2 (Ne.symm hw)).ne'
  have h₁ := ((tendsto_legendreQ_sub_legendreQ_zero_nhdsGT_one hν).comp ht).const_mul (-2)
  -- `g_1 - log |z - w|² = -log |z - conj w|²`, which is continuous at `w = z`.
  have hconj : dist (z : ℂ) (conj (z : ℂ)) = 2 * z.im := by
    rw [Complex.dist_self_conj, coe_im, abs_of_pos z.im_pos]
  have h₂ : Tendsto (fun w : ℍ ↦ ((Real.log (dist (z : ℂ) (conj (w : ℂ)) ^ 2) : ℝ) : ℂ)) (𝓝[≠] z)
      (𝓝 (Real.log ((2 * z.im) ^ 2) : ℝ)) := by
    have hc : ContinuousAt (fun w : ℍ ↦ Real.log (dist (z : ℂ) (conj (w : ℂ)) ^ 2)) z := by
      refine ContinuousAt.log (by fun_prop) ?_
      rw [hconj]
      exact pow_ne_zero 2 (mul_ne_zero two_ne_zero z.im_pos.ne')
    rw [← hconj]
    exact (continuous_ofReal.continuousAt.comp hc).tendsto.mono_left nhdsWithin_le_nhds
  convert (h₁.sub h₂).congr' ?_ using 2
  · rw [sub_add_cancel]
    ring
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hzw : dist (z : ℂ) w ≠ 0 := by
    rw [dist_ne_zero]
    exact fun h ↦ hw (UpperHalfPlane.ext h.symm)
  have hzw' : dist (z : ℂ) (conj (w : ℂ)) ≠ 0 := by
    rw [dist_ne_zero]
    intro h
    have := congrArg Complex.im h
    simp only [coe_im, conj_im] at this
    linarith [z.im_pos, w.im_pos]
  have hone := pointPairInvariant_one z w
  rw [Real.log_div (pow_ne_zero 2 hzw) (pow_ne_zero 2 hzw'), pointPairInvariant_def, sub_self,
    ofReal_sub] at hone
  simp only [Function.comp_apply, pointPairInvariant_def]
  linear_combination -hone

/-- The point-pair invariant read through `ofComplex` in its second variable has a logarithmic
singularity at `z`. -/
private theorem tendsto_pointPairInvariant_comp_ofComplex_sub_log (hs : 0 < s.re) (z : ℍ) :
    Tendsto (fun w ↦ (pointPairInvariant s z ∘ ofComplex) w - Real.log ‖w - z‖ • (2 : ℂ))
      (𝓝[≠] (z : ℂ)) (𝓝 (2 * (digamma s - digamma 1) - Real.log ((2 * z.im) ^ 2))) := by
  have hmap : map UpperHalfPlane.coe (𝓝[≠] z) = 𝓝[≠] (z : ℂ) := by
    rw [isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq]
    refine nhdsWithin_eq_nhdsWithin (z.im_pos : (z : ℂ) ∈ upperHalfPlaneSet)
      isOpen_upperHalfPlaneSet ?_
    ext w
    refine and_congr_left fun hw ↦ ⟨?_, fun hwz ↦
      ⟨⟨w, hw⟩, fun h ↦ hwz (congrArg UpperHalfPlane.coe h), rfl⟩⟩
    rintro ⟨τ, hτ, rfl⟩ h
    exact hτ (UpperHalfPlane.ext h)
  rw [← hmap, tendsto_map'_iff]
  refine (tendsto_pointPairInvariant_sub_log hs z).congr fun w ↦ ?_
  simp only [Function.comp_apply, ofComplex_apply, dist_comm (z : ℂ), dist_eq_norm, Real.log_pow,
    real_smul]
  push_cast
  ring

/-- Off `z`, the point-pair invariant read through `ofComplex` in its second variable is `C²`. -/
private theorem contDiffOn_pointPairInvariant_comp_ofComplex (hs : 0 < s.re) (z : ℍ) :
    ContDiffOn ℝ 2 (pointPairInvariant s z ∘ ofComplex) (upperHalfPlaneOpens \ {(z : ℂ)}) := by
  rintro w ⟨hw, hwz⟩
  lift w to ℍ using mem_upperHalfPlaneOpens.1 hw
  exact (contDiffAt_pointPairInvariant_right hs fun h ↦
    hwz (congrArg _ h.symm)).contDiffWithinAt

private theorem locallyIntegrableOn_pointPairInvariant_comp_ofComplex (hs : 0 < s.re) (z : ℍ) :
    LocallyIntegrableOn (pointPairInvariant s z ∘ ofComplex) upperHalfPlaneOpens :=
  locallyIntegrableOn_of_tendsto_sub_log
    (contDiffOn_pointPairInvariant_comp_ofComplex hs z).continuousOn
    (tendsto_pointPairInvariant_comp_ofComplex_sub_log hs z)

/-- The point-pair invariant is locally integrable in its second variable, for `0 < re s`: its
singularity on the diagonal is logarithmic. -/
theorem locallyIntegrable_pointPairInvariant_right (hs : 0 < s.re) (z : ℍ) :
    LocallyIntegrable (pointPairInvariant s z) := by
  rw [locallyIntegrable_iff_locallyIntegrableOn_comp_ofComplex, ← coe_upperHalfPlaneOpens]
  exact locallyIntegrableOn_pointPairInvariant_comp_ofComplex hs z

/-- The point-pair invariant is locally integrable in its first variable, for `0 < re s`. -/
theorem locallyIntegrable_pointPairInvariant_left (hs : 0 < s.re) (w : ℍ) :
    LocallyIntegrable fun z ↦ pointPairInvariant s z w := by
  simpa only [pointPairInvariant_comm s _ w] using locallyIntegrable_pointPairInvariant_right hs w

/-- Off `z`, the Euclidean Laplacian of `w ↦ g_s(z, w)` is `-s (1 - s) g_s(z, w) / (Im w)²`. -/
private theorem ae_laplacian_pointPairInvariant_comp_ofComplex (hs : 0 < s.re) (z : ℍ) :
    ∀ᵐ w, w ∈ (upperHalfPlaneOpens : Set ℂ) → Δ (pointPairInvariant s z ∘ ofComplex) w =
      -(s * (1 - s)) * ((w.im : ℂ) ^ 2)⁻¹ * (pointPairInvariant s z ∘ ofComplex) w := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (z : ℂ))] with w hwz hw
  lift w to ℍ using mem_upperHalfPlaneOpens.1 hw
  have h := hyperbolicLaplacian_pointPairInvariant_right hs
    (z := z) (w := w) fun h ↦ hwz (congrArg _ h.symm)
  rw [hyperbolicLaplacian_apply] at h
  have him : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 w.im_pos.ne'
  rw [Function.comp_apply, ofComplex_apply, coe_im]
  field_simp
  linear_combination -h

/-- The Euclidean Laplacian of `w ↦ g_s(z, w)` is locally integrable on the upper half-plane. -/
private theorem locallyIntegrableOn_laplacian_pointPairInvariant_comp_ofComplex (hs : 0 < s.re)
    (z : ℍ) :
    LocallyIntegrableOn (Δ (pointPairInvariant s z ∘ ofComplex)) upperHalfPlaneOpens := by
  refine ((locallyIntegrableOn_pointPairInvariant_comp_ofComplex hs z).continuousOn_mul
    (g := fun w : ℂ ↦ -(s * (1 - s)) * ((w.im : ℂ) ^ 2)⁻¹) ?_
    upperHalfPlaneOpens.isOpen.isLocallyClosed).congr
      ((ae_restrict_iff' upperHalfPlaneOpens.isOpen.measurableSet).2 ?_)
  · exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun w hw ↦
      pow_ne_zero 2 (ofReal_ne_zero.2 (mem_upperHalfPlaneOpens.1 hw).ne'))
  · filter_upwards [ae_laplacian_pointPairInvariant_comp_ofComplex hs z] with w hw hwΩ
    exact (hw hwΩ).symm

/-- **The point-pair invariant is a fundamental solution.** For `0 < re s`, a point `z` of `ℍ` and a
smooth function `φ` with compact support in `ℍ`,
`∫ g_s(z, w) (Δ φ(w) - s (1 - s) φ(w)) dμ(w) = -4π φ(z)`, where `Δ = -y² (∂ₓ² + ∂ᵧ²)` and `μ` is the
invariant measure `dx dy / y²`: in the sense of distributions,
`(Δ - s (1 - s)) g_s(z, ·) = -4π δ_z`. -/
theorem integral_pointPairInvariant_mul_hyperbolicLaplacian_sub (hs : 0 < s.re) (z : ℍ)
    (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ∫ w, pointPairInvariant s z w *
        (hyperbolicLaplacian (restrictTestFunction φ) w - s * (1 - s) * φ w) = -4 * π * φ z := by
  set u : ℂ → ℂ := pointPairInvariant s z ∘ ofComplex
  have hΩ : MeasurableSet (upperHalfPlaneOpens : Set ℂ) := upperHalfPlaneOpens.isOpen.measurableSet
  have hu := locallyIntegrableOn_pointPairInvariant_comp_ofComplex hs z
  have hΔ := locallyIntegrableOn_laplacian_pointPairInvariant_comp_ofComplex hs z
  have h := (contDiffOn_pointPairInvariant_comp_ofComplex hs z)
    |>.integral_laplacian_smul_eq_add_of_tendsto_sub_log_complex
      (tendsto_pointPairInvariant_comp_ofComplex_sub_log hs z) hΔ φ
  have hi₁ : Integrable fun w ↦ φ w • Δ u w :=
    φ.integrable_bilin (𝕜 := ℝ) (ContinuousLinearMap.mul ℝ ℂ) hΔ
  have hi₂ : Integrable fun w ↦ Δ (φ : ℂ → ℂ) w • u w := by
    have hφ : ContDiff ℝ 2 (φ : ℂ → ℂ) := φ.contDiff.of_le (by simp)
    exact hu.integrable_smul_left_of_hasCompactSupport hφ.continuous_laplacian.continuousOn
      φ.hasCompactSupport.laplacian ((tsupport_laplacian_subset _).trans φ.tsupport_subset)
  calc ∫ w, pointPairInvariant s z w *
        (hyperbolicLaplacian (restrictTestFunction φ) w - s * (1 - s) * φ w)
      = ∫ w in upperHalfPlaneOpens, φ w • Δ u w - Δ (φ : ℂ → ℂ) w • u w := by
        rw [integral_eq_setIntegral_inv_im_sq_smul, ← coe_upperHalfPlaneOpens]
        refine setIntegral_congr_ae hΩ ?_
        filter_upwards [ae_laplacian_pointPairInvariant_comp_ofComplex hs z] with w hw hwΩ
        lift w to ℍ using mem_upperHalfPlaneOpens.1 hwΩ
        have hφ : Δ (restrictTestFunction φ ∘ ofComplex) w = Δ (φ : ℂ → ℂ) w := by
          refine (InnerProductSpace.laplacian_congr_nhds ?_).self_of_nhds
          filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds w.im_pos] with v hv
          simp [ofComplex_apply_of_im_pos (show 0 < v.im from hv)]
        have him : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 w.im_pos.ne'
        rw [hw hwΩ, ofComplex_apply, hyperbolicLaplacian_apply, hφ]
        simp only [u, Function.comp_apply, ofComplex_apply, smul_eq_mul, real_smul, coe_im]
        push_cast
        field_simp
        ring
    _ = ∫ w, φ w • Δ u w - Δ (φ : ℂ → ℂ) w • u w := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
        rw [φ.zero_on_compl hw, laplacian_of_notMem_tsupport fun h ↦ hw (φ.tsupport_subset h)]
        simp
    _ = -4 * π * φ z := by
        rw [integral_sub hi₁ hi₂, h]
        simp only [smul_eq_mul]
        ring

end TauCeti.UpperHalfPlane
