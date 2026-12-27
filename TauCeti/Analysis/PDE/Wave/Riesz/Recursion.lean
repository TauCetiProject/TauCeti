/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Riesz.Holomorphy
public import TauCeti.Analysis.PDE.Wave.Operator
import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The recursion `□R(α + 2) = R(α)` for Minkowski Riesz functions

On Minkowski space `ℝ × E`, `n = dim E`, the Riesz functions `R(α)` of
`TauCeti.Minkowski.rieszFunction` satisfy `□R(α + 2) = R(α)` as distributions on the half-plane
`Re α > n - 1` where both are locally integrable: for every compactly supported `C²` function `φ`,

`∫ R(α + 2) □φ = ∫ R(α) φ`,

with `□ = ∂ₜ² - Δ` the wave operator `TauCeti.waveOp`. Since both sides are holomorphic in `α`,
this identity is what continues `α ↦ ∫ R(α) φ` to an entire function by
`R(α)[φ] = R(α + 2k)[□ᵏφ]`, and what makes `R(2)` a fundamental solution of `□` once `R(0) = δ₀`
is known.

## Main results

All declarations are in the namespace `TauCeti.Minkowski`.

* `hasFDerivAt_rieszFunction_add_two_of_norm_lt`: for `α ≠ 0`, in the open future cone
  `∂R(α + 2) = -α⁻¹ R(α) η(p, ·)`, `η` the Lorentz form.
* `hasFDerivAt_rieszFunction_add_two`, `contDiff_rieszFunction_add_two`: for `Re α > n + 1`,
  `R(α + 2)` is `C¹` on all of Minkowski space, with `∂R(α + 2) = -α⁻¹ R(α) η(p, ·)`, `η` the
  Lorentz form; that is, `2α ∂_μR(α + 2) = R(α) ∂_μγ` with `γ(t, x) = t² - ‖x‖²`.
* `integral_rieszFunction_mul_comp_smul`: `∫ R(α)(p) φ(c p) dp = c^{-α} ∫ R(α) φ` for `c > 0` and
  any Haar measure.
* `integral_rieszFunction_mul_fderiv_apply_self`: Euler's identity
  `∫ R(α)(p) ∂φ(p) p = -α ∫ R(α) φ` for `Re α > n - 1`.
* `integral_rieszFunction_add_two_mul_waveOp`: the recursion `∫ R(α + 2) □φ = ∫ R(α) φ` for
  `Re α > n - 1`.

## Implementation notes

For `Re α > n + 1` the function `R(α + 2)` is `C¹`, so one integration by parts in each
coordinate direction gives `∫ R(α + 2) □φ = -α⁻¹ ∫ R(α)(p) ∂φ(p) p`: the time and space
components of `∂R(α + 2)` are `-α⁻¹ R(α)` times `-t` and `xᵢ`, and the signs of `□` assemble them
into the radial derivative `∂φ(p) p`. Euler's identity, the derivative at `c = 1` of the scaling
law that follows from the homogeneity `TauCeti.Minkowski.rieszFunction_smul`, turns this into
`∫ R(α) φ`. On the light cone the differentiability of `R(α + 2)` comes from the bound
`|R(α + 2)| ≤ |C(α + 2, n)| |γ|^s` with `s = (Re α + 1 - n)/2 > 1`. Both sides of the recursion
are holomorphic on `Re α > n - 1` by `TauCeti.Minkowski.analyticOnNhd_integral_rieszFunction_mul`,
so the identity theorem extends it from `Re α > n + 1` to that half-plane, which avoids the
singular behaviour of `R(α + 2)` on the cone for smaller `Re α`.

## References

* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*,
  EMS, 2007, Lemma 1.2.2 and Proposition 1.2.4.
* M. Riesz, *L'intégrale de Riemann–Liouville et le problème de Cauchy*, Acta Math. **81** (1949).
-/

public section

open Complex Filter MeasureTheory Module Set
open scoped Topology ContDiff Laplacian InnerProductSpace

namespace TauCeti.Minkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `γ(t, x) = t² - ‖x‖²` is `TauCeti.minkowskiNormSq`, whose derivative is `-2 η(p, ·)`. -/
private theorem hasFDerivAt_sq_sub_sq_norm (p : ℝ × E) :
    HasFDerivAt (fun q : ℝ × E ↦ q.1 ^ 2 - ‖q.2‖ ^ 2) (-2 • lorentzForm p) p := by
  rw [show (fun q : ℝ × E ↦ q.1 ^ 2 - ‖q.2‖ ^ 2) = minkowskiNormSq from
    funext fun q ↦ (minkowskiNormSq_def q).symm]
  exact hasFDerivAt_minkowskiNormSq p

/-- The half-plane `Re α > n + 1` does not contain `α = 0`. -/
private theorem ne_zero_of_finrank_add_one_lt_re {α : ℂ} (hα : (finrank ℝ E : ℝ) + 1 < α.re) :
    α ≠ 0 := by
  rintro rfl
  simp only [zero_re] at hα
  linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ finrank ℝ E)]

/-- **The derivative of the Riesz function in the open future cone.** For `α ≠ 0` and
`‖x‖ < t`, `R(α + 2)` is differentiable at `p = (t, x)` with `∂R(α + 2) = -α⁻¹ R(α) η(p, ·)`, `η`
the Minkowski (Lorentz) form; equivalently `2α ∂_μR(α + 2) = R(α) ∂_μγ`, `γ(t, x) = t² - ‖x‖²`. -/
theorem hasFDerivAt_rieszFunction_add_two_of_norm_lt {α : ℂ} (hα : α ≠ 0) {p : ℝ × E}
    (hp : ‖p.2‖ < p.1) :
    HasFDerivAt (rieszFunction (α + 2))
      ((lorentzForm p).smulRight (-(α⁻¹ * rieszFunction α p))) p := by
  set n := finrank ℝ E
  -- In the open future cone, `R(α + 2)` is `C(α + 2, n) γ^w`, `w = (α + 1 - n)/2`.
  have hγ := sq_sub_sq_norm_pos hp
  have hloc : rieszFunction (α + 2) =ᶠ[𝓝 p] fun q : ℝ × E ↦ rieszConst n (α + 2) *
      ((q.1 ^ 2 - ‖q.2‖ ^ 2 : ℝ) : ℂ) ^ ((α + 2 - n - 1) / 2) := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_fst).mem_nhds hp] with q hq
    exact rieszFunction_of_norm_lt hq
  have hd := ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_sq_sub_sq_norm p)
  have hc := ((hasStrictDerivAt_cpow_const (c := (α + 2 - n - 1) / 2)
    (ofReal_mem_slitPlane.2 hγ)).hasDerivAt.comp_hasFDerivAt
    p hd).const_mul (rieszConst n (α + 2))
  refine (hc.congr_of_eventuallyEq hloc).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hw : (α + 2 - n - 1) / 2 - 1 = (α - n - 1) / 2 := by ring
  simp only [rieszFunction_of_norm_lt hp, hw]
  rw [rieszConst_eq_mul_rieszConst_add_two n α]
  simp
  field_simp
  ring

/-- On the light cone `‖x‖ = t`, the derivative of `R(α + 2)` vanishes for `Re α > n + 1`:
`‖R(α + 2)(q)‖ ≤ ‖C(α + 2, n)‖ |γ(q)|^s` with `s = (Re α + 1 - n)/2 > 1`, and `γ(q) = O(q - p)`. -/
private theorem hasFDerivAt_rieszFunction_add_two_of_norm_eq {α : ℂ}
    (hα : (finrank ℝ E : ℝ) + 1 < α.re) {p : ℝ × E} (hp : ‖p.2‖ = p.1) :
    HasFDerivAt (rieszFunction (α + 2)) (0 : ℝ × E →L[ℝ] ℂ) p := by
  set n := finrank ℝ E
  set s : ℝ := ((α + 2).re - n - 1) / 2 with hsdef
  have hs : 1 < s := by
    simp only [hsdef, add_re, re_ofNat]
    linarith
  have hγp : p.1 ^ 2 - ‖p.2‖ ^ 2 = 0 := by rw [hp]; ring
  obtain ⟨K, hK0, hK⟩ := (hasFDerivAt_sq_sub_sq_norm p).isBigO_sub.exists_pos
  set C := ‖rieszConst n (α + 2)‖
  have hbound : ∀ᶠ q in 𝓝 p, ‖q - p‖⁻¹ * ‖rieszFunction (α + 2) q‖ ≤
      C * K ^ s * ‖q - p‖ ^ (s - 1) := by
    filter_upwards [hK.bound] with q hq
    simp only [hγp, sub_zero, Real.norm_eq_abs] at hq
    have hR : ‖rieszFunction (α + 2) q‖ ≤ C * (K * ‖q - p‖) ^ s := by
      rcases lt_or_ge ‖q.2‖ q.1 with h | h
      · rw [norm_rieszFunction_of_norm_lt h]
        have hγ := sq_sub_sq_norm_pos h
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hγ.le
          ((le_abs_self _).trans hq) (by linarith)) (norm_nonneg _)
      · rw [rieszFunction_of_le h, norm_zero]
        positivity
    rcases eq_or_ne ‖q - p‖ 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith)]
      simp
    calc ‖q - p‖⁻¹ * ‖rieszFunction (α + 2) q‖ ≤ ‖q - p‖⁻¹ * (C * (K * ‖q - p‖) ^ s) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
      _ = C * K ^ s * ‖q - p‖ ^ (s - 1) := by
          rw [Real.mul_rpow hK0.le (norm_nonneg _), Real.rpow_sub_one hd]
          field_simp
  have hlim : Tendsto (fun q : ℝ × E ↦ C * K ^ s * ‖q - p‖ ^ (s - 1)) (𝓝 p) (𝓝 0) := by
    have h0 : Tendsto (fun q : ℝ × E ↦ ‖q - p‖) (𝓝 p) (𝓝 0) := by
      simpa using ((continuous_id.sub continuous_const).norm.tendsto p :
        Tendsto (fun q : ℝ × E ↦ ‖q - p‖) (𝓝 p) (𝓝 ‖p - p‖))
    have h1 := ((Real.continuousAt_rpow_const 0 (s - 1) (Or.inr (by linarith))).tendsto.comp
      h0).const_mul (C * K ^ s)
    simpa [Real.zero_rpow (show s - 1 ≠ 0 by linarith)] using h1
  rw [hasFDerivAt_iff_tendsto]
  refine squeeze_zero' (Eventually.of_forall fun q ↦ by positivity) ?_ hlim
  simpa [rieszFunction_of_le hp.ge] using hbound

/-- **The derivative of the Riesz function.** For `Re α > n + 1`, `R(α + 2)` is differentiable
everywhere on Minkowski space, with `∂R(α + 2) = -α⁻¹ R(α) η(p, ·)`, `η` the Minkowski (Lorentz)
form; equivalently `2α ∂_μR(α + 2) = R(α) ∂_μγ`, `γ(t, x) = t² - ‖x‖²`. Both sides vanish on the
light cone. -/
theorem hasFDerivAt_rieszFunction_add_two {α : ℂ} (hα : (finrank ℝ E : ℝ) + 1 < α.re)
    (p : ℝ × E) :
    HasFDerivAt (rieszFunction (α + 2))
      ((lorentzForm p).smulRight (-(α⁻¹ * rieszFunction α p))) p := by
  rcases lt_trichotomy ‖p.2‖ p.1 with hp | hp | hp
  · exact hasFDerivAt_rieszFunction_add_two_of_norm_lt (ne_zero_of_finrank_add_one_lt_re hα) hp
  · -- On the light cone both sides vanish.
    rw [rieszFunction_of_le hp.ge, mul_zero, neg_zero, ContinuousLinearMap.smulRight_zero]
    exact hasFDerivAt_rieszFunction_add_two_of_norm_eq hα hp
  · -- Outside the closed future cone, both `R(α + 2)` and `R(α)` vanish nearby.
    have hloc : rieszFunction (α + 2) =ᶠ[𝓝 p] fun _ ↦ (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_fst continuous_snd.norm).mem_nhds hp] with q hq
      exact rieszFunction_of_le hq.le
    rw [rieszFunction_of_le hp.le, mul_zero, neg_zero, ContinuousLinearMap.smulRight_zero]
    exact (hasFDerivAt_const _ _).congr_of_eventuallyEq hloc

/-- For `Re α > n + 1`, `R(α + 2)` is continuously differentiable on Minkowski space. -/
theorem contDiff_rieszFunction_add_two {α : ℂ} (hα : (finrank ℝ E : ℝ) + 1 < α.re) :
    ContDiff ℝ 1 (rieszFunction (E := E) (α + 2)) := by
  refine contDiff_one_iff_hasFDerivAt.2 ⟨_, ?_, hasFDerivAt_rieszFunction_add_two hα⟩
  have hc : Continuous fun p : ℝ × E ↦ -(α⁻¹ * rieszFunction α p) :=
    (continuous_const.mul (continuous_rieszFunction hα)).neg
  have heq : (fun p : ℝ × E ↦ (lorentzForm p).smulRight (-(α⁻¹ * rieszFunction α p))) =
      fun p ↦ (-(α⁻¹ * rieszFunction α p)) • (ofRealCLM.comp (lorentzForm p)) := by
    funext p
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [mul_comm]
  rw [heq]
  exact hc.smul ((ContinuousLinearMap.compL ℝ (ℝ × E) ℝ ℂ ofRealCLM).continuous.comp
    lorentzForm.continuous)

/-- The radial derivative in an orthonormal frame: for a real-linear `L : ℝ × E → ℂ`,
`η(p, (1, 0)) L(1, 0) - ∑ᵢ η(p, (0, bᵢ)) L(0, bᵢ) = -L p`, `η` the Lorentz form. The signs of
`□ = ∂ₜ² - Δ` combine the components of `∂R(α + 2)` into this radial derivative. -/
private theorem lorentzForm_mul_sub_sum_eq_neg {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (L : ℝ × E →L[ℝ] ℂ) (p : ℝ × E) :
    (lorentzForm p (1, 0) * L (1, 0) - ∑ i, lorentzForm p (0, b i) * L (0, b i) : ℂ) = -L p := by
  have hp : p = p.1 • ((1 : ℝ), (0 : E)) + ∑ i, ⟪b i, p.2⟫_ℝ • ((0 : ℝ), b i) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, b.sum_repr']
  rw [congrArg L hp, map_add, map_smul, map_sum]
  simp_rw [map_smul, real_smul]
  simp only [lorentzForm_apply, inner_zero_right, mul_one, mul_zero, zero_sub, sub_zero,
    ofReal_neg, real_inner_comm (b _) p.2]
  ring

section Integral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Scaling of the Riesz pairing**: for every Haar measure on Minkowski space and `c > 0`,
`∫ R(α)(p) φ(c p) dp = c^{-α} ∫ R(α) φ`. The homogeneity of `R(α)` of degree `α - n - 1` and the
Jacobian `c^{-(n + 1)}` combine to `c^{-α}`. No integrability is needed, by the convention that
a non-integrable function has integral zero. -/
theorem integral_rieszFunction_mul_comp_smul {ν : Measure (ℝ × E)} [ν.IsAddHaarMeasure] (α : ℂ)
    (φ : ℝ × E → ℂ) {c : ℝ} (hc : 0 < c) :
    ∫ p, rieszFunction α p * φ (c • p) ∂ν = (c : ℂ) ^ (-α) * ∫ p, rieszFunction α p * φ p ∂ν := by
  have h := Measure.integral_comp_smul_of_nonneg ν
    (fun q ↦ rieszFunction α (c⁻¹ • q) * φ q) c (hR := hc.le)
  simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, rieszFunction_smul (inv_pos.2 hc),
    mul_assoc] at h
  rw [h, integral_const_mul, finrank_prod, finrank_self, real_smul, ← mul_assoc]
  congr 1
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  simp only [ofReal_inv, ofReal_pow]
  rw [inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hc.le]; exact Real.pi_ne_zero.symm),
    ← cpow_natCast, ← cpow_neg, ← cpow_neg, ← cpow_add _ _ hc0]
  congr 1
  push_cast
  ring

/-- Integration by parts of `R(α + 2) ∂²φ(v, v)` against the derivative of `R(α + 2)`, for
`Re α > n + 1` and any Haar measure on Minkowski space. -/
private theorem integral_rieszFunction_add_two_mul_fderiv_fderiv {ν : Measure (ℝ × E)}
    [ν.IsAddHaarMeasure] {α : ℂ}
    (hα : (finrank ℝ E : ℝ) + 1 < α.re) {φ : ℝ × E → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (v : ℝ × E) :
    ∫ p, rieszFunction (α + 2) p * fderiv ℝ (fderiv ℝ φ) p v v ∂ν =
      α⁻¹ * ∫ p, rieszFunction α p * (lorentzForm p v * fderiv ℝ φ p v) ∂ν := by
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := ν)
    (ContinuousLinearMap.mul ℝ ℂ) (f := rieszFunction (α + 2)) (g := fun p ↦ fderiv ℝ φ p v)
    (fun x _ ↦ (contDiff_rieszFunction_add_two hα).contDiffAt) (hφ1.clm_apply contDiff_const)
    (hc.fderiv_apply (𝕜 := ℝ) v) v
  have hfd (p : ℝ × E) : fderiv ℝ (fun q ↦ fderiv ℝ φ q v) p v = fderiv ℝ (fderiv ℝ φ) p v v := by
    rw [fderiv_clm_apply ((hφ1.differentiable one_ne_zero) p) (differentiableAt_const _)]
    simp
  simp only [ContinuousLinearMap.mul_apply', hfd, (hasFDerivAt_rieszFunction_add_two hα _).fderiv,
    ContinuousLinearMap.smulRight_apply] at h
  rw [h, ← integral_neg, ← integral_const_mul]
  congr 1
  funext p
  rw [real_smul]
  field_simp

variable [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Differentiation of `c ↦ ∫ R(α)(p) φ(c p)` at `c = 1` under the integral sign, for
`Re α > n - 1`; on `c ∈ (1/2, 3/2)` the derivative is dominated by `‖R(α)‖` times a constant on
a ball. -/
private theorem hasDerivAt_integral_rieszFunction_mul_comp_smul {α : ℂ}
    (hα : (finrank ℝ E : ℝ) - 1 < α.re) {φ : ℝ × E → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    HasDerivAt (fun c : ℝ ↦ ∫ p, rieszFunction α p * φ (c • p) ∂(volume.prod μ))
      (∫ p, rieszFunction α p * fderiv ℝ φ p p ∂(volume.prod μ)) 1 := by
  set ν := (volume : Measure ℝ).prod μ
  have hloc := locallyIntegrable_rieszFunction (E := E) (μ := μ) hα
  obtain ⟨r₀, hr₀⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ × E)
  set r := max r₀ 0
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr : tsupport φ ⊆ Metric.closedBall 0 r :=
    hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M, hM⟩ := (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdφ : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  set bound : ℝ × E → ℝ :=
    (Metric.closedBall 0 (2 * r)).indicator fun p ↦ ‖rieszFunction α p‖ * (M * (2 * r))
  have hbound_int : Integrable bound ν :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (((hloc.integrableOn_isCompact (isCompact_closedBall 0 (2 * r))).norm.mul_const _))
  have hle (c : ℝ) (hc : c ∈ Metric.ball (1 : ℝ) (1 / 2)) (p : ℝ × E) :
      ‖rieszFunction α p * fderiv ℝ φ (c • p) p‖ ≤ bound p := by
    rw [Real.ball_eq_Ioo, mem_Ioo] at hc
    by_cases hp : c • p ∈ tsupport φ
    · have hcp := Metric.mem_closedBall.1 (hr hp)
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hcp
      have hp2 : ‖p‖ ≤ 2 * r := by nlinarith [norm_nonneg p]
      have hb : bound p = ‖rieszFunction α p‖ * (M * (2 * r)) :=
        Set.indicator_of_mem (Metric.mem_closedBall.2 (by rwa [dist_zero_right])) _
      rw [hb, norm_mul]
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM _) hp2 (norm_nonneg _) hM0)
    · have hb : 0 ≤ bound p := Set.indicator_nonneg (fun p _ ↦ by positivity) p
      simpa [fderiv_of_notMem_tsupport ℝ hp] using hb
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := (1 : ℝ))
    (F := fun c p ↦ rieszFunction α p * φ (c • p))
    (F' := fun c p ↦ rieszFunction α p * fderiv ℝ φ (c • p) p)
    (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
    (Eventually.of_forall fun c ↦ ((measurable_rieszFunction α).mul
      (hφ.continuous.comp (continuous_const_smul c)).measurable).aestronglyMeasurable)
    (by simpa using hloc.integrable_smul_right_of_hasCompactSupport hφ.continuous hc)
    (Measurable.aestronglyMeasurable (f := fun p ↦ rieszFunction α p * fderiv ℝ φ ((1 : ℝ) • p) p)
      ((measurable_rieszFunction α).mul (((hφ.continuous_fderiv one_ne_zero).comp
        (continuous_const_smul (1 : ℝ))).clm_apply continuous_id).measurable))
    (Eventually.of_forall fun p c hc ↦ hle c hc p) hbound_int
    (Eventually.of_forall fun p c _ ↦ by
      have h := ((hdφ (c • p)).hasFDerivAt.comp_hasDerivAt c
        ((hasDerivAt_id c).smul_const p)).const_mul (rieszFunction α p)
      simpa using h)).2
  simpa only [one_smul] using hderiv

/-- **Euler's identity for the Riesz pairing.** For `Re α > n - 1` and a compactly supported `C¹`
test function `φ`, pairing `R(α)` with the radial derivative `p ↦ ∂φ(p) p` gives
`∫ R(α)(p) ∂φ(p) p = -α ∫ R(α) φ`: the derivative at `c = 1` of the scaling law
`TauCeti.Minkowski.integral_rieszFunction_mul_comp_smul`. -/
theorem integral_rieszFunction_mul_fderiv_apply_self {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re)
    {φ : ℝ × E → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ p, rieszFunction α p * fderiv ℝ φ p p ∂(volume.prod μ) =
      -α * ∫ p, rieszFunction α p * φ p ∂(volume.prod μ) := by
  set ν := (volume : Measure ℝ).prod μ
  set I : ℝ → ℂ := fun c ↦ ∫ p, rieszFunction α p * φ (c • p) ∂ν
  have hI1 : I 1 = ∫ p, rieszFunction α p * φ p ∂ν := by simp [I]
  -- The scaling law near `c = 1` and its derivative `-α I(1)` there.
  have hscale : I =ᶠ[𝓝 1] fun c : ℝ ↦ (c : ℂ) ^ (-α) * I 1 := by
    filter_upwards [lt_mem_nhds one_pos] with c hc
    rw [hI1]
    exact integral_rieszFunction_mul_comp_smul α φ hc
  have hpow : HasDerivAt (fun c : ℝ ↦ (c : ℂ) ^ (-α) * I 1) (-α * I 1) 1 := by
    have h := ((hasStrictDerivAt_cpow_const (c := -α) (x := ((1 : ℝ) : ℂ))
      (by simp)).hasDerivAt.comp_ofReal).mul_const (I 1)
    simpa using h
  have hderiv := hasDerivAt_integral_rieszFunction_mul_comp_smul (μ := μ) hα hφ hc
  rw [← hI1]
  exact hderiv.unique (hpow.congr_of_eventuallyEq hscale)

/-- The recursion `∫ R(α + 2) □φ = ∫ R(α) φ` on the half-plane `Re α > n + 1`, where `R(α + 2)` is
`C¹`: integrate by parts once in each direction and apply Euler's identity. -/
private theorem integral_rieszFunction_add_two_mul_waveOp_of_lt {α : ℂ}
    (hα : (finrank ℝ E : ℝ) + 1 < α.re) {φ : ℝ × E → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∫ p, rieszFunction (α + 2) p * waveOp (Function.curry φ) p.1 p.2 ∂(volume.prod μ) =
      ∫ p, rieszFunction α p * φ p ∂(volume.prod μ) := by
  set ν := (volume : Measure ℝ).prod μ with hν
  let b := stdOrthonormalBasis ℝ E
  have hα0 : α ≠ 0 := ne_zero_of_finrank_add_one_lt_re hα
  have hR2 : Continuous (rieszFunction (E := E) (α + 2)) :=
    continuous_rieszFunction (by simp only [add_re, re_ofNat]; linarith)
  have hR : Continuous (rieszFunction (E := E) α) := continuous_rieszFunction hα
  -- Products of a continuous function with one vanishing off `tsupport φ` are integrable.
  have hint {h g : ℝ × E → ℂ} (hh : Continuous h) (hg : Continuous g)
      (hg0 : ∀ p ∉ tsupport φ, g p = 0) : Integrable (fun p ↦ h p * g p) ν :=
    (hh.mul hg).integrable_of_hasCompactSupport (hc.mono' fun p hp ↦ by
      by_contra hpt
      exact hp (by simp [hg0 p hpt]))
  have hD2 (v : ℝ × E) : Integrable (fun p ↦ rieszFunction (α + 2) p *
      fderiv ℝ (fderiv ℝ φ) p v v) ν :=
    hint hR2 (hφ.continuous_fderiv_fderiv_apply le_rfl v v)
      fun p hp ↦ by simp [fderiv_fderiv_of_notMem_tsupport hp]
  have hD1 (v : ℝ × E) : Integrable (fun p ↦ rieszFunction α p *
      (lorentzForm p v * fderiv ℝ φ p v)) ν :=
    hint hR ((by fun_prop : Continuous fun p : ℝ × E ↦ (lorentzForm p v : ℂ)).mul
      ((hφ.continuous_fderiv two_ne_zero).clm_apply continuous_const))
      fun p hp ↦ by simp [fderiv_of_notMem_tsupport ℝ hp]
  calc ∫ p, rieszFunction (α + 2) p * waveOp (Function.curry φ) p.1 p.2 ∂ν
      = ∫ p, (rieszFunction (α + 2) p * fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) -
          ∑ i, rieszFunction (α + 2) p * fderiv ℝ (fderiv ℝ φ) p (0, b i) (0, b i)) ∂ν := by
        simp_rw [fun p : ℝ × E ↦ waveOp_curry_eq_sub_sum b (hφ.contDiffAt (x := p)), mul_sub,
          Finset.mul_sum]
    _ = α⁻¹ * ∫ p, rieszFunction α p * (lorentzForm p (1, 0) * fderiv ℝ φ p (1, 0) -
          ∑ i, lorentzForm p (0, b i) * fderiv ℝ φ p (0, b i)) ∂ν := by
        rw [integral_sub (hD2 _) (integrable_finsetSum _ fun i _ ↦ hD2 _),
          integral_finsetSum _ fun i _ ↦ hD2 _]
        simp_rw [integral_rieszFunction_add_two_mul_fderiv_fderiv hα hφ hc, mul_sub,
          Finset.mul_sum]
        rw [integral_sub (hD1 _) (integrable_finsetSum _ fun i _ ↦ hD1 _),
          integral_finsetSum _ fun i _ ↦ hD1 _, mul_sub, Finset.mul_sum]
    _ = ∫ p, rieszFunction α p * φ p ∂ν := by
        have hfun : (fun p ↦ rieszFunction α p * (lorentzForm p (1, 0) * fderiv ℝ φ p (1, 0) -
            ∑ i, lorentzForm p (0, b i) * fderiv ℝ φ p (0, b i))) =
            fun p ↦ -(rieszFunction α p * fderiv ℝ φ p p) :=
          funext fun p ↦ by rw [lorentzForm_mul_sub_sum_eq_neg b, mul_neg]
        rw [hfun, integral_neg,
          integral_rieszFunction_mul_fderiv_apply_self (by linarith) (hφ.of_le one_le_two) hc, ← hν,
          neg_mul, neg_neg, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul]

/-- **The recursion of the Riesz functions**, `□R(α + 2) = R(α)` tested against functions: for
`Re α > n - 1` and a compactly supported `C²` function `φ` on Minkowski space `ℝ × E`,
`∫ R(α + 2) □φ = ∫ R(α) φ`, with `□ = ∂ₜ² - Δ` the wave operator `TauCeti.waveOp` and the
product of Lebesgue measure in `t` and any Haar measure in `x`. Both sides are holomorphic on
this half-plane, so it is the starting point of the analytic continuation of `R(α)` by
`R(α)[φ] = R(α + 2k)[□ᵏφ]`. -/
theorem integral_rieszFunction_add_two_mul_waveOp {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re)
    {φ : ℝ × E → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ p, rieszFunction (α + 2) p * waveOp (Function.curry φ) p.1 p.2 ∂(volume.prod μ) =
      ∫ p, rieszFunction α p * φ p ∂(volume.prod μ) := by
  set n := finrank ℝ E
  set w : ℝ × E → ℂ := fun p ↦ waveOp (Function.curry φ) p.1 p.2
  have hwc : Continuous w := (ContDiff.waveOp_curry (k := 0) (by simpa using hφ)).continuous
  have hws : HasCompactSupport w := hc.waveOp_curry
  -- Both sides are holomorphic on `Re α > n - 1`, and they agree on `Re α > n + 1`.
  have hU : IsPreconnected {α : ℂ | (n : ℝ) - 1 < α.re} :=
    (convex_halfSpace_re_gt _).isPreconnected
  have hL : AnalyticOnNhd ℂ (fun α ↦ ∫ p, rieszFunction (α + 2) p * w p
      ∂(volume.prod μ)) {α : ℂ | (n : ℝ) - 1 < α.re} := fun z hz ↦ by
    refine AnalyticAt.comp (f := fun α : ℂ ↦ α + 2) (x := z)
      (analyticOnNhd_integral_rieszFunction_mul (μ := μ) hwc hws (z + 2) ?_)
      (analyticAt_id.add analyticAt_const)
    simp only [mem_ofPred_eq, add_re, re_ofNat] at hz ⊢
    linarith
  have hR := analyticOnNhd_integral_rieszFunction_mul (μ := μ) hφ.continuous hc
  have hz₀ : (n : ℝ) + 1 < ((n : ℂ) + 2).re := by simp
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hL hR hU (z₀ := (n : ℂ) + 2)
    (by simp only [mem_ofPred_eq]; linarith) ?_ hα
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz₀] with z hz
  exact integral_rieszFunction_add_two_mul_waveOp_of_lt hz hφ hc

end Integral

end TauCeti.Minkowski
