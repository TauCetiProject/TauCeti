/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# The distributional Hessian of a convex function

Let `u` be convex and differentiable on an open set `Ω` of a finite-dimensional real normed space.
Its second distributional derivative `φ ↦ ∫ (∂_v ∂_v φ) u` in a direction `v` is a nonnegative
functional, because the difference quotients of the monotone map `x ↦ Du(x) v` along `v` are
nonnegative, and by Fatou's lemma it dominates the pointwise second derivative `D²u(v, v)`, which
exists almost everywhere. Hence an upper bound on `∫ (∂_v ∂_v φ) u`, which only involves the size
of `u` and of the second derivatives of a cutoff `φ`, bounds the integral of the pointwise Hessian.

The same positivity controls the mixed second derivatives through the polarization identity
`4 D²u(v, w) = D²u(v + w, v + w) - D²u(v - w, v - w)`. So the first derivatives of `u` have locally
finite total variation, with an explicit bound in terms of a cutoff. No smooth approximation of `u`
is used, and no absolute continuity of the second derivative is claimed: for a general convex
function the distributional Hessian is a measure with a singular part.

## Main statements

* `ConvexOn.integral_lineDerivOp_lineDerivOp_mul_nonneg`: `0 ≤ ∫ (∂_v ∂_v φ) u` for `φ ≥ 0`.
* `ConvexOn.lintegral_ofReal_mul_fderiv_fderiv_le`: `∫ φ D²u(v, v) ≤ ∫ (∂_v ∂_v φ) u` for `φ ≥ 0`.
* `ConvexOn.totalVariationOn_fderiv_apply_le`: the total variation of `∂_v u` on an open set is
  bounded by second derivatives of a cutoff paired with `u`.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, CRC Press, 2015, Section 6.3.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace LineDeriv
open scoped Distributions Topology ENNReal ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- Moving a difference quotient from a Lipschitz function to an integrable one. -/
private theorem integral_inv_smul_sub_mul_eq {φ g : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hg : Integrable g μ) (t : ℝ) (v : E) :
    Integrable (fun x => φ x * (t⁻¹ * (g x - g (x - t • v)))) μ ∧
    ∫ x, φ x * (t⁻¹ * (g x - g (x - t • v))) ∂μ =
      -∫ x, (t⁻¹ • (φ (x + t • v) - φ x)) * g x ∂μ := by
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
  have hbdd {h : E → ℝ} (hh : Integrable h μ) (w : E) : Integrable (fun x => φ (x + w) * h x) μ :=
    hh.bdd_mul (c := M) (hφ.comp (continuous_add_const w)).aestronglyMeasurable
      (ae_of_all _ fun x => hM _)
  have h1 : Integrable (fun x => φ x * g x) μ := by simpa using hbdd hg 0
  have h2 : Integrable (fun x => φ x * g (x - t • v)) μ := by
    simpa using hbdd (hg.comp_sub_right (t • v)) 0
  have h3 : Integrable (fun x => φ (x + t • v) * g x) μ := hbdd hg _
  have hshift : ∫ x, φ x * g (x - t • v) ∂μ = ∫ x, φ (x + t • v) * g x ∂μ := by
    rw [← integral_add_right_eq_self _ (t • v)]
    simp
  refine ⟨((h1.sub h2).const_mul t⁻¹).congr (ae_of_all _ fun x => by simp; ring), ?_⟩
  calc ∫ x, φ x * (t⁻¹ * (g x - g (x - t • v))) ∂μ
      = ∫ x, t⁻¹ * (φ x * g x - φ x * g (x - t • v)) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_); simp only; ring
    _ = -(t⁻¹ * (∫ x, φ (x + t • v) * g x ∂μ - ∫ x, φ x * g x ∂μ)) := by
        rw [integral_const_mul, integral_sub h1 h2, hshift]; ring
    _ = -∫ x, (t⁻¹ • (φ (x + t • v) - φ x)) * g x ∂μ := by
        rw [← integral_sub h3 h1, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [smul_eq_mul]; ring

/-- The second weak derivative of a `C¹` function is the limit of the difference quotients of its
first derivative, tested against a smooth function. -/
private theorem tendsto_integral_mul_fderiv_sub (hu : HasWeakFDerivOn μ Ω u (fderiv ℝ u))
    (hc : ContinuousOn (fderiv ℝ u) Ω) (φ : 𝓓(Ω, ℝ)) (v : E) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ x ∈ tsupport φ, x - t • v ∈ Ω) ∧
      Integrable (fun x => φ x * (t⁻¹ * (fderiv ℝ u x v - fderiv ℝ u (x - t • v) v))) μ) ∧
    Tendsto (fun t : ℝ => ∫ x, φ x * (t⁻¹ * (fderiv ℝ u x v - fderiv ℝ u (x - t • v) v)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ)) := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen φ.tsupport_subset
  set K := cthickening δ (tsupport φ)
  have hKc : IsCompact K := hK.cthickening
  have hφK : tsupport φ ⊆ K := self_subset_cthickening _
  -- The derivative of `u`, cut off to a compact neighbourhood of the support of `φ`.
  set g : E → ℝ := K.indicator fun x => fderiv ℝ u x v
  have hgint : Integrable g μ :=
    (integrable_indicator_iff hKc.measurableSet).2
      (((hc.mono hδΩ).clm_apply continuousOn_const).integrableOn_compact hKc)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ tsupport φ, x - t • v ∈ K := by
    have h0 : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => ‖t • v‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h0.eventually (ge_mem_nhds hδ)] with t ht x hx
    exact mem_cthickening_of_dist_le _ x _ _ hx (by simpa [dist_eq_norm] using ht)
  have hcut : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (fun x => φ x * (t⁻¹ * (g x - g (x - t • v)))) =
        fun x => φ x * (t⁻¹ * (fderiv ℝ u x v - fderiv ℝ u (x - t • v) v)) := by
    filter_upwards [hsmall] with t ht
    ext x
    by_cases hx : x ∈ tsupport φ
    · simp only [g, indicator_of_mem (hφK hx), indicator_of_mem (ht x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hlim : ∫ x, lineDeriv ℝ φ x v * g x ∂μ = -∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ := by
    have hparts := (hu.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul (∂_{v} φ)
    simp only [smul_eq_mul, ← TestFunction.lineDerivOp_apply] at hparts
    rw [hparts, neg_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [g, indicator_of_mem (hφK hx), TestFunction.lineDerivOp_apply]
    · have : ∂_{v} φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_lineDerivOp_subset v h)
      simp only [← TestFunction.lineDerivOp_apply, this, zero_mul]
  obtain ⟨C, hC⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport φ.contDiff (by simp)
  have htend := (hC.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hgint v).neg
  rw [hlim, neg_neg] at htend
  have heq (t : ℝ) :=
    integral_inv_smul_sub_mul_eq φ.contDiff.continuous φ.hasCompactSupport hgint t v
  refine ⟨?_, htend.congr' ?_⟩
  · filter_upwards [hsmall, hcut] with t ht hct
    exact ⟨fun x hx => hδΩ (ht x hx), hct ▸ (heq t).1⟩
  · filter_upwards [hcut] with t hct
    rw [← (heq t).2, hct]

variable (φ : 𝓓(Ω, ℝ)) (v : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Near `0` the difference quotients of the derivative of a convex function are nonnegative on the
support of a nonnegative test function. -/
private theorem eventually_forall_mul_fderiv_sub_nonneg (hu : ConvexOn ℝ Ω u)
    (hd : DifferentiableOn ℝ u Ω) (hφ : ∀ x, 0 ≤ φ x)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ tsupport φ, x - t • v ∈ Ω) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      0 ≤ φ x * (t⁻¹ * (fderiv ℝ u x v - fderiv ℝ u (x - t • v) v)) := by
  filter_upwards [h, self_mem_nhdsWithin] with t ht (ht0 : 0 < t) x
  by_cases hx : x ∈ tsupport φ
  · have hdw (y) (hy : y ∈ (Ω : Set E)) : HasFDerivWithinAt u (fderiv ℝ u y) Ω y :=
      (hd.differentiableAt (Ω.isOpen.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt
    have hmono := (hu.1.convexOn_iff_sub_apply_nonneg hdw).1 hu x (φ.tsupport_subset hx) _ (ht x hx)
    rw [sub_sub_cancel, map_smul, smul_eq_mul, _root_.sub_apply] at hmono
    exact mul_nonneg (hφ x)
      (mul_nonneg (inv_nonneg.2 ht0.le) (nonneg_of_mul_nonneg_right hmono ht0))
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **The second distributional derivative of a convex function is nonnegative.** If `u` is convex
and differentiable on the open set `Ω`, then `0 ≤ ∫ (∂_v ∂_v φ) u` for every nonnegative test
function `φ` on `Ω` and every direction `v`. -/
theorem _root_.ConvexOn.integral_lineDerivOp_lineDerivOp_mul_nonneg (hu : ConvexOn ℝ Ω u)
    (hd : DifferentiableOn ℝ u Ω) (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ := by
  obtain ⟨h1, h2⟩ := tendsto_integral_mul_fderiv_sub (μ := μ)
    (hu.locallyLipschitzOn Ω.isOpen).hasWeakFDerivOn_fderiv (hu.continuousOn_fderiv Ω.isOpen hd) φ v
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_forall_mul_fderiv_sub_nonneg φ v hu hd hφ (h1.mono fun _ h => h.1)]
    with t ht using integral_nonneg ht

/-- **The second derivative of a convex function is at most its distributional second
derivative.** If `u` is convex and differentiable on the open set `Ω`, then
`∫ φ D²u(v, v) ≤ ∫ (∂_v ∂_v φ) u` for every nonnegative test function `φ` on `Ω` and every
direction `v`. Here `D²u` is the derivative of the derivative of `u` where this exists and `0`
elsewhere; the inequality can be strict, because the distributional second derivative may have a
singular part. -/
theorem _root_.ConvexOn.lintegral_ofReal_mul_fderiv_fderiv_le (hu : ConvexOn ℝ Ω u)
    (hd : DifferentiableOn ℝ u Ω) (hφ : ∀ x, 0 ≤ φ x) :
    ∫⁻ x, ENNReal.ofReal (φ x * fderiv ℝ (fderiv ℝ u) x v v) ∂μ ≤
      ENNReal.ofReal (∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ) := by
  obtain ⟨h1, h2⟩ := tendsto_integral_mul_fderiv_sub (μ := μ)
    (hu.locallyLipschitzOn Ω.isOpen).hasWeakFDerivOn_fderiv (hu.continuousOn_fderiv Ω.isOpen hd) φ v
  set q : ℝ → E → ℝ := fun t x => φ x * (t⁻¹ * (fderiv ℝ u x v - fderiv ℝ u (x - t • v) v))
  have hq0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, 0 ≤ q t x :=
    eventually_forall_mul_fderiv_sub_nonneg φ v hu hd hφ (h1.mono fun _ h => h.1)
  have hmeas (t : ℝ) : Measurable fun x => ENNReal.ofReal (q t x) := by
    have hDu : Measurable fun x => fderiv ℝ u x v := measurable_fderiv_apply_const ℝ u v
    exact (φ.contDiff.continuous.measurable.mul ((hDu.sub
      (hDu.comp (measurable_id.sub_const _))).const_mul _)).ennreal_ofReal
  have hpoint (x : E) : ENNReal.ofReal (φ x * fderiv ℝ (fderiv ℝ u) x v v) ≤
      liminf (fun t => ENNReal.ofReal (q t x)) (𝓝[>] 0) := by
    by_cases hx : DifferentiableAt ℝ (fderiv ℝ u) x
    · refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).ge
      have hline : HasLineDerivAt ℝ (fun y => fderiv ℝ u y v)
          (fderiv ℝ (fderiv ℝ u) x (-v) v) x (-v) :=
        (hx.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).hasLineDerivAt (-v) |>.congr_deriv
          (by simp)
      have hquot := hline.tendsto_slope_zero_right.neg.const_mul (φ x)
      simp only [map_neg, _root_.neg_apply, neg_neg] at hquot
      refine hquot.congr fun t => ?_
      simp only [q, smul_eq_mul, smul_neg, ← sub_eq_add_neg]
      ring
    · simp [fderiv_zero_of_not_differentiableAt hx]
  calc ∫⁻ x, ENNReal.ofReal (φ x * fderiv ℝ (fderiv ℝ u) x v v) ∂μ
      ≤ ∫⁻ x, liminf (fun t => ENNReal.ofReal (q t x)) (𝓝[>] 0) ∂μ := lintegral_mono hpoint
    _ ≤ liminf (fun t => ∫⁻ x, ENNReal.ofReal (q t x) ∂μ) (𝓝[>] 0) := lintegral_liminf_le hmeas
    _ = ENNReal.ofReal (∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ) := by
        refine Tendsto.liminf_eq ((ENNReal.tendsto_ofReal h2).congr' ?_)
        filter_upwards [h1, hq0] with t ht hqt
        exact ofReal_integral_eq_lintegral_ofReal ht.2 (ae_of_all _ hqt)

variable {φ v} in
/-- The second distributional derivative of a convex function in one direction is monotone in the
test function. -/
private theorem abs_integral_lineDerivOp_lineDerivOp_mul_le (hu : ConvexOn ℝ Ω u)
    (hd : DifferentiableOn ℝ u Ω) {ψ : 𝓓(Ω, ℝ)} (hφψ : ∀ x, |φ x| ≤ ψ x) :
    |∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ| ≤ ∫ x, ∂_{v} (∂_{v} ψ) x * u x ∂μ := by
  have hloc : LocallyIntegrableOn u Ω μ :=
    (hu.continuousOn Ω.isOpen).locallyIntegrableOn Ω.isOpen.measurableSet
  have hint (χ : 𝓓(Ω, ℝ)) : Integrable (fun x => χ x * u x) μ := χ.integrable_smul hloc
  have hadd := hu.integral_lineDerivOp_lineDerivOp_mul_nonneg (μ := μ) (ψ + φ) v hd fun x => by
    simpa using neg_le_iff_add_nonneg'.1 (neg_le_of_abs_le (hφψ x))
  have hsub := hu.integral_lineDerivOp_lineDerivOp_mul_nonneg (μ := μ) (ψ - φ) v hd fun x => by
    simpa using le_of_abs_le (hφψ x)
  simp only [sub_eq_add_neg, lineDerivOp_add, lineDerivOp_neg, _root_.add_apply,
    _root_.neg_apply, add_mul, neg_mul] at hadd hsub
  simp only [← sub_eq_add_neg] at hsub
  rw [integral_add (hint _) (hint _)] at hadd
  rw [integral_sub (hint _) (hint _)] at hsub
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Expanding the second distributional derivative in the direction `v + w`. -/
private theorem integral_lineDerivOp_add_mul (hu : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, ℝ))
    (v w : E) :
    ∫ x, ∂_{v + w} (∂_{v + w} φ) x * u x ∂μ = ∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ +
      2 * ∫ x, ∂_{v} (∂_{w} φ) x * u x ∂μ + ∫ x, ∂_{w} (∂_{w} φ) x * u x ∂μ := by
  have hint (χ : 𝓓(Ω, ℝ)) : Integrable (fun x => χ x * u x) μ := χ.integrable_smul hu
  have hint' : Integrable (fun x => ∂_{v} (∂_{v} φ) x * u x + 2 * (∂_{v} (∂_{w} φ) x * u x)) μ :=
    (hint _).add ((hint _).const_mul 2)
  rw [← integral_const_mul, ← integral_add (hint _) ((hint _).const_mul 2),
    ← integral_add hint' (hint _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [lineDerivOp_add, lineDerivOp_left_add, _root_.add_apply, φ.lineDerivOp_comm w v]
  ring

section Inner

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [ν.IsAddHaarMeasure] {U W : Opens H}
  {f : H → ℝ} [Fintype ι]

open scoped InnerProductSpace

/-- **The derivatives of a convex function have bounded variation.** Let `f` be convex and
differentiable on the open set `U`, let `W ⊆ U` be open, and let `ψ` be a nonnegative test function
on `U` with `ψ ≥ 1` on `W`. For an orthonormal basis `b`, the total variation on `W` of the
derivative `∂_v f` is at most half of `∑ i, (∫ (∂_{bᵢ} ∂_{bᵢ} ψ) f + ∫ (∂_v ∂_v ψ) f)`. The mixed
second derivatives of `f` are controlled by the pure ones through the polarization identity, and
those are monotone in the test function because they are nonnegative. -/
theorem _root_.ConvexOn.totalVariationOn_fderiv_apply_le (hf : ConvexOn ℝ U f)
    (hd : DifferentiableOn ℝ f U) (hWU : W ≤ U) {ψ : 𝓓(U, ℝ)} (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψ1 : ∀ x ∈ W, 1 ≤ ψ x) (b : OrthonormalBasis ι ℝ H) (v : H) :
    totalVariationOn ν W (fun x => fderiv ℝ f x v) ≤ ENNReal.ofReal
      (2⁻¹ * ∑ i, (∫ x, ∂_{b i} (∂_{b i} ψ) x * f x ∂ν + ∫ x, ∂_{v} (∂_{v} ψ) x * f x ∂ν)) := by
  have hloc : LocallyIntegrableOn f U ν :=
    (hf.continuousOn U.isOpen).locallyIntegrableOn U.isOpen.measurableSet
  have hweak :=
    ((hf.locallyLipschitzOn U.isOpen).hasWeakFDerivOn_fderiv (μ := ν)).hasWeakLineDerivOn v
  refine totalVariationOn_le_iff.2 fun Φ hΦ => ENNReal.ofReal_le_ofReal ?_
  -- The components of the test field, as test functions on `U`.
  set φ : ι → 𝓓(U, ℝ) := fun i =>
    TestFunction.postcompCLM (innerSL ℝ (b i)) (TestFunction.monoCLM ℝ Φ : 𝓓(U, H))
  have hφ (i) (x) : φ i x = ⟪b i, Φ x⟫_ℝ := by simp [φ, TestFunction.monoCLM_apply, hWU]
  have hφψ (i) (x) : |φ i x| ≤ ψ x := by
    by_cases hx : x ∈ W
    · rw [hφ]
      exact ((abs_real_inner_le_norm _ _).trans (by simpa using hΦ x)).trans (hψ1 x hx)
    · have : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Φ.tsupport_subset h)
      simpa [hφ, this] using hψ0 x
  have hdiv (x) : TestFunction.divergenceCLM Φ x = ∑ i, ∂_{b i} (φ i) x := by
    rw [← TestFunction.divergenceCLM_monoCLM hWU, TestFunction.divergenceCLM_apply_eq_sum b.toBasis]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TestFunction.lineDerivOp_apply, b.coe_toBasis]
    congr 1
    ext y
    simp [φ, b.repr_apply_apply]
  have hparts (i) : ∫ x, ∂_{b i} (φ i) x * fderiv ℝ f x v ∂ν =
      -∫ x, ∂_{v} (∂_{b i} (φ i)) x * f x ∂ν := by
    have h := hweak.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{b i} (φ i))
    simp only [smul_eq_mul, ← TestFunction.lineDerivOp_apply] at h
    rw [h, neg_neg]
  have hterm (i) : ∫ x, ∂_{b i} (φ i) x * fderiv ℝ f x v ∂ν ≤
      2⁻¹ * (∫ x, ∂_{b i} (∂_{b i} ψ) x * f x ∂ν + ∫ x, ∂_{v} (∂_{v} ψ) x * f x ∂ν) := by
    have hp := integral_lineDerivOp_add_mul (μ := ν) hloc (φ i) v (b i)
    have hm := integral_lineDerivOp_add_mul (μ := ν) hloc (φ i) (-v) (b i)
    have hp' := integral_lineDerivOp_add_mul (μ := ν) hloc ψ v (b i)
    have hm' := integral_lineDerivOp_add_mul (μ := ν) hloc ψ (-v) (b i)
    have h1 := abs_le.1 (abs_integral_lineDerivOp_lineDerivOp_mul_le (μ := ν) (v := v + b i) hf hd
      (hφψ i))
    have h2 := abs_le.1 (abs_integral_lineDerivOp_lineDerivOp_mul_le (μ := ν) (v := -v + b i) hf hd
      (hφψ i))
    simp only [lineDerivOp_left_neg, lineDerivOp_neg, neg_neg, _root_.neg_apply, neg_mul,
      integral_neg] at hm hm'
    rw [hparts]
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hDf : LocallyIntegrableOn (fun x => fderiv ℝ f x v) U ν := hweak.locallyIntegrableOn_deriv
  calc ∫ x, TestFunction.divergenceCLM Φ x * fderiv ℝ f x v ∂ν
      = ∑ i, ∫ x, ∂_{b i} (φ i) x * fderiv ℝ f x v ∂ν := by
        simp_rw [hdiv, Finset.sum_mul]
        exact integral_finsetSum _ fun i _ => (∂_{b i} (φ i)).integrable_smul hDf
    _ ≤ ∑ i, 2⁻¹ * (∫ x, ∂_{b i} (∂_{b i} ψ) x * f x ∂ν + ∫ x, ∂_{v} (∂_{v} ψ) x * f x ∂ν) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = _ := (Finset.mul_sum _ _ _).symm

end Inner

end TauCeti
