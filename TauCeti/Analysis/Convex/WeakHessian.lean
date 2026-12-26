/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# The distributional Hessian of a convex function

Let `u` be convex on an open set `Ω` of a finite-dimensional real normed space. Then `u` is locally
Lipschitz, hence differentiable almost everywhere, and its derivative there is its weak derivative.
The second distributional derivative `φ ↦ ∫ (∂_v ∂_v φ) u` in a direction `v` is a nonnegative
functional, because the difference quotients of the monotone map `x ↦ Du(x) v` along `v` are
nonnegative almost everywhere, and by Fatou's lemma it dominates the pointwise second derivative
`D²u(v, v)`, which exists almost everywhere. Hence an upper bound on `∫ (∂_v ∂_v φ) u`,
which only involves the size of `u` and of the second derivatives of a cutoff `φ`, bounds the
integral of the pointwise Hessian.

The same positivity controls the mixed second derivatives through the polarization identity
`4 D²u(v, w) = D²u(v + w, v + w) - D²u(v - w, v - w)`. So the first derivatives of `u` have locally
finite total variation, with an explicit bound in terms of a cutoff. No smooth approximation of `u`
is used, and no absolute continuity of the second derivative is claimed: for a general convex
function the distributional Hessian is a measure with a singular part.

## Main statements

* `ConvexOn.integral_lineDerivOp_lineDerivOp_mul_nonneg`: `0 ≤ ∫ (∂_v ∂_v φ) u` for `φ ≥ 0`.
* `ConvexOn.lintegral_ofReal_mul_fderiv_fderiv_le`: `∫ φ D²u(v, v) ≤ ∫ (∂_v ∂_v φ) u` for `φ ≥ 0`.
* `ConvexOn.abs_integral_lineDerivOp_lineDerivOp_mul_le`: `|∫ (∂_v ∂_v φ) u| ≤ ∫ (∂_v ∂_v ψ) u` for
  `|φ| ≤ ψ`.
* `ConvexOn.totalVariationOn_fderiv_apply_le`: the total variation of `∂_v u` on an open set is
  bounded by second derivatives of a cutoff paired with `u`.
* `ConvexOn.setLIntegral_ofReal_fderiv_fderiv_le_of_cutoff` and
  `ConvexOn.totalVariationOn_fderiv_apply_le_of_cutoff`: the resulting bounds for the integral of
  `D²u(v, v)` and for the total variation of `∂_v u` where a cutoff is at least `1`, in terms of
  bounds for `u` and for the second derivatives of the cutoff.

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

variable (φ : 𝓓(Ω, ℝ)) (v : E)

/-- For small `t > 0` the difference quotients of the derivative of a convex function along `v`,
times a nonnegative test function, are nonnegative almost everywhere. -/
private theorem eventually_ae_nonneg_inv_mul_fderiv_sub_mul (hu : ConvexOn ℝ Ω u)
    (hφ : ∀ x, 0 ≤ φ x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ,
      0 ≤ t⁻¹ * (fderiv ℝ u (x + t • v) v - fderiv ℝ u x v) * φ x := by
  have hd : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) → DifferentiableAt ℝ u x := by
    simpa only [Ω.isOpen.interior_eq] using hu.ae_differentiableAt_of_mem_interior (μ := μ)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ tsupport φ, x + t • v ∈ Ω := by
    refine φ.hasCompactSupport.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : Continuous fun z : ℝ × E => z.2 + z.1 • v := by fun_prop
    exact hc.continuousAt.eventually_mem (Ω.isOpen.mem_nhds (by simpa using φ.tsupport_subset hx))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht
    (ht0 : 0 < t)
  filter_upwards [hd, (measurePreserving_add_right μ (t • v)).quasiMeasurePreserving.ae hd]
    with x h1 h2
  by_cases hx : x ∈ tsupport φ
  · have hxΩ := φ.tsupport_subset hx
    have hyΩ := ht x hx
    have h3 := hu.add_le_of_hasFDerivWithinAt hxΩ hyΩ (h1 hxΩ).hasFDerivAt.hasFDerivWithinAt
    have h4 := hu.add_le_of_hasFDerivWithinAt hyΩ hxΩ (h2 hyΩ).hasFDerivAt.hasFDerivWithinAt
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h3
    rw [sub_add_cancel_left, map_neg, map_smul, smul_eq_mul] at h4
    have h5 : 0 ≤ t * (fderiv ℝ u (x + t • v) v - fderiv ℝ u x v) := by linarith
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 ht0.le) (nonneg_of_mul_nonneg_right h5 ht0)) (hφ x)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **The second distributional derivative of a convex function is nonnegative.** If `u` is convex
on the open set `Ω`, then `0 ≤ ∫ (∂_v ∂_v φ) u` for every nonnegative test function `φ` on `Ω` and
every direction `v`. -/
theorem _root_.ConvexOn.integral_lineDerivOp_lineDerivOp_mul_nonneg (hu : ConvexOn ℝ Ω u)
    (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ := by
  have hweak :=
    ((hu.locallyLipschitzOn Ω.isOpen).hasWeakFDerivOn_fderiv (μ := μ)).hasWeakLineDerivOn v
  refine ge_of_tendsto
    ((hweak.integral_inv_mul_sub_mul_tendsto_integral_lineDerivOp_lineDerivOp_mul φ v).mono_left
      (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [eventually_ae_nonneg_inv_mul_fderiv_sub_mul (μ := μ) φ v hu hφ] with t ht
    using integral_nonneg_of_ae ht

/-- **The second derivative of a convex function is at most its distributional second
derivative.** If `u` is convex on the open set `Ω`, then
`∫ φ D²u(v, v) ≤ ∫ (∂_v ∂_v φ) u` for every nonnegative test function `φ` on `Ω` and every
direction `v`. Here `D²u` is the derivative of the derivative of `u` where this exists and `0`
elsewhere; the inequality can be strict, because the distributional second derivative may have a
singular part. -/
theorem _root_.ConvexOn.lintegral_ofReal_mul_fderiv_fderiv_le (hu : ConvexOn ℝ Ω u)
    (hφ : ∀ x, 0 ≤ φ x) :
    ∫⁻ x, ENNReal.ofReal (φ x * fderiv ℝ (fderiv ℝ u) x v v) ∂μ ≤
      ENNReal.ofReal (∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ) := by
  have hweak :=
    ((hu.locallyLipschitzOn Ω.isOpen).hasWeakFDerivOn_fderiv (μ := μ)).hasWeakLineDerivOn v
  have hlim :=
    (hweak.integral_inv_mul_sub_mul_tendsto_integral_lineDerivOp_lineDerivOp_mul φ v).mono_left
      (nhdsGT_le_nhdsNE 0)
  have hint :=
    (hweak.locallyIntegrableOn_deriv.eventually_integrable_inv_mul_sub_mul φ v).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ _)
  set q : ℝ → E → ℝ := fun t x => t⁻¹ * (fderiv ℝ u (x + t • v) v - fderiv ℝ u x v) * φ x
  have hmeas (t : ℝ) : Measurable fun x => ENNReal.ofReal (q t x) := by
    have hDu : Measurable fun x => fderiv ℝ u x v := measurable_fderiv_apply_const ℝ u v
    exact ((((hDu.comp (measurable_id.add_const _)).sub hDu).const_mul _).mul
      φ.contDiff.continuous.measurable).ennreal_ofReal
  have hpoint (x : E) : ENNReal.ofReal (φ x * fderiv ℝ (fderiv ℝ u) x v v) ≤
      liminf (fun t => ENNReal.ofReal (q t x)) (𝓝[>] 0) := by
    by_cases hx : DifferentiableAt ℝ (fderiv ℝ u) x
    · refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).ge
      have hline : HasLineDerivAt ℝ (fun y => fderiv ℝ u y v) (fderiv ℝ (fderiv ℝ u) x v v) x v :=
        (hx.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).hasLineDerivAt v |>.congr_deriv (by simp)
      rw [mul_comm (φ x)]
      exact hline.tendsto_slope_zero_right.mul_const (φ x)
    · simp [fderiv_zero_of_not_differentiableAt hx]
  calc ∫⁻ x, ENNReal.ofReal (φ x * fderiv ℝ (fderiv ℝ u) x v v) ∂μ
      ≤ ∫⁻ x, liminf (fun t => ENNReal.ofReal (q t x)) (𝓝[>] 0) ∂μ := lintegral_mono hpoint
    _ ≤ liminf (fun t => ∫⁻ x, ENNReal.ofReal (q t x) ∂μ) (𝓝[>] 0) := lintegral_liminf_le hmeas
    _ = ENNReal.ofReal (∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ) := by
        refine Tendsto.liminf_eq ((ENNReal.tendsto_ofReal hlim).congr' ?_)
        filter_upwards [hint, eventually_ae_nonneg_inv_mul_fderiv_sub_mul (μ := μ) φ v hu hφ]
          with t ht hqt using ofReal_integral_eq_lintegral_ofReal ht hqt

variable {φ v} in
/-- The second distributional derivative of a convex function in one direction is monotone in the
test function: if `|φ| ≤ ψ`, then `|∫ (∂_v ∂_v φ) u| ≤ ∫ (∂_v ∂_v ψ) u`. -/
theorem _root_.ConvexOn.abs_integral_lineDerivOp_lineDerivOp_mul_le (hu : ConvexOn ℝ Ω u)
    {ψ : 𝓓(Ω, ℝ)} (hφψ : ∀ x, |φ x| ≤ ψ x) :
    |∫ x, ∂_{v} (∂_{v} φ) x * u x ∂μ| ≤ ∫ x, ∂_{v} (∂_{v} ψ) x * u x ∂μ := by
  have hloc : LocallyIntegrableOn u Ω μ :=
    (hu.continuousOn Ω.isOpen).locallyIntegrableOn Ω.isOpen.measurableSet
  have hint (χ : 𝓓(Ω, ℝ)) : Integrable (fun x => χ x * u x) μ := χ.integrable_smul hloc
  have hadd := hu.integral_lineDerivOp_lineDerivOp_mul_nonneg (μ := μ) (ψ + φ) v fun x => by
    simpa using neg_le_iff_add_nonneg'.1 (neg_le_of_abs_le (hφψ x))
  have hsub := hu.integral_lineDerivOp_lineDerivOp_mul_nonneg (μ := μ) (ψ - φ) v fun x => by
    simpa using le_of_abs_le (hφψ x)
  simp only [sub_eq_add_neg, lineDerivOp_add, lineDerivOp_neg, _root_.add_apply,
    _root_.neg_apply, add_mul, neg_mul] at hadd hsub
  simp only [← sub_eq_add_neg] at hsub
  rw [integral_add (hint _) (hint _)] at hadd
  rw [integral_sub (hint _) (hint _)] at hsub
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {v} in
/-- **An integral bound for the Hessian of a convex function.** Let `u` be convex on an open set `Ω`
of finite measure with `|u| ≤ h` on `Ω`, and let `ψ` be a nonnegative test function on `Ω` with
`ψ ≥ 1` on `W` and `|∂_v ∂_v ψ| ≤ D`. Then `∫_W D²u(v, v) ≤ D h μ(Ω)`. -/
theorem _root_.ConvexOn.setLIntegral_ofReal_fderiv_fderiv_le_of_cutoff (hu : ConvexOn ℝ Ω u)
    (hΩ : μ Ω ≠ ⊤) {W : Set E} (hW : MeasurableSet W) {ψ : 𝓓(Ω, ℝ)} (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψ1 : ∀ x ∈ W, 1 ≤ ψ x) {D h : ℝ} (hD : ∀ x, |∂_{v} (∂_{v} ψ) x| ≤ D)
    (huh : ∀ x ∈ Ω, |u x| ≤ h) :
    ∫⁻ x in W, ENNReal.ofReal (fderiv ℝ (fderiv ℝ u) x v v) ∂μ ≤ ENNReal.ofReal (D * h) * μ Ω := by
  calc ∫⁻ x in W, ENNReal.ofReal (fderiv ℝ (fderiv ℝ u) x v v) ∂μ
      ≤ ∫⁻ x in W, ENNReal.ofReal (ψ x * fderiv ℝ (fderiv ℝ u) x v v) ∂μ := by
        refine setLIntegral_mono' hW fun x hx => ?_
        rcases le_total 0 (fderiv ℝ (fderiv ℝ u) x v v) with h0 | h0
        · exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left h0 (hψ1 x hx))
        · simp [ENNReal.ofReal_of_nonpos h0]
    _ ≤ ∫⁻ x, ENNReal.ofReal (ψ x * fderiv ℝ (fderiv ℝ u) x v v) ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (∫ x, ∂_{v} (∂_{v} ψ) x * u x ∂μ) :=
        hu.lintegral_ofReal_mul_fderiv_fderiv_le ψ v hψ0
    _ ≤ ENNReal.ofReal (D * h * μ.real Ω) :=
        ENNReal.ofReal_le_ofReal <| (Real.le_norm_self _).trans <|
          (∂_{v} (∂_{v} ψ)).norm_integral_smul_le_of_norm_le hΩ (f := u) (fun x _ => hD x) huh
    _ = ENNReal.ofReal (D * h) * μ Ω := by
        rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal hΩ]

section Inner

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [ν.IsAddHaarMeasure] {U W : Opens H}
  {f : H → ℝ} [Fintype ι]

open scoped InnerProductSpace

/-- **The derivatives of a convex function have bounded variation.** Let `f` be convex on
the open set `U`, let `W ⊆ U` be open, and let `ψ` be a nonnegative test function
on `U` with `ψ ≥ 1` on `W`. For an orthonormal basis `b`, the total variation on `W` of the
derivative `∂_v f` is at most half of `∑ i, (∫ (∂_{bᵢ} ∂_{bᵢ} ψ) f + ∫ (∂_v ∂_v ψ) f)`. The mixed
second derivatives of `f` are controlled by the pure ones through the polarization identity, and
those are monotone in the test function because they are nonnegative. -/
theorem _root_.ConvexOn.totalVariationOn_fderiv_apply_le (hf : ConvexOn ℝ U f)
    (hWU : W ≤ U) {ψ : 𝓓(U, ℝ)} (hψ0 : ∀ x, 0 ≤ ψ x)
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
    have hp := (φ i).integral_lineDerivOp_add_lineDerivOp_add_smul hloc v (b i)
    have hm := (φ i).integral_lineDerivOp_add_lineDerivOp_add_smul hloc (-v) (b i)
    have hp' := ψ.integral_lineDerivOp_add_lineDerivOp_add_smul hloc v (b i)
    have hm' := ψ.integral_lineDerivOp_add_lineDerivOp_add_smul hloc (-v) (b i)
    have h1 := abs_le.1 (hf.abs_integral_lineDerivOp_lineDerivOp_mul_le (μ := ν) (v := v + b i)
      (hφψ i))
    have h2 := abs_le.1 (hf.abs_integral_lineDerivOp_lineDerivOp_mul_le (μ := ν) (v := -v + b i)
      (hφψ i))
    simp only [lineDerivOp_left_neg, lineDerivOp_neg, neg_neg, _root_.neg_apply, neg_mul,
      integral_neg, smul_eq_mul] at hp hm hp' hm'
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

/-- **A total variation bound for the derivatives of a convex function.** Let `f` be convex on an
open set `U` of finite measure with `|f| ≤ h` on `U`, let `W ⊆ U` be open, and let `ψ` be a
nonnegative test function on `U` with `ψ ≥ 1` on `W` and `|∂_w ∂_w ψ| ≤ D` for `‖w‖ ≤ 1`. Then the
total variation of `∂_v f` on `W` is at most `dim H * D h ν(U)` for `‖v‖ ≤ 1`. -/
theorem _root_.ConvexOn.totalVariationOn_fderiv_apply_le_of_cutoff (hf : ConvexOn ℝ U f)
    (hU : ν U ≠ ⊤) (hWU : W ≤ U) {ψ : 𝓓(U, ℝ)} (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x ∈ W, 1 ≤ ψ x)
    {D h : ℝ} (hD : ∀ w : H, ‖w‖ ≤ 1 → ∀ x, |∂_{w} (∂_{w} ψ) x| ≤ D) (hfh : ∀ x ∈ U, |f x| ≤ h)
    {v : H} (hv : ‖v‖ ≤ 1) :
    totalVariationOn ν W (fun x => fderiv ℝ f x v) ≤
      ENNReal.ofReal (Module.finrank ℝ H * (D * h)) * ν U := by
  have hI (w : H) (hw : ‖w‖ ≤ 1) : ∫ x, ∂_{w} (∂_{w} ψ) x * f x ∂ν ≤ D * h * ν.real U :=
    (Real.le_norm_self _).trans <|
      (∂_{w} (∂_{w} ψ)).norm_integral_smul_le_of_norm_le hU (f := f) (fun x _ => hD w hw x) hfh
  refine (hf.totalVariationOn_fderiv_apply_le hWU hψ0 hψ1 (stdOrthonormalBasis ℝ H) v).trans ?_
  rw [← ofReal_measureReal hU, ← ENNReal.ofReal_mul' measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ =>
    add_le_add (hI (stdOrthonormalBasis ℝ H i) (by simp)) (hI v hv)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

end Inner

end TauCeti
