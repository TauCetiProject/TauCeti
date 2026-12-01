/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Geometry.Euclidean.Volume.Polar
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

/-!
# Weak derivatives of radial functions

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `n`, and let
`w x = V ‖x‖` be a radial function on `E` with a weak derivative `G` on the whole space. This file
proves that the profile `V` is weakly differentiable on the half-line `(0, ∞)`, with weak
derivative the spherical mean of the radial derivative of `w`:

`V' r = ⨍ y in sphere 0 r, G y (‖y‖⁻¹ • y) ∂Hⁿ⁻¹`

(`TauCeti.HasWeakFDerivOn.hasWeakLineDerivOn_Ioi_of_comp_norm`), where `Hⁿ⁻¹ = μHE[n - 1]` is the
normalized Hausdorff measure. The profile and this weak derivative are locally integrable on
`(0, ∞)` but need not be integrable near `0`: radial functions such as `‖x‖ ^ (-α)` with
`0 < α < n - 1` are weakly differentiable on the whole space with an unbounded profile.

By the fundamental theorem of calculus for weak derivatives on an interval
(`TauCeti.HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral`), the profile then agrees almost
everywhere on every compact subinterval of `(0, ∞)` with an absolutely continuous function. For the
Schwarz rearrangement of a `W^{1,1}` function this is used in
`TauCeti.Analysis.Sobolev.W1p.SchwarzProfile` to show that the radial profile is absolutely
continuous away from the origin.

## Proof

For a test function `χ` on `(0, ∞)` let `k r = χ r / rⁿ` and consider the test vector field
`Φ x = k ‖x‖ • x` on `E`, which vanishes near the origin. Its divergence is
`n k ‖x‖ + ‖x‖ k' ‖x‖ = χ' ‖x‖ / ‖x‖ⁿ⁻¹`, so integrating the identity
`∫ div Φ • w = -∫ G Φ` in polar coordinates gives, on the left, `n ω_n ∫ χ' V` by Mathlib's
`MeasureTheory.integral_fun_norm_addHaar`, and on the right, by
`TauCeti.integral_eq_integral_Ioi_setIntegral_sphere`, the integral over `r > 0` of `χ r / rⁿ⁻¹`
times the integral over `sphere 0 r` of the radial derivative. The area `n ω_n rⁿ⁻¹` of
`sphere 0 r` turns the latter into the spherical mean.

## References

* E. H. Lieb, M. Loss, *Analysis*, 2nd ed., AMS, 2001, Chapter 6, for distributional
  derivatives.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §3.4, for integration in polar coordinates.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter TestFunction TopologicalSpace
open scoped ENNReal Distributions Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The radial test vector field -/

section RadialField

variable {k : ℝ → ℝ}

/-- A real function whose topological support is compact and lies in `(0, ∞)` vanishes near every
point of `(-∞, 0]`. -/
private theorem eventuallyEq_zero_of_tsupport_subset_Ioi (hk : tsupport k ⊆ Ioi 0) {r : ℝ}
    (hr : r ≤ 0) : k =ᶠ[𝓝 r] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 fun h ↦ (not_lt.2 hr) (hk h)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The radial vector field `x ↦ k ‖x‖ • x` vanishes near the origin when `k` vanishes near `0`. -/
private theorem eventuallyEq_zero_radialField (hk : tsupport k ⊆ Ioi 0) :
    (fun x : E ↦ k ‖x‖ • x) =ᶠ[𝓝 0] 0 := by
  filter_upwards [(continuous_norm.tendsto (0 : E)).eventually
    (eventuallyEq_zero_of_tsupport_subset_Ioi hk (le_of_eq norm_zero))] with x hx
  simp [hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The radial vector field `x ↦ k ‖x‖ • x` is smooth when `k` is smooth and vanishes near `0`. -/
private theorem contDiff_radialField (hk : ContDiff ℝ ∞ k) (hks : tsupport k ⊆ Ioi 0) :
    ContDiff ℝ ∞ fun x : E ↦ k ‖x‖ • x := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      (eventuallyEq_zero_radialField hks)
  · exact (hk.contDiffAt.comp x (contDiffAt_norm ℝ hx)).smul contDiffAt_id

/-- The radial test vector field `x ↦ k ‖x‖ • x` on `E`, for a smooth `k` with compact support
in `(0, ∞)`. -/
private def radialField (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hks : tsupport k ⊆ Ioi 0) : 𝓓((⊤ : Opens E), E) :=
  ⟨fun x ↦ k ‖x‖ • x, contDiff_radialField hk hks, (hkc.comp_norm (E := E)).smul_right,
    subset_univ _⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem radialField_apply {hk : ContDiff ℝ ∞ k} {hkc : HasCompactSupport k}
    {hks : tsupport k ⊆ Ioi 0} (x : E) :
    radialField k hk hkc hks x = k ‖x‖ • x :=
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The divergence of a radial vector field.** The divergence of `x ↦ k ‖x‖ • x` is
`n k ‖x‖ + ‖x‖ k' ‖x‖`. -/
private theorem divergenceCLM_radialField {hk : ContDiff ℝ ∞ k} {hkc : HasCompactSupport k}
    {hks : tsupport k ⊆ Ioi 0} (x : E) :
    divergenceCLM (radialField k hk hkc hks) x =
      finrank ℝ E * k ‖x‖ + ‖x‖ * deriv k ‖x‖ := by
  rw [divergenceCLM_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · -- Near the origin the field vanishes, so its derivative and the right side are `0`.
    have h0 : (radialField k hk hkc hks : E → E) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      eventuallyEq_zero_radialField hks
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero,
      Function.notMem_support.1 fun h ↦ (lt_irrefl 0) (hks (subset_tsupport k h))]
    simp
  have hn : DifferentiableAt ℝ (‖·‖) x :=
    (contDiffAt_norm (n := 1) ℝ hx).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y : E ↦ k ‖y‖ • y)
      (k ‖x‖ • ContinuousLinearMap.id ℝ E +
        (deriv k ‖x‖ • fderiv ℝ (‖·‖) x).smulRight x) x :=
    ((hk.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x
      hn.hasFDerivAt).smul (hasFDerivAt_id x)
  rw [show (radialField k hk hkc hks : E → E) = fun y ↦ k ‖y‖ • y from rfl, hd.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, ContinuousLinearMap.coe_id, LinearMap.trace_id, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    DifferentiableAt.fderiv_norm_self hn, smul_eq_mul]
  ring

end RadialField

/-! ### Polar integration of the two sides -/

variable [Nontrivial E]

/-- The test function `χ r / rⁿ` attached to a test function `χ` on `(0, ∞)`. -/
private theorem contDiff_div_pow {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Ioi 0)
    (n : ℕ) : ContDiff ℝ ∞ fun r ↦ χ r * (r ^ n)⁻¹ := by
  refine contDiff_iff_contDiffAt.2 fun r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventuallyEq_zero_of_tsupport_subset_Ioi hχs hr] with s hs
    simp [hs]
  · exact hχ.contDiffAt.mul ((contDiffAt_id.pow n).inv (pow_ne_zero n hr.ne'))

/-- Away from the origin, `r ^ (n - 1)` times the divergence profile `n k + r k'` of
`k r = χ r / rⁿ` is `χ'`, for `n ≥ 1`. -/
private theorem pow_mul_divergence_eq_deriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {n : ℕ}
    (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) :
    r ^ (n - 1) * (n * (χ r * (r ^ n)⁻¹) + r * deriv (fun s ↦ χ s * (s ^ n)⁻¹) r) =
      deriv χ r := by
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
  have hk : HasDerivAt (fun s ↦ χ s * (s ^ n)⁻¹)
      (deriv χ r * (r ^ n)⁻¹ + χ r * (-(n * r ^ (n - 1)) / (r ^ n) ^ 2)) r :=
    ((hχ.differentiable (by simp) r).hasDerivAt).mul ((hasDerivAt_pow n r).inv hrn)
  rw [hk.deriv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  simp only [Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

/-- **Polar form of the divergence side.** For a test function `χ` on `(0, ∞)` and the radial
field `Φ x = (χ ‖x‖ / ‖x‖ⁿ) • x`, `∫ div Φ • V ‖x‖ = n ω_n ∫ χ' V` over `(0, ∞)`. -/
private theorem integral_divergenceCLM_radialField_smul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {hk hkc hks} (V : ℝ → ℝ) :
    ∫ x, divergenceCLM (radialField (fun r ↦ χ r * (r ^ finrank ℝ E)⁻¹) hk hkc hks : 𝓓(⊤, E)) x •
        V ‖x‖ =
      finrank ℝ E * volume.real (ball (0 : E) 1) * ∫ r in Ioi (0 : ℝ), deriv χ r * V r := by
  simp_rw [divergenceCLM_radialField, smul_eq_mul]
  rw [integral_fun_norm_addHaar volume
    (fun r ↦ (finrank ℝ E * (χ r * (r ^ finrank ℝ E)⁻¹) +
      r * deriv (fun s ↦ χ s * (s ^ finrank ℝ E)⁻¹) r) * V r), nsmul_eq_mul, smul_eq_mul,
    mul_assoc]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, pow_mul_divergence_eq_deriv hχ finrank_pos.ne' hr]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- The radial component `G x (‖x‖⁻¹ • x)` of an operator-valued map is controlled by its
norm. -/
private theorem norm_apply_radial_le (G : E → E →L[ℝ] ℝ) (x : E) :
    ‖G x (‖x‖⁻¹ • x)‖ ≤ ‖G x‖ := by
  refine ((G x).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

omit [Nontrivial E] in
/-- The radial component of a locally integrable operator-valued map is locally integrable. -/
private theorem locallyIntegrable_apply_radial {G : E → E →L[ℝ] ℝ}
    (hG : LocallyIntegrable G volume) :
    LocallyIntegrable (fun x ↦ G x (‖x‖⁻¹ • x)) volume :=
  hG.mono ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
    hG.aestronglyMeasurable (measurable_id.norm.inv.smul measurable_id).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ norm_apply_radial_le G x)

/-- **Polar form of the derivative side.** For a locally integrable `G`, a smooth `k` with
compact support in `(0, ∞)`, `∫ G x (k ‖x‖ • x)` is the integral over `r > 0` of `k r * r` times
the integral of the radial component of `G` over `sphere 0 r`. -/
private theorem integral_apply_radialField {G : E → E →L[ℝ] ℝ} (hG : LocallyIntegrable G volume)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) :
    ∫ x, G x (k ‖x‖ • x) =
      ∫ r in Ioi (0 : ℝ), k r * r *
        ∫ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] := by
  have hrad (x : E) : G x (k ‖x‖ • x) = (k ‖x‖ * ‖x‖) • G x (‖x‖⁻¹ • x) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc,
      mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hx)]
  simp_rw [hrad]
  have hψ : HasCompactSupport fun x : E ↦ k ‖x‖ * ‖x‖ :=
    (hkc.comp_norm (E := E)).mul_right
  have hint : Integrable fun x : E ↦ (k ‖x‖ * ‖x‖) • G x (‖x‖⁻¹ • x) :=
    (locallyIntegrable_apply_radial hG).integrable_smul_left_of_hasCompactSupport
      ((hk.continuous.comp continuous_norm).mul continuous_norm) hψ
  rw [integral_eq_integral_Ioi_setIntegral_sphere 0 hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
  rw [mem_sphere_zero_iff_norm.1 hy, smul_eq_mul]

/-! ### Local integrability on the half-line -/

/-- The profile of a locally integrable radial function is locally integrable on `(0, ∞)`. -/
private theorem locallyIntegrableOn_Ioi_of_comp_norm {V : ℝ → ℝ}
    (hw : LocallyIntegrable (fun x : E ↦ V ‖x‖) volume) :
    LocallyIntegrableOn V (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hK hKc ↦ ?_
  obtain ⟨b, hb⟩ := hKc.bddAbove
  have hKb : K ⊆ Ioo 0 (b + 1) := fun r hr ↦ ⟨hK hr, (hb hr).trans_lt (lt_add_one b)⟩
  -- By polar integration, `r ^ (n - 1) * V r` is integrable on `(0, b + 1)`.
  have hball : IntegrableOn (fun r ↦ r ^ (finrank ℝ E - 1) • V r) K :=
    ((integrableOn_fun_norm_addHaar volume).1
      ((hw.integrableOn_isCompact (isCompact_closedBall (0 : E) (b + 1))).mono_set
        ball_subset_closedBall)).mono_set hKb
  refine (hball.continuousOn_mul (((continuous_pow (finrank ℝ E - 1)).continuousOn).inv₀ fun r hr ↦
    pow_ne_zero _ (hK hr).ne') hKc).congr_fun (fun r hr ↦ ?_) hKc.measurableSet
  simp only [Pi.inv_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ (hK hr).ne')]

omit [Nontrivial E] in
/-- The unit ball has positive finite volume. -/
private theorem measureReal_ball_pos : 0 < volume.real (ball (0 : E) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

omit [Nontrivial E] in
/-- The mean over `sphere 0 r` against `Hⁿ⁻¹` is the integral divided by the area
`n ω_n rⁿ⁻¹` of the sphere. -/
private theorem setAverage_sphere_eq (f : E → ℝ) {r : ℝ} (hr : 0 < r) :
    ⨍ y in sphere (0 : E) r, f y ∂μHE[finrank ℝ E - 1] =
      (finrank ℝ E * volume.real (ball (0 : E) 1) * r ^ (finrank ℝ E - 1))⁻¹ *
        ∫ y in sphere (0 : E) r, f y ∂μHE[finrank ℝ E - 1] := by
  rw [setAverage_eq, measureReal_def, euclideanHausdorffMeasure_sphere 0 hr, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_natCast, measureReal_def]

/-- The spherical means of the radial component of a locally integrable `G` are locally
integrable in the radius on `(0, ∞)`. -/
private theorem locallyIntegrableOn_Ioi_setAverage_sphere {G : E → E →L[ℝ] ℝ}
    (hG : LocallyIntegrable G volume) :
    LocallyIntegrableOn
      (fun r ↦ ⨍ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1]) (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hK hKc ↦ ?_
  obtain ⟨b, hb⟩ := hKc.bddAbove
  -- Cut the radial component off outside `closedBall 0 b`, which contains every sphere meeting
  -- `K`, to apply polar integration to an integrable function.
  have hf : Integrable ((closedBall (0 : E) b).indicator fun y ↦ G y (‖y‖⁻¹ • y)) :=
    ((locallyIntegrable_apply_radial hG).integrableOn_isCompact
      (isCompact_closedBall 0 b)).integrable_indicator measurableSet_closedBall
  have hT : IntegrableOn
      (fun r ↦ ∫ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1]) K := by
    refine ((integrableOn_Ioi_setIntegral_sphere 0 hf).mono_set hK).congr_fun
      (fun r hr ↦ setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_)
      hKc.measurableSet
    rw [indicator_of_mem]
    rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hy]
    exact hb hr
  refine (hT.continuousOn_mul ((continuousOn_const.mul (continuousOn_id.pow _)).inv₀
    fun r hr ↦ ?_) hKc).congr_fun (fun r hr ↦ (setAverage_sphere_eq _ (hK hr)).symm)
    hKc.measurableSet
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne') measureReal_ball_pos.ne')
    (pow_ne_zero _ (hK hr).ne')

/-- **Weak derivative of the profile of a radial function.** In a nontrivial finite-dimensional
real inner product space `E` of dimension `n`, if the radial function `x ↦ V ‖x‖` has weak
derivative `G` on `E`, then its profile `V` has weak derivative on `(0, ∞)` the spherical mean
`r ↦ ⨍ y in sphere 0 r, G y (‖y‖⁻¹ • y) ∂Hⁿ⁻¹` of the radial derivative. -/
theorem HasWeakFDerivOn.hasWeakLineDerivOn_Ioi_of_comp_norm {V : ℝ → ℝ} {G : E → E →L[ℝ] ℝ}
    (h : HasWeakFDerivOn volume ⊤ (fun x ↦ V ‖x‖) G) :
    HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ V
      (fun r ↦ ⨍ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1]) 1 := by
  have hG : LocallyIntegrable G volume :=
    locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn_deriv)
  have hw : LocallyIntegrable (fun x : E ↦ V ‖x‖) volume :=
    locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn)
  refine (hasWeakLineDerivOn_iff (locallyIntegrableOn_Ioi_of_comp_norm hw)
    (locallyIntegrableOn_Ioi_setAverage_sphere hG)).2 fun χ hχ hχc hχs ↦ ?_
  have hn : finrank ℝ E ≠ 0 := finrank_pos.ne'
  have hc : (finrank ℝ E * volume.real (ball (0 : E) 1) : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hn) measureReal_ball_pos.ne'
  -- Test the weak derivative of `x ↦ V ‖x‖` against `Φ x = (χ ‖x‖ / ‖x‖ⁿ) • x`.
  have hks : tsupport (fun r ↦ χ r * (r ^ finrank ℝ E)⁻¹) ⊆ Ioi 0 :=
    tsupport_mul_subset_left.trans hχs
  have key := h.integral_divergenceCLM_smul_eq_neg_integral
    (radialField _ (contDiff_div_pow hχ hχs _) hχc.mul_right hks)
  simp_rw [radialField_apply] at key
  rw [integral_divergenceCLM_radialField_smul hχ,
    integral_apply_radialField hG (contDiff_div_pow hχ hχs _) hχc.mul_right] at key
  -- Both sides of the claim vanish off `(0, ∞)`, where `χ` vanishes near every point.
  have hχ0 (r : ℝ) (hr : r ∉ Ioi 0) : χ =ᶠ[𝓝 r] 0 :=
    eventuallyEq_zero_of_tsupport_subset_Ioi hχs (not_lt.1 hr)
  simp_rw [lineDeriv_one, smul_eq_mul]
  have hL : ∫ r, deriv χ r * V r = ∫ r in Ioi 0, deriv χ r * V r :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
      rw [(hχ0 r hr).deriv_eq]; simp).symm
  have hR : ∫ r, χ r * ⨍ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] =
      ∫ r in Ioi 0, χ r * ⨍ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
      rw [(hχ0 r hr).eq_of_nhds]; simp).symm
  rw [hL, hR]
  -- On `(0, ∞)` the spherical mean is the sphere integral divided by `n ω_n rⁿ⁻¹`.
  have hrhs : ∫ r in Ioi (0 : ℝ), χ r *
        ⨍ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] =
      (finrank ℝ E * volume.real (ball (0 : E) 1))⁻¹ * ∫ r in Ioi (0 : ℝ),
        χ r * (r ^ finrank ℝ E)⁻¹ * r *
          ∫ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [setAverage_sphere_eq _ hr]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    rw [hm, Nat.add_sub_cancel]
    field_simp
    ring
  rw [hrhs, ← mul_neg, ← key, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end TauCeti
