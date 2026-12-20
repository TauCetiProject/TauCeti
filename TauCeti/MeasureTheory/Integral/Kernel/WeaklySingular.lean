/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Integral.Kernel.ContinuousMap
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.MetricSpace.BallCutoff

/-!
# Compactness of integral operators with weakly singular kernels

Let `X` be a compact metric space with a measure `μ` of dimension `d > 0` in the sense of the
growth bound `μ (closedBall x r) ≤ C r^d` for every centre `x` and radius `r > 0`. A kernel `k`
on `X` is *weakly singular* when it is continuous off the diagonal and
`|k(x, y)| ≤ M dist x y ^ (α - d)` for `x ≠ y`, with `α > 0`. Such kernels are integrable in `y`
although they may be unbounded near the diagonal, and the integral operator
`(A φ)(x) = ∫ k(x, y) φ(y) dμ(y)` is a compact operator on `C(X, 𝕜)`. Two cases are the volume
case, a compact subset of a finite-dimensional real normed space of dimension `d` with an additive
Haar measure (Lebesgue measure on `ℝᵈ`), as for weakly singular volume potentials (Kress,
Theorem 2.29), and the surface case, a compact surface of dimension `d` with its surface measure,
as for the boundary integral operators of potential theory (Kress, Theorem 2.30).

## Main results

* `TauCeti.exists_isCompactOperator_of_weaklySingular_of_measure_closedBall_le`: under the growth
  bound a weakly singular kernel has integrable sections and is the kernel of a compact operator
  on `C(X, 𝕜)`.
* `TauCeti.integrable_uncurry_of_weaklySingular_of_measure_closedBall_le`: under the growth bound
  a weakly singular kernel is integrable on the product `X × X`.
* `TauCeti.exists_isCompactOperator_of_weaklySingular`: the volume case.

The proof cuts the kernel off near the diagonal: `kᵣ(x, y) = χ(|x - y| / r) k(x, y)` with a
continuous `χ` that vanishes on `[0, 1/2]` and is `1` on `[1, ∞)`, namely
`1 - TauCeti.ballCutoff y (r / 2) x`. Each `kᵣ` is continuous, and
`∫ |k(x, y) - kᵣ(x, y)| dμ(y) ≤ M ∫_{dist x y < r} dist x y ^ (α - d) dμ(y) ≤ M C K r ^ α` with a
constant `K` depending only on `α` and `d` (`TauCeti.setLIntegral_ball_ofReal_dist_rpow_sub_le`),
which tends to `0` with `r` uniformly in `x`. The growth bound also makes the points null sets, so
the values of `k` on the diagonal do not matter. The operator of `k` is then the operator-norm
limit of the compact operators of the `kᵣ`
(`TauCeti.exists_isCompactOperator_of_tendsto_integral_norm_sub`). Kress states the theorems for
Jordan measurable sets and surfaces of class `C²` and for `α ≤ d`; the proof needs neither
restriction.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer 2014, Theorems 2.29 and 2.30.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped Topology NNReal

namespace TauCeti

section Cutoff

variable {𝕜 X : Type*} [RCLike 𝕜] [MetricSpace X]

/-- A kernel continuous off the diagonal, cut off near the diagonal: the continuous kernel
`(x, y) ↦ (1 - ballCutoff y (r / 2) x) * k x y`, which vanishes where `dist x y ≤ r / 2` and
agrees with `k` where `dist x y ≥ r`. -/
private def truncKernel (k : X → X → 𝕜) (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2})
    {r : ℝ} (hr : 0 < r) : C(X × X, 𝕜) where
  toFun p := ((1 - ballCutoff p.2 (r / 2) p.1 : ℝ) : 𝕜) * k p.1 p.2
  continuous_toFun := by
    have hc : Continuous fun p : X × X ↦ ballCutoff p.2 (r / 2) p.1 := by
      simp_rw [ballCutoff_apply]
      fun_prop
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : p.1 = p.2
    · -- Near the diagonal the truncated kernel vanishes.
      have hlt : dist p.1 p.2 < r / 2 := by rw [hp, dist_self]; positivity
      refine continuousAt_const (y := (0 : 𝕜)).congr ?_
      filter_upwards [(isOpen_lt continuous_dist continuous_const).mem_nhds hlt] with q hq
      simp [ballCutoff_eq_one_of_mem_closedBall (half_pos hr) (mem_closedBall.2 (le_of_lt hq))]
    · exact (RCLike.continuous_ofReal.comp (continuous_const.sub hc)).continuousAt.mul
        (hk.continuousAt (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hp))

private theorem truncKernel_apply (k : X → X → 𝕜) (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2})
    {r : ℝ} (hr : 0 < r) (x y : X) :
    truncKernel k hk hr (x, y) = ((1 - ballCutoff y (r / 2) x : ℝ) : 𝕜) * k x y :=
  (rfl)

/-- The truncation changes the kernel only where `dist x y < r`, and there by at most `|k x y|`. -/
private theorem norm_sub_truncKernel_le (k : X → X → 𝕜)
    (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2}) {r : ℝ} (hr : 0 < r) (x y : X) :
    ‖k x y - truncKernel k hk hr (x, y)‖ ≤ if dist x y < r then ‖k x y‖ else 0 := by
  have h : k x y - truncKernel k hk hr (x, y) = (ballCutoff y (r / 2) x : 𝕜) * k x y := by
    rw [truncKernel_apply]
    push_cast
    ring
  rw [h, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (ballCutoff_nonneg _ _ _)]
  split_ifs with hxy
  · exact mul_le_of_le_one_left (norm_nonneg _) (ballCutoff_le_one _ _ _)
  · simp [ballCutoff_eq_zero_of_two_mul_le_dist (half_pos hr)
      (by rw [mul_div_cancel₀ _ two_ne_zero]; exact not_lt.1 hxy)]

end Cutoff

section Growth

variable {𝕜 X : Type*} [RCLike 𝕜] [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {k : X → X → 𝕜} {C : ℝ≥0} {M α d : ℝ}

/-- Under the growth bound `μ (closedBall x r) ≤ C r^d` with `d > 0` the point `x` is a null set,
so `|k(x, y)| ≤ max M 0 · dist y x ^ (α - d)` holds for almost every `y`, with `y ≠ x`. -/
private theorem ae_norm_le_of_measure_closedBall_le
    (hμ : ∀ (x : X) r, 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ d)) (hd : 0 < d)
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - d)) (x : X) :
    ∀ᵐ y ∂μ, y ≠ x ∧ ‖k x y‖ ≤ max M 0 * dist y x ^ (α - d) := by
  have hx : μ {x} = 0 := measure_singleton_eq_zero_of_measure_closedBall_le ENNReal.coe_ne_top hd
    one_pos fun r hr _ ↦ hμ x r hr
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx] with y hy
  replace hy : y ≠ x := by simpa using hy
  refine ⟨hy, (hM x y hy.symm).trans ?_⟩
  rw [dist_comm]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

variable [OpensMeasurableSpace X] [CompactSpace X]

/-- Under the growth bound `μ (closedBall x r) ≤ C r^d`, `d > 0`, the sections of a kernel
continuous off the diagonal with `|k(x, y)| ≤ M dist x y ^ (α - d)`, `α > 0`, are integrable. -/
private theorem integrable_of_measure_closedBall_le
    (hμ : ∀ (x : X) r, 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ d)) (hd : 0 < d)
    (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2}) (hα : 0 < α)
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - d)) (x : X) :
    Integrable (k x) μ := by
  -- The bound `dist y x ^ (α - d)` is integrable: the compact space lies in a ball about `x`.
  obtain ⟨ρ, hρ⟩ := isCompact_univ.isBounded.subset_ball x
  have hm : Measurable fun y ↦ dist y x ^ (α - d) :=
    (continuous_id.dist continuous_const).measurable.pow_const _
  have hb : Integrable (fun y ↦ dist y x ^ (α - d)) μ := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun y ↦ by positivity)).2 ?_⟩
    calc ∫⁻ y, ENNReal.ofReal (dist y x ^ (α - d)) ∂μ
        ≤ ∫⁻ y in ball x ρ, ENNReal.ofReal (dist y x ^ (α - d)) ∂μ := by
          rw [← setLIntegral_univ]
          exact lintegral_mono_set hρ
      _ ≤ _ := setLIntegral_ball_ofReal_dist_rpow_sub_le (fun r hr _ ↦ hμ x r hr) hα
      _ < ⊤ := by finiteness
  -- `k x` is continuous off the null set `{x}`.
  have hkx : ContinuousOn (k x) {y | y ≠ x} :=
    hk.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ Ne.symm hy
  have hae := ae_norm_le_of_measure_closedBall_le hμ hd hM x
  refine (hb.const_mul (max M 0)).mono' ?_ (hae.mono fun y hy ↦ hy.2)
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {y | y ≠ x}) (hae.mono fun y hy ↦ hy.1)]
  exact hkx.aestronglyMeasurable isOpen_ne.measurableSet

/-- The truncated kernels approximate a weakly singular kernel in `L¹(μ)`, uniformly in `x`:
`∫ |k(x, y) - kᵣ(x, y)| dμ(y) ≤ max M 0 · C · max 1 (2^(d - α) / (1 - 2^(-α))) r^α`. -/
private theorem integral_norm_sub_truncKernel_le_of_measure_closedBall_le [IsFiniteMeasure μ]
    (hμ : ∀ (x : X) r, 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ d)) (hd : 0 < d)
    (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2}) (hα : 0 < α)
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - d)) {r : ℝ} (hr : 0 < r) (x : X) :
    ∫ y, ‖k x y - truncKernel k hk hr (x, y)‖ ∂μ ≤
      max M 0 * (C * (max 1 (2 ^ (d - α) / (1 - 2 ^ (-α))) * r ^ α)) := by
  have hint : Integrable (fun y ↦ k x y - truncKernel k hk hr (x, y)) μ :=
    (integrable_of_measure_closedBall_le hμ hd hk hα hM x).sub
      (Continuous.integrable_of_compactSpace (by fun_prop))
  rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  -- Off the ball `B(x, r)` the truncation does not change the kernel.
  have hle : ∀ᵐ y ∂μ, ‖k x y - truncKernel k hk hr (x, y)‖ₑ ≤ (ball x r).indicator
      (fun y ↦ ENNReal.ofReal (max M 0) * ENNReal.ofReal (dist y x ^ (α - d))) y := by
    filter_upwards [ae_norm_le_of_measure_closedBall_le hμ hd hM x] with y hy
    have h := norm_sub_truncKernel_le k hk hr x y
    rw [← ofReal_norm]
    by_cases hyx : y ∈ ball x r
    · rw [indicator_of_mem hyx, ← ENNReal.ofReal_mul (le_max_right _ _)]
      rw [ite_eq_left (by rwa [mem_ball, dist_comm] at hyx)] at h
      exact ENNReal.ofReal_le_ofReal (h.trans hy.2)
    · rw [ite_eq_right (by rwa [mem_ball, dist_comm] at hyx)] at h
      simp [indicator_of_notMem hyx, norm_le_zero_iff.1 h]
  calc ∫⁻ y, ‖k x y - truncKernel k hk hr (x, y)‖ₑ ∂μ
      ≤ ∫⁻ y, (ball x r).indicator
          (fun y ↦ ENNReal.ofReal (max M 0) * ENNReal.ofReal (dist y x ^ (α - d))) y ∂μ :=
        lintegral_mono_ae hle
    _ = ENNReal.ofReal (max M 0) * ∫⁻ y in ball x r, ENNReal.ofReal (dist y x ^ (α - d)) ∂μ := by
        rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (max M 0) *
          (C * ENNReal.ofReal (max 1 (2 ^ (d - α) / (1 - 2 ^ (-α))) * r ^ α)) := by
        gcongr
        exact setLIntegral_ball_ofReal_dist_rpow_sub_le (fun r hr _ ↦ hμ x r hr) hα
    _ = ENNReal.ofReal (max M 0 * (C * (max 1 (2 ^ (d - α) / (1 - 2 ^ (-α))) * r ^ α))) := by
        rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_mul C.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]

/-- **Compactness for weakly singular kernels against a measure of dimension `d`.** Let `X` be a
compact metric space with a measure `μ` whose closed balls satisfy `μ (closedBall x r) ≤ C r^d`
for every centre `x` and radius `r > 0`, where `d > 0`, and let `k` be a kernel on `X` that is
continuous off the diagonal and satisfies `|k(x, y)| ≤ M dist x y ^ (α - d)` for `x ≠ y`, where
`α > 0`. Then every section `y ↦ k(x, y) φ(y)` with `φ` continuous is integrable, and `k` is the
kernel of a compact operator on `C(X, 𝕜)`. For a surface of dimension `d` with its surface
measure this is Kress, Theorem 2.30. -/
theorem exists_isCompactOperator_of_weaklySingular_of_measure_closedBall_le
    (hμ : ∀ (x : X) r, 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ d)) (hd : 0 < d)
    (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2}) (hα : 0 < α)
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - d)) :
    (∀ (φ : C(X, 𝕜)) (x : X), Integrable (fun y ↦ k x y * φ y) μ) ∧
      ∃ A : C(X, 𝕜) →L[𝕜] C(X, 𝕜), IsKernelOperator μ k A ∧ IsCompactOperator A := by
  have := isCompact_univ.isFiniteMeasure_of_measure_closedBall_le (μ := μ) (by simp)
    ENNReal.coe_ne_top one_pos fun x _ r hr _ ↦ hμ x r hr
  have hint := integrable_of_measure_closedBall_le hμ hd hk hα hM
  set K : ℝ := max 1 (2 ^ (d - α) / (1 - 2 ^ (-α)))
  -- Approximate `k` by its truncations at radius `1 / (n + 1)`.
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  -- The `L¹` error bound `max M 0 · C K r ^ α` tends to `0` with `r`.
  have hε : Tendsto (fun n : ℕ ↦ max M 0 * (C * (K * (1 / (n + 1)) ^ α))) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul K |>.const_mul (C : ℝ)
      |>.const_mul (max M 0)
    rwa [Function.comp_def, Real.zero_rpow hα.ne', mul_zero, mul_zero, mul_zero] at h
  obtain ⟨A, hA, hAc, -⟩ := exists_isCompactOperator_of_tendsto_integral_norm_sub _ k hint
    (fun n ↦ truncKernel k hk (hr n)) hε
    fun n x ↦ integral_norm_sub_truncKernel_le_of_measure_closedBall_le hμ hd hk hα hM (hr n) x
  exact ⟨fun φ x ↦ (hint x).mul_bdd φ.continuous.aestronglyMeasurable
    (ae_of_all _ φ.norm_coe_le_norm), A, hA, hAc⟩

/-- **Weakly singular kernels are integrable on the product.** Let `X` be a compact metric space
with a measure `μ` such that `μ (closedBall x r) ≤ C r^d` for all `x` and `r > 0`, where `d > 0`.
A kernel `k` on `X` that is continuous off the diagonal and satisfies
`|k(x, y)| ≤ M dist x y ^ (α - d)` for `x ≠ y`, with `α > 0`, is integrable for `μ × μ`. -/
theorem integrable_uncurry_of_weaklySingular_of_measure_closedBall_le
    (hμ : ∀ (x : X) r, 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ d)) (hd : 0 < d)
    (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2}) (hα : 0 < α)
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - d)) :
    Integrable (uncurry k) (μ.prod μ) := by
  have := isCompact_univ.isFiniteMeasure_of_measure_closedBall_le (μ := μ) (by simp)
    ENNReal.coe_ne_top one_pos fun x _ r hr _ ↦ hμ x r hr
  have hdiag : MeasurableSet {p : X × X | p.1 ≠ p.2} :=
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  -- The diagonal is a null set, so the kernel is measurable.
  have hmeas : AEStronglyMeasurable (uncurry k) (μ.prod μ) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (μ := μ.prod μ) (s := {p | p.1 ≠ p.2})]
    · exact hk.aestronglyMeasurable hdiag
    · exact (Measure.ae_prod_iff_ae_ae hdiag).2 (.of_forall fun x ↦
        (ae_norm_le_of_measure_closedBall_le hμ hd hM x).mono fun y hy ↦ hy.1.symm)
  -- The integral of `|k(x, ·)|` is the value at `x` of the operator of `|k|` on the constant `1`.
  obtain ⟨-, A, hA, -⟩ := exists_isCompactOperator_of_weaklySingular_of_measure_closedBall_le
    (k := fun x y ↦ ‖k x y‖) hμ hd hk.norm hα (by simpa using hM)
  refine (integrable_prod_iff hmeas).2
    ⟨.of_forall (integrable_of_measure_closedBall_le hμ hd hk hα hM), ?_⟩
  have hcont : Continuous fun x ↦ ∫ y, ‖k x y‖ ∂μ :=
    (A 1).continuous.congr fun x ↦ by simp [isKernelOperator_iff.1 hA 1 x]
  exact hcont.integrable_of_compactSpace

end Growth

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

variable {G : Set E} [CompactSpace G] {k : G → G → 𝕜} {M α : ℝ}

/-- **Compactness for weakly singular kernels** (Kress, Theorem 2.29). Let `G` be a compact
subset of a finite-dimensional real normed space `E` of dimension `d`, with an additive Haar
measure `μ`, and let `k` be a kernel on `G` that is continuous off the diagonal and satisfies
`|k(x, y)| ≤ M |x - y| ^ (α - d)` for `x ≠ y`, where `α > 0`. Then every section
`y ↦ k(x, y) φ(y)` with `φ` continuous is integrable, and `k` is the kernel of a compact operator
on `C(G, 𝕜)`. -/
theorem exists_isCompactOperator_of_weaklySingular
    (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2}) (hα : 0 < α)
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - finrank ℝ E)) :
    (∀ (φ : C(G, 𝕜)) (x : G), Integrable (fun y ↦ k x y * φ y) (μ.comap ((↑) : G → E))) ∧
      ∃ A : C(G, 𝕜) →L[𝕜] C(G, 𝕜),
        IsKernelOperator (μ.comap ((↑) : G → E)) k A ∧ IsCompactOperator A := by
  have hG := MeasurableEmbedding.subtypeVal
    (isCompact_iff_compactSpace.2 ‹CompactSpace G›).measurableSet
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension `0`, `G` has at most one point and every kernel on it is continuous.
    have := IsFiniteMeasureOnCompacts.comap' μ continuous_subtypeVal hG
    let K : C(G × G, 𝕜) := ⟨fun p ↦ k p.1 p.2, continuous_of_const fun p q ↦ by
      rw [Subsingleton.elim p q]⟩
    exact ⟨fun φ x ↦ Continuous.integrable_of_compactSpace (continuous_of_const fun p q ↦ by
      rw [Subsingleton.elim p q]), kernelOperator _ K, isKernelOperator_kernelOperator _ K,
      isCompactOperator_of_continuousKernel _ K (isKernelOperator_kernelOperator _ K)⟩
  -- The trace of `μ` on `G` has the growth bound `μ (B(0, 1)) r ^ d` of the Haar measure.
  refine exists_isCompactOperator_of_weaklySingular_of_measure_closedBall_le
    (C := (μ (ball (0 : E) 1)).toNNReal) (fun x r hr ↦ ?_) (by exact_mod_cast finrank_pos) hk hα hM
  rw [hG.comap_apply]
  refine (measure_mono (t := closedBall (x : E) r) ?_).trans_eq ?_
  · exact fun _ ⟨_, hy, hyz⟩ ↦ hyz ▸ hy
  · simpa only [ENNReal.coe_toNNReal measure_ball_lt_top.ne, Real.rpow_natCast, mul_comm]
      using Measure.addHaar_closedBall μ (x : E) hr.le

end TauCeti
