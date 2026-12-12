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
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.MetricSpace.BallCutoff

/-!
# Compactness of integral operators with weakly singular kernels

Let `G` be a compact subset of a finite-dimensional real normed space `E` of dimension `d`, with
an additive Haar measure (Lebesgue measure on `ℝᵈ`). A kernel `k` on `G` is *weakly singular* when
it is continuous off the diagonal and `|k(x, y)| ≤ M |x - y| ^ (α - d)` for `x ≠ y`, with
`α > 0`. Such kernels are integrable in `y` although they may be unbounded near the diagonal, and
the integral operator `(A φ)(x) = ∫ k(x, y) φ(y) dy` is a compact operator on `C(G, 𝕜)`. This is
the volume case, with `dy` the Haar measure of `E` restricted to `G`, as for weakly singular
volume potentials. The surface version used for boundary integral equations, which integrates
over a `(d - 1)`-dimensional surface against surface measure with exponent `α - (d - 1)`
(Kress, Theorem 2.30), is not covered here: such a surface is a null set for the Haar measure.

## Main results

* `TauCeti.exists_isCompactOperator_of_weaklySingular`: a weakly singular kernel has integrable
  sections and is the kernel of a compact operator on `C(G, 𝕜)`.

The proof cuts the kernel off near the diagonal: `kᵣ(x, y) = χ(|x - y| / r) k(x, y)` with a
continuous `χ` that vanishes on `[0, 1/2]` and is `1` on `[1, ∞)`, namely
`1 - TauCeti.ballCutoff y (r / 2) x`. Each `kᵣ` is continuous, and
`∫ |k(x, y) - kᵣ(x, y)| dy ≤ M ∫_{|x - y| < r} |x - y| ^ (α - d) dy = M d μ(B(0, 1)) r ^ α / α`
(`TauCeti.integral_norm_sub_rpow_ball`), which tends to `0` with `r` uniformly in `x`. The
operator of `k` is then the operator-norm limit of the compact operators of the `kᵣ`
(`TauCeti.exists_isCompactOperator_of_tendsto_integral_norm_sub`). Kress states the theorem for
Jordan measurable `G` and `α ≤ d`; the proof needs neither restriction.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer 2014, Theorem 2.29.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped Topology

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

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

variable {G : Set E} [CompactSpace G] {k : G → G → 𝕜} {M α : ℝ}

/-- Away from the point `x` itself, `|k(x, y)|` is bounded by `max M 0 ‖x - y‖ ^ (α - d)`, and
the point is a null set. -/
private theorem ae_norm_le_of_weaklySingular [Nontrivial E]
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - finrank ℝ E)) (x : G) :
    ∀ᵐ y ∂μ.comap ((↑) : G → E), y ≠ x ∧
      ‖k x y‖ ≤ max M 0 * ‖(x : E) - y‖ ^ (α - finrank ℝ E) := by
  have hG : IsCompact G := isCompact_iff_compactSpace.2 ‹_›
  have hx : μ.comap ((↑) : G → E) {x} = 0 := by
    rw [(MeasurableEmbedding.subtypeVal hG.isClosed.measurableSet).comap_apply, image_singleton,
      measure_singleton]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx] with y hy
  replace hy : y ≠ x := by simpa using hy
  refine ⟨hy, (hM x y hy.symm).trans ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The sections of a weakly singular kernel are integrable. -/
private theorem integrable_of_weaklySingular [Nontrivial E]
    (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2}) (hα : 0 < α)
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - finrank ℝ E)) (x : G) :
    Integrable (k x) (μ.comap ((↑) : G → E)) := by
  have hG : IsCompact G := isCompact_iff_compactSpace.2 ‹_›
  -- The bound `max M 0 ‖x - y‖ ^ (α - d)` is integrable on the bounded set `G`.
  have hb := (integrableOn_iff_comap_subtypeVal hG.isClosed.measurableSet).1
    ((integrableOn_norm_sub_rpow_of_isBounded (mu := μ) (s := α - finrank ℝ E) (by linarith)
      hG.isBounded (x : E)).const_mul (max M 0))
  -- `k x` is continuous off the null set `{x}`.
  have hkx : ContinuousOn (k x) {y | y ≠ x} :=
    hk.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ Ne.symm hy
  have hae := ae_norm_le_of_weaklySingular μ hM x
  refine hb.mono' ?_ (hae.mono fun y hy ↦ hy.2)
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {y | y ≠ x}) (hae.mono fun y hy ↦ hy.1)]
  exact hkx.aestronglyMeasurable isOpen_ne.measurableSet

/-- The truncated kernels approximate a weakly singular kernel in `L¹`, uniformly in `x`:
`∫ |k(x, y) - kᵣ(x, y)| dy ≤ max M 0 ∫_{|x - y| < r} |x - y| ^ (α - d) dy`, which is
`max M 0 · d μ(B(0, 1)) r ^ α / α`. -/
private theorem integral_norm_sub_truncKernel_le [Nontrivial E]
    (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2}) (hα : 0 < α)
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - finrank ℝ E)) {r : ℝ} (hr : 0 < r)
    (x : G) :
    ∫ y, ‖k x y - truncKernel k hk hr (x, y)‖ ∂μ.comap ((↑) : G → E) ≤
      max M 0 * (finrank ℝ E * μ.real (ball (0 : E) 1) * (r ^ α / α)) := by
  have hGm : MeasurableSet G := (isCompact_iff_compactSpace.2 ‹_›).isClosed.measurableSet
  set b : E → ℝ := (ball (x : E) r).indicator fun z ↦ max M 0 * ‖(x : E) - z‖ ^ (α - finrank ℝ E)
    with hb_def
  have hb : Integrable b μ := IntegrableOn.integrable_indicator
    ((integrableOn_norm_sub_rpow_ball (mu := μ) (s := α - finrank ℝ E) (by linarith)
      (x : E)).const_mul _) measurableSet_ball
  have hb0 : 0 ≤ b := indicator_nonneg fun z _ ↦ by positivity
  calc ∫ y, ‖k x y - truncKernel k hk hr (x, y)‖ ∂μ.comap ((↑) : G → E)
      ≤ ∫ y : G, b y ∂μ.comap ((↑) : G → E) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ norm_nonneg _)
          ((integrableOn_iff_comap_subtypeVal hGm).1 hb.integrableOn) ?_
        filter_upwards [ae_norm_le_of_weaklySingular μ hM x] with y hy
        refine (norm_sub_truncKernel_le k hk hr x y).trans ?_
        split_ifs with hxy
        · rw [hb_def, indicator_of_mem (by rwa [Subtype.dist_eq, dist_comm] at hxy)]
          exact hy.2
        · exact hb0 _
    _ = ∫ z in G, b z ∂μ := integral_subtype_comap hGm b
    _ ≤ ∫ z, b z ∂μ := setIntegral_le_integral hb (ae_of_all _ hb0)
    _ = max M 0 * (finrank ℝ E * μ.real (ball (0 : E) 1) * (r ^ α / α)) := by
        rw [integral_indicator measurableSet_ball, integral_const_mul,
          integral_norm_sub_rpow_ball (by linarith) hr.le, add_sub_cancel]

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
  have := IsFiniteMeasureOnCompacts.comap' μ continuous_subtypeVal
    (MeasurableEmbedding.subtypeVal (isCompact_iff_compactSpace.2 ‹CompactSpace G›).measurableSet)
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension `0`, `G` has at most one point and every kernel on it is continuous.
    let K : C(G × G, 𝕜) := ⟨fun p ↦ k p.1 p.2, continuous_of_const fun p q ↦ by
      rw [Subsingleton.elim p q]⟩
    exact ⟨fun φ x ↦ Continuous.integrable_of_compactSpace (continuous_of_const fun p q ↦ by
      rw [Subsingleton.elim p q]), kernelOperator _ K, isKernelOperator_kernelOperator _ K,
      isCompactOperator_of_continuousKernel _ K (isKernelOperator_kernelOperator _ K)⟩
  have hint := integrable_of_weaklySingular μ hk hα hM
  -- Approximate `k` by its truncations at radius `1 / (n + 1)`.
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  -- The `L¹` error bound `max M 0 · d μ(B(0, 1)) r ^ α / α` tends to `0` with `r`.
  have hε : Tendsto (fun n : ℕ ↦ max M 0 * (finrank ℝ E * μ.real (ball (0 : E) 1) *
      ((1 / (n + 1)) ^ α / α))) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat).div_const α
      |>.const_mul (finrank ℝ E * μ.real (ball (0 : E) 1)) |>.const_mul (max M 0)
    rwa [Real.zero_rpow hα.ne', zero_div, mul_zero, mul_zero] at h
  obtain ⟨A, hA, hAc, -⟩ := exists_isCompactOperator_of_tendsto_integral_norm_sub _ k hint
    (fun n ↦ truncKernel k hk (hr n)) hε
    fun n x ↦ integral_norm_sub_truncKernel_le μ hk hα hM (hr n) x
  exact ⟨fun φ x ↦ (hint x).mul_bdd φ.continuous.aestronglyMeasurable
    (ae_of_all _ φ.norm_coe_le_norm), A, hA, hAc⟩

end TauCeti
