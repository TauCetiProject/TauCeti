/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Integral.Kernel.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Compactness of integral operators with weakly singular kernels

Let `G` be a compact subset of a finite-dimensional real normed space `E` of dimension `d`, with
an additive Haar measure (Lebesgue measure on `ℝᵈ`). A kernel `k` on `G` is *weakly singular* when
it is continuous off the diagonal and `|k(x, y)| ≤ M |x - y| ^ (α - d)` for `x ≠ y`, with
`α > 0`. Such kernels are integrable in `y` although they may be unbounded near the diagonal, and
the integral operator `(A φ)(x) = ∫ k(x, y) φ(y) dy` is a compact operator on `C(G, 𝕜)`. These are
the kernels of the boundary integral equations of potential theory, for which the Riesz–Fredholm
theory of compact operators then applies.

## Main results

* `TauCeti.exists_isCompactOperator_of_weaklySingular`: a weakly singular kernel has integrable
  sections and is the kernel of a compact operator on `C(G, 𝕜)`.

The proof cuts the kernel off near the diagonal: `kᵣ(x, y) = χ(|x - y| / r) k(x, y)` with a
continuous `χ` that vanishes on `[0, 1/2]` and is `1` on `[1, ∞)`. Each `kᵣ` is continuous, and
`∫ |k(x, y) - kᵣ(x, y)| dy ≤ M ∫_{|z| < r} |z| ^ (α - d) dz`, which tends to `0` with `r`
uniformly in `x`, because `|z| ^ (α - d)` is locally integrable. The operator of `k` is then the
operator-norm limit of the compact operators of the `kᵣ`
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

/-- The continuous cutoff `t ↦ max 0 (min 1 (2t/r - 1))`, which is `0` for `t ≤ r/2` and `1`
for `t ≥ r`. -/
private def cutoff (r t : ℝ) : ℝ := max 0 (min 1 (2 * t / r - 1))

private theorem continuous_cutoff (r : ℝ) : Continuous (cutoff r) := by
  unfold cutoff
  fun_prop

private theorem cutoff_nonneg (r t : ℝ) : 0 ≤ cutoff r t := le_max_left _ _

private theorem cutoff_le_one (r t : ℝ) : cutoff r t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem cutoff_eq_zero {r t : ℝ} (hr : 0 < r) (ht : t ≤ r / 2) : cutoff r t = 0 := by
  have : 2 * t / r ≤ 1 := by rw [div_le_one hr]; linarith
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem cutoff_eq_one {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) : cutoff r t = 1 := by
  have : 2 ≤ 2 * t / r := by rw [le_div_iff₀ hr]; linarith
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

variable {𝕜 X : Type*} [RCLike 𝕜] [MetricSpace X]

/-- A kernel continuous off the diagonal, cut off near the diagonal: the continuous kernel
`(x, y) ↦ cutoff r (dist x y) * k x y`, which vanishes where `dist x y ≤ r / 2` and agrees with
`k` where `dist x y ≥ r`. -/
private def truncKernel (k : X → X → 𝕜) (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2})
    {r : ℝ} (hr : 0 < r) : C(X × X, 𝕜) where
  toFun p := (cutoff r (dist p.1 p.2) : 𝕜) * k p.1 p.2
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : p.1 = p.2
    · -- Near the diagonal the truncated kernel vanishes.
      have hlt : dist p.1 p.2 < r / 2 := by rw [hp, dist_self]; positivity
      refine continuousAt_const (y := (0 : 𝕜)).congr ?_
      filter_upwards [(isOpen_lt continuous_dist continuous_const).mem_nhds hlt] with q hq
      simp [cutoff_eq_zero hr (le_of_lt hq)]
    · exact (RCLike.continuous_ofReal.comp ((continuous_cutoff r).comp continuous_dist)
        ).continuousAt.mul (hk.continuousAt (isOpen_ne_fun continuous_fst continuous_snd
          |>.mem_nhds hp))

private theorem truncKernel_apply (k : X → X → 𝕜) (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2})
    {r : ℝ} (hr : 0 < r) (x y : X) :
    truncKernel k hk hr (x, y) = (cutoff r (dist x y) : 𝕜) * k x y :=
  (rfl)

/-- The truncation changes the kernel only where `dist x y < r`, and there by at most `|k x y|`. -/
private theorem norm_sub_truncKernel_le (k : X → X → 𝕜)
    (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2}) {r : ℝ} (hr : 0 < r) (x y : X) :
    ‖k x y - truncKernel k hk hr (x, y)‖ ≤ if dist x y < r then ‖k x y‖ else 0 := by
  have h : k x y - truncKernel k hk hr (x, y) = ((1 - cutoff r (dist x y) : ℝ) : 𝕜) * k x y := by
    rw [truncKernel_apply]
    push_cast
    ring
  rw [h, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.2 (cutoff_le_one _ _))]
  split_ifs with hxy
  · exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [cutoff_nonneg r (dist x y)])
  · simp [cutoff_eq_one hr (not_lt.1 hxy)]

end Cutoff

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

section Singularity

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem preimage_sub_right_ball (x : E) (r : ℝ) : (· - x) ⁻¹' ball 0 r = ball x r := by
  ext z
  simp [dist_eq_norm]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The integral of `‖z - x‖ ^ s` over a ball centred at `x` does not depend on `x`. -/
private theorem setIntegral_ball_norm_sub_rpow (x : E) (r s : ℝ) :
    ∫ z in ball x r, ‖z - x‖ ^ s ∂μ = ∫ z in ball 0 r, ‖z‖ ^ s ∂μ := by
  rw [← preimage_sub_right_ball x r]
  exact (measurePreserving_sub_right μ x).setIntegral_preimage_emb
    (MeasurableEquiv.subRight x).measurableEmbedding (fun z ↦ ‖z‖ ^ s) (ball 0 r)

/-- The singularity `‖z - x‖ ^ (α - d)` with `α > 0` is integrable on balls. -/
private theorem integrableOn_ball_norm_sub_rpow [Nontrivial E] (x : E) {α : ℝ} (hα : 0 < α)
    (r : ℝ) : IntegrableOn (fun z ↦ ‖z - x‖ ^ (α - finrank ℝ E)) (ball x r) μ := by
  have h0 : IntegrableOn (fun z : E ↦ ‖z‖ ^ (α - finrank ℝ E)) (ball 0 r) μ :=
    integrableOn_ball_of_norm_le_rpow (C := 1) (α := finrank ℝ E - α) finrank_pos
      (by linarith) (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (by positivity), one_mul, neg_sub])
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  rw [← (measurePreserving_sub_right μ x).integrableOn_comp_preimage
    (MeasurableEquiv.subRight x).measurableEmbedding, preimage_sub_right_ball] at h0
  exact h0

/-- The integral of the singularity `‖z‖ ^ (α - d)` over the ball of radius `1 / (n + 1)` tends
to `0`. -/
private theorem tendsto_setIntegral_ball_rpow [Nontrivial E] {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ ∫ z in ball (0 : E) (1 / (n + 1)), ‖z‖ ^ (α - finrank ℝ E) ∂μ)
      atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := μ)
    (f := fun z : E ↦ ‖z‖ ^ (α - finrank ℝ E)) (s := fun n : ℕ ↦ ball (0 : E) (1 / (n + 1)))
    (fun _ ↦ measurableSet_ball) (fun m n hmn ↦ ball_subset_ball (by gcongr))
    ⟨0, by simpa using integrableOn_ball_norm_sub_rpow μ 0 hα 1⟩
  -- The balls shrink to `{0}`, a null set.
  have hsub : (⋂ n : ℕ, ball (0 : E) (1 / (n + 1))) ⊆ {0} := fun z hz ↦ by
    simp only [mem_iInter, mem_ball_zero_iff] at hz
    have : ‖z‖ ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (hz n).le
    simpa using this
  rwa [Measure.restrict_eq_zero.2 (measure_mono_null hsub (measure_singleton 0)),
    integral_zero_measure] at h

end Singularity

variable {G : Set E} [CompactSpace G]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace G] in
private theorem dist_eq_norm_sub_subtype (x y : G) : dist x y = ‖(y : E) - x‖ := by
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm]

variable [Nontrivial E] {k : G → G → 𝕜} {M α : ℝ}

/-- Away from the point `x` itself, `|k(x, y)|` is bounded by `max M 0 ‖y - x‖ ^ (α - d)`, and
the point is a null set. -/
private theorem ae_norm_le_of_weaklySingular
    (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - finrank ℝ E)) (x : G) :
    ∀ᵐ y ∂μ.comap ((↑) : G → E), y ≠ x ∧
      ‖k x y‖ ≤ max M 0 * ‖(y : E) - x‖ ^ (α - finrank ℝ E) := by
  have hG : IsCompact G := isCompact_iff_compactSpace.2 ‹_›
  have hx : μ.comap ((↑) : G → E) {x} = 0 := by
    rw [(MeasurableEmbedding.subtypeVal hG.isClosed.measurableSet).comap_apply, image_singleton,
      measure_singleton]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx] with y hy
  replace hy : y ≠ x := by simpa using hy
  refine ⟨hy, (hM x y hy.symm).trans ?_⟩
  rw [dist_eq_norm_sub_subtype]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The sections of a weakly singular kernel are integrable. -/
private theorem integrable_of_weaklySingular (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2})
    (hα : 0 < α) (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - finrank ℝ E)) (x : G) :
    Integrable (k x) (μ.comap ((↑) : G → E)) := by
  have hG : IsCompact G := isCompact_iff_compactSpace.2 ‹_›
  have hGm : MeasurableSet G := hG.isClosed.measurableSet
  -- The bound `max M 0 ‖y - x‖ ^ (α - d)` is integrable on `G ⊆ ball x R`.
  obtain ⟨R, hR⟩ := hG.isBounded.subset_ball (x : E)
  have hb := (integrableOn_iff_comap_subtypeVal hGm).1
    (((integrableOn_ball_norm_sub_rpow μ x hα R).mono_set hR).const_mul (max M 0))
  -- `k x` is continuous off the null set `{x}`.
  have hkx : ContinuousOn (k x) {y | y ≠ x} :=
    hk.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ Ne.symm hy
  have hae := ae_norm_le_of_weaklySingular μ hM x
  refine hb.mono' ?_ (hae.mono fun y hy ↦ hy.2)
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {y | y ≠ x}) (hae.mono fun y hy ↦ hy.1)]
  exact hkx.aestronglyMeasurable isOpen_ne.measurableSet

/-- The truncated kernels approximate a weakly singular kernel in `L¹`, uniformly in `x`:
`∫ |k(x, y) - kᵣ(x, y)| dy ≤ max M 0 ∫_{|z| < r} |z| ^ (α - d) dz`. -/
private theorem integral_norm_sub_truncKernel_le (hk : ContinuousOn (uncurry k) {p | p.1 ≠ p.2})
    (hα : 0 < α) (hM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * dist x y ^ (α - finrank ℝ E))
    {r : ℝ} (hr : 0 < r) (x : G) :
    ∫ y, ‖k x y - truncKernel k hk hr (x, y)‖ ∂μ.comap ((↑) : G → E) ≤
      max M 0 * ∫ z in ball (0 : E) r, ‖z‖ ^ (α - finrank ℝ E) ∂μ := by
  have hGm : MeasurableSet G := (isCompact_iff_compactSpace.2 ‹_›).isClosed.measurableSet
  set b : E → ℝ := (ball (x : E) r).indicator fun z ↦ max M 0 * ‖z - x‖ ^ (α - finrank ℝ E)
    with hb_def
  have hb : Integrable b μ := IntegrableOn.integrable_indicator
    ((integrableOn_ball_norm_sub_rpow μ x hα r).const_mul _) measurableSet_ball
  have hb0 : 0 ≤ b := indicator_nonneg fun z _ ↦ by positivity
  calc ∫ y, ‖k x y - truncKernel k hk hr (x, y)‖ ∂μ.comap ((↑) : G → E)
      ≤ ∫ y : G, b y ∂μ.comap ((↑) : G → E) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ norm_nonneg _)
          ((integrableOn_iff_comap_subtypeVal hGm).1 hb.integrableOn) ?_
        filter_upwards [ae_norm_le_of_weaklySingular μ hM x] with y hy
        refine (norm_sub_truncKernel_le k hk hr x y).trans ?_
        split_ifs with hxy
        · rw [dist_eq_norm_sub_subtype] at hxy
          rw [hb_def, indicator_of_mem (by simpa [dist_eq_norm] using hxy)]
          exact hy.2
        · exact hb0 _
    _ = ∫ z in G, b z ∂μ := integral_subtype_comap hGm b
    _ ≤ ∫ z, b z ∂μ := setIntegral_le_integral hb (ae_of_all _ hb0)
    _ = max M 0 * ∫ z in ball (0 : E) r, ‖z‖ ^ (α - finrank ℝ E) ∂μ := by
        rw [integral_indicator measurableSet_ball, integral_const_mul,
          setIntegral_ball_norm_sub_rpow]

omit [Nontrivial E] in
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
  obtain ⟨A, hA, hAc, -⟩ := exists_isCompactOperator_of_tendsto_integral_norm_sub _ k hint
    (fun n ↦ truncKernel k hk (hr n)) (by simpa using
      (tendsto_setIntegral_ball_rpow μ hα).const_mul (max M 0))
    fun n x ↦ integral_norm_sub_truncKernel_le μ hk hα hM (hr n) x
  exact ⟨fun φ x ↦ (hint x).mul_bdd φ.continuous.aestronglyMeasurable
    (ae_of_all _ φ.norm_coe_le_norm), A, hA, hAc⟩

end TauCeti
