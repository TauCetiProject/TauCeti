/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Mollification
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop
import TauCeti.MeasureTheory.Function.LpSeminorm.CompactExhaustion
import TauCeti.MeasureTheory.Function.MemLpLoc.Ball
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Poincaré–Wirtinger inequality on balls for weakly differentiable maps

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ`, `Ω ⊆ E`
open, and `F` a real normed space. Let `u : E → F` have the weak derivative `Du` on `Ω`
(`TauCeti.HasWeakFDerivOn`), and let `B = B(x, r)` be a ball contained in `Ω`; the closed ball need
not be. For `1 ≤ p ≤ ∞`:

* `‖u - u_B‖_{Lᵖ(B)} ≤ 2 ^ (n + 1) r ‖Du‖_{Lᵖ(B)}`, where `u_B` is the average of `u` over `B`
  (`TauCeti.HasWeakFDerivOn.eLpNorm_sub_setAverage_ball_le`). The constant is that of the inequality
  for `C¹` functions, `TauCeti.eLpNorm_sub_setAverage_le_of_convex`, and does not depend on `F`. It
  is not sharp.
* `⨍_B ‖u - u_B‖ ≤ C r ^ (1 - n/p) ‖Du‖_{Lᵖ(B)}`, with `C` depending on `n`, `p` and the
  normalization of `μ` (`TauCeti.HasWeakFDerivOn.setLAverage_enorm_sub_setAverage_ball_le`).
* If `φ` is a smooth bump centred at `0` with outer radius `r ≤ K φ.rIn`, the same bound holds with
  `u_B` replaced by the value `(φ ⋆ u) x` of the mollification at the centre of `B`, and the
  constant multiplied by `1 + K ^ n`
  (`TauCeti.HasWeakFDerivOn.setLAverage_enorm_sub_normed_convolution_le`).

At `p = n` the last bound is `C ‖Du‖_{Lⁿ(B)}`, with no power of the radius. For
`u ∈ W^{1,n}_loc(Ω; F)` it tends to `0` with the radius, uniformly for `x` in a compact subset of
`Ω` (`TauCeti.MemW1pLoc.exists_pos_forall_setLAverage_enorm_sub_normed_convolution_le`).

## Implementation

No integrability of `u` or `Du` on `B` is assumed: if `‖Du‖_{Lᵖ(B)}` is finite, then `u` is
integrable on `B` (`TauCeti.HasWeakFDerivOn.integrableOn_ball`), and otherwise the bounds are
trivial. For `p < ∞` the inequality for `C¹` functions is applied on balls `B_t` with `t < r` to the
mollifications of `u`, whose derivatives on `B_t` are bounded in `Lᵖ` by `Du` on `B`, and one passes
to the limit first in the mollification and then in `t`. For `p = ∞` one lets the exponent tend to
`∞`.

## References

* P. Hajłasz, *Sobolev mappings between manifolds and metric spaces* (2009), (2.1), p. 188.
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution ENNReal NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens E} {u : E → F}
  {Du : E → E →L[ℝ] F} {x : E} {r : ℝ}

/-- The constant of the Poincaré–Wirtinger inequality on a ball of radius `r`, for averages over the
concentric ball of radius `s`. -/
private theorem ofReal_wirtinger_const {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (μ.real (ball (0 : E) 1) * (2 * r) ^ (finrank ℝ E + 1) / μ.real (ball x s)) =
      ENNReal.ofReal ((2 * r) ^ (finrank ℝ E + 1) / s ^ finrank ℝ E) := by
  have h1 : μ.real (ball (0 : E) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne).ne'
  rw [Measure.addHaar_real_ball_of_pos μ x hs]
  congr 1
  field_simp

/-- Functions converging in `L¹` of a set to an integrable function are eventually integrable. -/
private theorem eventually_integrableOn_of_tendsto_eLpNorm_sub {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] {ν : Measure X} {w : X → G} {v : ℕ → X → G} {t : Set X}
    (hw : IntegrableOn w t ν)
    (hv : Tendsto (fun k ↦ eLpNorm (v k - w) 1 (ν.restrict t)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, IntegrableOn (v k) t ν := by
  filter_upwards [hv.eventually_ne ENNReal.zero_ne_top] with k hk
  have hd : MemLp (v k - w) 1 (ν.restrict t) :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hk.lt_top
  exact ((memLp_one_iff_integrable.1 hd).add hw).congr (.of_forall fun y ↦ by simp)

/-- The averages of an integrable function over balls of radii increasing to `r` converge to its
average over the ball of radius `r`. -/
private theorem tendsto_setAverage_ball (hr : 0 < r) (hu : IntegrableOn u (ball x r) μ) {s : ℕ → ℝ}
    (hsm : StrictMono s) (hsr : ∀ k, s k ∈ Ioo 0 r) (hs : Tendsto s atTop (𝓝 r)) :
    Tendsto (fun k ↦ ⨍ z in ball x (s k), u z ∂μ) atTop (𝓝 (⨍ z in ball x r, u z ∂μ)) := by
  have hU : ⋃ k, ball x (s k) = ball x r := by
    refine Subset.antisymm (iUnion_subset fun k ↦ ball_subset_ball (hsr k).2.le) fun y hy ↦ ?_
    obtain ⟨k, hk⟩ := (hs.eventually (eventually_gt_nhds (mem_ball.1 hy))).exists
    exact mem_iUnion.2 ⟨k, hk⟩
  have hvol : Tendsto (fun k ↦ μ.real (ball x (s k))) atTop (𝓝 (μ.real (ball x r))) := by
    simp_rw [Measure.addHaar_real_ball_of_pos μ x hr,
      fun k ↦ Measure.addHaar_real_ball_of_pos μ x (hsr k).1]
    exact (hs.pow _).mul_const _
  simp_rw [setAverage_eq]
  refine (hvol.inv₀ ?_).smul ?_
  · exact (ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne).ne'
  · have := tendsto_setIntegral_of_monotone (μ := μ) (f := u)
      (fun k ↦ measurableSet_ball (x := x) (ε := s k))
      (fun i j hij ↦ ball_subset_ball (hsm.monotone hij)) (by rwa [hU])
    rwa [hU] at this

/-- If the derivative of `φ ⋆ u` on `B_t` is `φ ⋆ Du`, and `φ` has radius at most `r - t`, then the
derivative of `φ ⋆ u` on `B_t` is bounded in `Lᵖ` by `Du` on `B_r`. -/
private theorem eLpNorm_fderiv_normed_convolution_ball_le (φ : ContDiffBump (0 : E)) {t : ℝ}
    (hφ : ∀ y ∈ ball x t, HasFDerivAt (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u)
      ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] Du) y) y)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hr : φ.rOut ≤ r - t) :
    eLpNorm (fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u)) p (μ.restrict (ball x t)) ≤
      eLpNorm Du p (μ.restrict (ball x r)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  calc eLpNorm (fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u)) p (μ.restrict (ball x t))
      = eLpNorm (φ.normed μ ⋆[lsmul ℝ ℝ, μ] Du) p (μ.restrict (ball x t)) :=
        eLpNorm_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ (hφ y hy).fderiv)
    _ ≤ eLpNorm Du p (μ.restrict (thickening (r - t) (ball x t))) :=
        eLpNorm_normed_convolution_restrict_le hp' φ hr Du
    _ ≤ eLpNorm Du p (μ.restrict (ball x r)) := by
        refine eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)
        exact (Metric.thickening_ball _ _ _).trans (ball_subset_ball (by linarith))

/-- The Poincaré–Wirtinger inequality on a ball, for averages over a smaller concentric ball `B_s`
and with the derivative on a larger concentric ball. The proof applies the `C¹` inequality to the
mollifications of `u`, whose derivatives on `B_t` are bounded by that of `u` on `B_r`. -/
private theorem eLpNorm_sub_setAverage_ball_le_of_lt (h : HasWeakFDerivOn μ Ω u Du)
    (hB : ball x r ⊆ Ω) (hp : 1 ≤ p) (hp' : p ≠ ∞) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (htr : t < r) :
    eLpNorm (fun y ↦ u y - ⨍ z in ball x s, u z ∂μ) p (μ.restrict (ball x t)) ≤
      ENNReal.ofReal ((2 * r) ^ (finrank ℝ E + 1) / s ^ finrank ℝ E) *
        eLpNorm Du p (μ.restrict (ball x r)) := by
  have := h.completeSpace
  have ht : 0 < t := hs.trans_le hst
  have hc : IsCompact (closure (ball x t)) := isBounded_ball.isCompact_closure
  have hcΩ : closure (ball x t) ⊆ Ω := (closure_ball_subset_closedBall).trans
    ((closedBall_subset_ball htr).trans hB)
  have hμs : μ (ball x s) ≠ 0 := (measure_ball_pos μ x hs).ne'
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking one_pos
  let v : ℕ → E → F := fun k ↦ (φ k).normed μ ⋆[lsmul ℝ ℝ, μ] u
  -- The mollifications converge in `L¹(B_t)`, hence so do their averages over `B_s`.
  have huint : IntegrableOn u (ball x t) μ :=
    (h.locallyIntegrableOn.integrableOn_compact_subset hcΩ hc).mono_set subset_closure
  have hv : Tendsto (fun k ↦ eLpNorm (v k - u) 1 (μ.restrict (ball x t))) atTop (𝓝 0) :=
    ((memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed).2
      h.locallyIntegrableOn).tendsto_eLpNorm_normed_convolution_sub le_rfl ENNReal.one_ne_top hφ hc
        hcΩ
  have hvm := eventually_integrableOn_of_tendsto_eLpNorm_sub huint hv
  have havg : Tendsto (fun k ↦ ⨍ z in ball x s, v k z ∂μ) atTop (𝓝 (⨍ z in ball x s, u z ∂μ)) := by
    have := (tendsto_setIntegral_of_L1' u hvm hv (ball x s)).const_smul (μ.real (ball x s))⁻¹
    simpa only [setAverage_eq,
      Measure.restrict_restrict_of_subset (ball_subset_ball hst)] using this
  have hsm := h.eventually_contDiffAt_and_hasFDerivAt_normed_convolution hφ hc hcΩ
  obtain ⟨n, hn, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hv).exists_seq_tendsto_ae
  -- Apply the `C¹` inequality to the mollifications.
  have hbound : ∀ᶠ k in atTop,
      eLpNorm (fun y ↦ v k y - ⨍ z in ball x s, v k z ∂μ) p (μ.restrict (ball x t)) ≤
        ENNReal.ofReal ((2 * r) ^ (finrank ℝ E + 1) / s ^ finrank ℝ E) *
          eLpNorm Du p (μ.restrict (ball x r)) := by
    filter_upwards [hsm, hφ.eventually (eventually_le_nhds (sub_pos.2 htr))] with k hk hkr
    have hvC : ContDiffOn ℝ 1 (v k) (ball x t) := fun y hy ↦
      ((hk y hy).1.of_le (by exact_mod_cast le_top)).contDiffWithinAt
    refine (eLpNorm_sub_setAverage_le_of_convex (convex_ball x t) isBounded_ball hvC
      (ball_subset_ball hst) hμs hp hp').trans (mul_le_mul' ?_ ?_)
    · rw [← ofReal_wirtinger_const (μ := μ) (x := x) hs]
      gcongr
      exact (diam_ball ht.le).trans (by gcongr)
    · exact eLpNorm_fderiv_normed_convolution_ball_le (φ k) (fun y hy ↦ (hk y hy).2) hp hp' hkr
  -- Pass to the limit along an almost everywhere convergent subsequence.
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hbound.and hvm)
  have hnK (k : ℕ) : K ≤ n (k + K) := (Nat.le_add_left K k).trans (hn.le_apply)
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun k y ↦ v (n (k + K)) y - ⨍ z in ball x s, v (n (k + K)) z ∂μ)
    (.of_forall fun k ↦ (hK _ (hnK k)).1)
    (fun k ↦ (hK _ (hnK k)).2.aestronglyMeasurable.sub aestronglyMeasurable_const)
    (huint.aestronglyMeasurable.sub aestronglyMeasurable_const) (hae.mono fun y hy ↦ ?_)
  exact (hy.comp (tendsto_add_atTop_nat K)).sub
    (havg.comp (hn.tendsto_atTop.comp (tendsto_add_atTop_nat K)))

/-- The case `p < ∞` of the Poincaré–Wirtinger inequality on balls. -/
private theorem eLpNorm_sub_setAverage_ball_le_of_ne_top (h : HasWeakFDerivOn μ Ω u Du)
    (hB : ball x r ⊆ Ω) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hr : 0 < r) :
    eLpNorm (fun y ↦ u y - ⨍ z in ball x r, u z ∂μ) p (μ.restrict (ball x r)) ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r) * eLpNorm Du p (μ.restrict (ball x r)) := by
  set N := eLpNorm Du p (μ.restrict (ball x r))
  rcases eq_or_ne N ∞ with hN | hN
  · rw [hN, ENNReal.mul_top (by positivity)]
    exact le_top
  have hum : AEStronglyMeasurable u (μ.restrict (ball x r)) :=
    h.locallyIntegrableOn.aestronglyMeasurable.mono_measure (Measure.restrict_mono hB le_rfl)
  -- By exhaustion, the averages over `B_s` with `s < r` give a bound on all of `B_r`.
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 r) :
      eLpNorm (fun y ↦ u y - ⨍ z in ball x s, u z ∂μ) p (μ.restrict (ball x r)) ≤
        ENNReal.ofReal ((2 * r) ^ (finrank ℝ E + 1) / s ^ finrank ℝ E) * N := by
    refine eLpNorm_restrict_le_of_forall_isCompact isOpen_ball hp'
      (hum.sub aestronglyMeasurable_const) fun C hC hCc ↦ ?_
    obtain ⟨t, htr, hCt⟩ := exists_lt_subset_ball hCc.isClosed hC
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono
      (hCt.trans (ball_subset_ball (le_max_left t s))) le_rfl)).trans ?_
    exact eLpNorm_sub_setAverage_ball_le_of_lt h hB hp hp' hs.1 (le_max_right t s)
      (max_lt htr hs.2)
  -- In particular `u` is integrable on `B_r`, so its averages over `B_s` converge as `s → r`.
  have : Fact (μ (ball x r) < ∞) := ⟨measure_ball_lt_top⟩
  have huint : IntegrableOn u (ball x r) μ := by
    have hmem : MemLp (fun y ↦ u y - ⨍ z in ball x (r / 2), u z ∂μ) p (μ.restrict (ball x r)) :=
      (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 <|
        (hbound (r / 2) ⟨by positivity, by linarith⟩).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN.lt_top)
    exact ((hmem.integrable hp).add (integrable_const (⨍ z in ball x (r / 2), u z ∂μ))).congr
      (.of_forall fun y ↦ by simp)
  obtain ⟨s, hsm, hsr, hs⟩ := exists_seq_strictMono_tendsto' hr
  have havg := tendsto_setAverage_ball hr huint hsm hsr hs
  -- Pass to the limit in the averages and in the constant.
  have hconst : Tendsto (fun k ↦ ENNReal.ofReal ((2 * r) ^ (finrank ℝ E + 1) /
      s k ^ finrank ℝ E) * N) atTop (𝓝 (ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r) * N)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr hN)
    have : 2 ^ (finrank ℝ E + 1) * r = (2 * r) ^ (finrank ℝ E + 1) / r ^ finrank ℝ E := by
      rw [eq_div_iff (by positivity)]
      ring
    rw [this]
    exact tendsto_const_nhds.div (hs.pow _) (by positivity)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ hum.sub aestronglyMeasurable_const) _
    (hum.sub aestronglyMeasurable_const)
    (.of_forall fun y ↦ tendsto_const_nhds.sub havg)).trans ?_
  exact (liminf_le_liminf (.of_forall fun k ↦ hbound (s k) (hsr k))).trans hconst.liminf_eq.le

/-- **The Poincaré–Wirtinger inequality on balls for weakly differentiable maps.** If `u` has a weak
derivative `Du` on an open set containing the ball `B = B(x, r)`, then for `1 ≤ p ≤ ∞` the `Lᵖ` norm
on `B` of the difference of `u` and its average over `B` is at most `2 ^ (n + 1) r ‖Du‖_{Lᵖ(B)}`,
where `n` is the dimension of the source. The constant does not depend on the normed space `F` of
values. -/
theorem HasWeakFDerivOn.eLpNorm_sub_setAverage_ball_le (h : HasWeakFDerivOn μ Ω u Du)
    (hB : ball x r ⊆ Ω) (hp : 1 ≤ p) :
    eLpNorm (fun y ↦ u y - ⨍ z in ball x r, u z ∂μ) p (μ.restrict (ball x r)) ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r) * eLpNorm Du p (μ.restrict (ball x r)) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have : Fact (μ (ball x r) < ∞) := ⟨measure_ball_lt_top⟩
  rcases eq_or_ne p ∞ with rfl | hp'
  swap
  · exact eLpNorm_sub_setAverage_ball_le_of_ne_top h hB hp hp' hr
  -- For `p = ∞`, let the exponent tend to infinity.
  refine le_of_tendsto_of_tendsto tendsto_eLpNorm_atTop
    (ENNReal.Tendsto.const_mul tendsto_eLpNorm_atTop (Or.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with q hq
  exact eLpNorm_sub_setAverage_ball_le_of_ne_top h hB (by exact_mod_cast hq) ENNReal.coe_ne_top hr

/-- **Mean oscillation on balls.** If `u` has a weak derivative `Du` on `Ω ⊇ B(x, r)`, then for
`1 ≤ p ≤ ∞` the mean oscillation of `u` on `B(x, r)` is at most
`2 ^ (n + 1) μ(B(0, 1)) ^ (-1/p) r ^ (1 - n/p) ‖Du‖_{Lᵖ(B(x, r))}`, where `n` is the dimension of
the source and `n/p = 0` for `p = ∞`. -/
theorem HasWeakFDerivOn.setLAverage_enorm_sub_setAverage_ball_le (h : HasWeakFDerivOn μ Ω u Du)
    (hB : ball x r ⊆ Ω) (hr : 0 < r) (hp : 1 ≤ p) :
    ⨍⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ₑ ∂μ ≤
      2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) ^ (-p.toReal⁻¹) *
        ENNReal.ofReal (r ^ (1 - finrank ℝ E / p.toReal)) *
          eLpNorm Du p (μ.restrict (ball x r)) := by
  have hum : AEStronglyMeasurable u (μ.restrict (ball x r)) :=
    h.locallyIntegrableOn.aestronglyMeasurable.mono_measure (Measure.restrict_mono hB le_rfl)
  have hDm : AEStronglyMeasurable Du (μ.restrict (ball x r)) :=
    h.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure (Measure.restrict_mono hB le_rfl)
  have h1 := h.eLpNorm_sub_setAverage_ball_le hB (p := 1) le_rfl
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ u y - ⨍ z in ball x r, u z ∂μ)
    (hum.sub aestronglyMeasurable_const)] at h1
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hDm
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, one_div_one, one_div] at h2
  set m := μ (ball x r) with hm
  have hm0 : m ≠ 0 := (measure_ball_pos μ x hr).ne'
  have hmt : m ≠ ∞ := measure_ball_lt_top.ne
  have hm1 : m ^ (-p.toReal⁻¹) = ENNReal.ofReal (r ^ (-(finrank ℝ E / p.toReal))) *
      μ (ball (0 : E) 1) ^ (-p.toReal⁻¹) := by
    rw [hm, Measure.addHaar_ball_of_pos μ x hr, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne, ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le, mul_neg, div_eq_mul_inv]
  have hexp : m ^ (1 - p.toReal⁻¹) / m = m ^ (-p.toReal⁻¹) := by
    rw [sub_eq_add_neg, add_comm, ENNReal.rpow_add _ _ hm0 hmt, ENNReal.rpow_one, mul_div_assoc,
      ENNReal.div_self hm0 hmt, mul_one]
  set N := eLpNorm Du p (μ.restrict (ball x r))
  rw [setLAverage_eq]
  calc (∫⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ₑ ∂μ) / m
      ≤ ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r) * (N * m ^ (1 - p.toReal⁻¹)) / m := by
        gcongr
        exact h1.trans (by gcongr)
    _ = ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r) * N * m ^ (-p.toReal⁻¹) := by
        rw [← mul_assoc, mul_div_assoc, hexp]
    _ = _ := by
        have hr1 : r ^ (1 - finrank ℝ E / p.toReal) = r * r ^ (-(finrank ℝ E / p.toReal)) := by
          rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
        rw [hm1, hr1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hr.le,
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- If `u` has a weak derivative on `Ω ⊇ B(x, r)` which is `L¹` on `B(x, r)`, then `u` is integrable
on `B(x, r)`, although the closed ball need not lie in `Ω`. -/
theorem HasWeakFDerivOn.integrableOn_ball (h : HasWeakFDerivOn μ Ω u Du) (hB : ball x r ⊆ Ω)
    (hDu : IntegrableOn Du (ball x r) μ) : IntegrableOn u (ball x r) μ := by
  have : Fact (μ (ball x r) < ∞) := ⟨measure_ball_lt_top⟩
  have hmem : MemLp (fun y ↦ u y - ⨍ z in ball x r, u z ∂μ) 1 (μ.restrict (ball x r)) :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 <|
      (h.eLpNorm_sub_setAverage_ball_le hB le_rfl).trans_lt <| ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).1
          (memLp_one_iff_integrable.2 hDu))
  exact ((memLp_one_iff_integrable.1 hmem).add (integrable_const (⨍ z in ball x r, u z ∂μ))).congr
    (.of_forall fun y ↦ by simp)

/-- The mollification at `x` is a weighted average of `u` over the ball `B` of radius `φ.rOut` about
`x`, with weight at most `K ^ n` times the uniform one. Hence it differs from the average of `u`
over `B` by at most `K ^ n` times the mean oscillation of `u` on `B`. -/
private theorem enorm_setAverage_sub_normed_convolution_le [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) {K : ℝ} (hK : φ.rOut ≤ K * φ.rIn)
    (hu : IntegrableOn u (ball x φ.rOut) μ) :
    ‖(⨍ z in ball x φ.rOut, u z ∂μ) - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ ≤
      ENNReal.ofReal (K ^ finrank ℝ E) *
        ⨍⁻ y in ball x φ.rOut, ‖u y - ⨍ z in ball x φ.rOut, u z ∂μ‖ₑ ∂μ := by
  have hr := φ.rOut_pos
  have hm0 : μ (ball x φ.rOut) ≠ 0 := (measure_ball_pos μ x hr).ne'
  have hmt : μ (ball x φ.rOut) ≠ ∞ := measure_ball_lt_top.ne
  set c := ⨍ z in ball x φ.rOut, u z ∂μ
  set b := K ^ finrank ℝ E / μ.real (ball x φ.rOut) with hb
  let w : E → ℝ := fun z ↦ φ.normed μ (x - z)
  have hw : Continuous w := φ.continuous_normed.comp (by fun_prop)
  have hwb (z : E) : ‖w z‖ ≤ b := by
    have hball : μ.real (ball x φ.rOut) = μ.real (closedBall (0 : E) φ.rOut) := by
      rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos μ x hr,
        Measure.addHaar_closedBall μ 0 hr.le]
    rw [Real.norm_of_nonneg (φ.nonneg_normed _), hb, hball]
    exact φ.normed_le_div_measure_closedBall_rOut μ K hK _
  have hw0 (z : E) (hz : z ∉ ball x φ.rOut) : w z = 0 := by
    refine notMem_support.1 fun hzs ↦ hz ?_
    replace hzs : x - z ∈ support (φ.normed μ) := hzs
    rw [φ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at hzs
    exact hzs
  have hw1 : ∫ z in ball x φ.rOut, w z ∂μ = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hw0,
      integral_sub_left_eq_self (φ.normed μ) μ x, φ.integral_normed]
  have hwi : IntegrableOn w (ball x φ.rOut) μ :=
    (hw.continuousOn.integrableOn_compact (isCompact_closedBall x φ.rOut)).mono_set
      ball_subset_closedBall
  have hconv : (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x - c = ∫ z in ball x φ.rOut, w z • (u z - c) ∂μ := by
    have hwu : Integrable (fun z ↦ w z • u z) (μ.restrict (ball x φ.rOut)) :=
      hu.bdd_smul b hw.aestronglyMeasurable (.of_forall hwb)
    simp_rw [smul_sub]
    rw [integral_sub hwu (hwi.smul_const c),
      integral_smul_const, hw1, one_smul, convolution_lsmul_swap,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hw0 z hz, zero_smul]]
  rw [eNorm_sub_rev, hconv, setLAverage_eq]
  calc ‖∫ z in ball x φ.rOut, w z • (u z - c) ∂μ‖ₑ
      ≤ ∫⁻ z in ball x φ.rOut, ‖w z • (u z - c)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z in ball x φ.rOut, ENNReal.ofReal b * ‖u z - c‖ₑ ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        rw [eNorm_smul]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hwb z)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hb, measureReal_def,
          ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hm0 hmt), ENNReal.ofReal_toReal hmt]
        simp only [div_eq_mul_inv]
        ring

/-- **Oscillation about the mollification.** Let `φ` be a smooth bump centred at `0` with outer
radius `ε = φ.rOut ≤ K φ.rIn`, and let `u` have a weak derivative `Du` on an open set containing the
ball `B = B(x, ε)`. For `1 ≤ p ≤ ∞` the mean over `B` of the distance from `u` to `(φ ⋆ u) x` is at
most `C ε ^ (1 - n/p) ‖Du‖_{Lᵖ(B)}`, with `C = (1 + K ^ n) 2 ^ (n + 1) μ(B(0, 1)) ^ (-1/p)`, where
`n` is the dimension of the source and `n/p = 0` for `p = ∞`. -/
theorem HasWeakFDerivOn.setLAverage_enorm_sub_normed_convolution_le
    (h : HasWeakFDerivOn μ Ω u Du) (φ : ContDiffBump (0 : E)) {K : ℝ} (hK : φ.rOut ≤ K * φ.rIn)
    (hB : ball x φ.rOut ⊆ Ω) (hp : 1 ≤ p) :
    ⨍⁻ y in ball x φ.rOut, ‖u y - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ ∂μ ≤
      ENNReal.ofReal (1 + K ^ finrank ℝ E) * 2 ^ (finrank ℝ E + 1) *
        μ (ball (0 : E) 1) ^ (-p.toReal⁻¹) *
          ENNReal.ofReal (φ.rOut ^ (1 - finrank ℝ E / p.toReal)) *
            eLpNorm Du p (μ.restrict (ball x φ.rOut)) := by
  have := h.completeSpace
  have hr := φ.rOut_pos
  have hK0 : 0 < K := pos_of_mul_pos_left (hr.trans_le hK) φ.rIn_pos.le
  have hm0 : μ (ball x φ.rOut) ≠ 0 := (measure_ball_pos μ x hr).ne'
  have : Fact (μ (ball x φ.rOut) < ∞) := ⟨measure_ball_lt_top⟩
  rcases eq_or_ne (eLpNorm Du p (μ.restrict (ball x φ.rOut))) ∞ with hN | hN
  · rw [hN, ENNReal.mul_top]
    · exact le_top
    · have h1 : μ (ball (0 : E) 1) ^ (-p.toReal⁻¹) ≠ 0 := by
        simp [ENNReal.rpow_eq_zero_iff, (measure_ball_pos μ (0 : E) one_pos).ne',
          (measure_ball_lt_top (μ := μ) (x := (0 : E)) (r := 1)).ne]
      have h2 : 0 < φ.rOut ^ (1 - finrank ℝ E / p.toReal) := by positivity
      have h3 : 0 < 1 + K ^ finrank ℝ E := by positivity
      simp [h1, h2.not_ge, h3.not_ge]
  have hui : IntegrableOn u (ball x φ.rOut) μ := h.integrableOn_ball hB <|
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 hN.lt_top).integrable hp
  set c := ⨍ z in ball x φ.rOut, u z ∂μ
  set M := ⨍⁻ y in ball x φ.rOut, ‖u y - c‖ₑ ∂μ
  -- The mollification at `x` is a weighted average of `u` over the ball, with weight at most
  -- `K ^ n` times the uniform one, so it is within `K ^ n` mean oscillations of the average.
  have hconv : ‖c - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ ≤ ENNReal.ofReal (K ^ finrank ℝ E) * M :=
    enorm_setAverage_sub_normed_convolution_le φ hK hui
  calc ⨍⁻ y in ball x φ.rOut, ‖u y - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ ∂μ
      ≤ ⨍⁻ y in ball x φ.rOut, (‖u y - c‖ₑ + ‖c - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ) ∂μ := by
        refine laverage_mono_ae (.of_forall fun y ↦ ?_)
        exact (congrArg _ (sub_add_sub_cancel _ _ _).symm).trans_le (eNorm_add_le _ _)
    _ = M + ‖c - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ := by
        rw [setLAverage_eq, lintegral_add_right _ measurable_const, ENNReal.add_div,
          ← setLAverage_eq, setLIntegral_const, mul_div_assoc, ENNReal.div_self hm0
          measure_ball_lt_top.ne, mul_one]
    _ ≤ ENNReal.ofReal (1 + K ^ finrank ℝ E) * M := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
        gcongr
    _ ≤ _ := by
        rw [mul_assoc, mul_assoc, mul_assoc]
        gcongr
        simpa only [mul_assoc] using h.setLAverage_enorm_sub_setAverage_ball_le hB hr hp

/-- **Vanishing mean oscillation at the critical exponent.** For `u ∈ W^{1,n}_loc(Ω; F)`, where `n`
is the dimension of the source, the mean oscillation of `u` about its mollifications tends to `0`
with the radius, uniformly for centres in a compact subset of `Ω` and for bumps with
`φ.rOut ≤ K φ.rIn`. No power of the radius appears in the bound; the decay comes from the absolute
continuity of the integral of `‖Du‖ⁿ`. -/
theorem MemW1pLoc.exists_pos_forall_setLAverage_enorm_sub_normed_convolution_le
    (hu : MemW1pLoc (finrank ℝ E) Ω u μ) {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) (K : ℝ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ S, ∀ φ : ContDiffBump (0 : E), φ.rOut ≤ r₀ → φ.rOut ≤ K * φ.rIn →
      ⨍⁻ y in ball x φ.rOut, ‖u y - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ ∂μ ≤ ε := by
  obtain ⟨Du, hDu, hLp⟩ := hu.exists_hasWeakFDerivOn
  obtain ⟨δ, hδ, hδΩ⟩ := hS.exists_cthickening_subset_open Ω.isOpen hSΩ
  have hball {x : E} (hx : x ∈ S) {φ : ContDiffBump (0 : E)} (hφ : φ.rOut ≤ δ) :
      ball x φ.rOut ⊆ Ω := (ball_subset_closedBall.trans (closedBall_subset_closedBall hφ)).trans
    ((closedBall_subset_cthickening hx δ).trans hδΩ)
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero the derivative vanishes.
    refine ⟨δ, hδ, fun x hx φ hφ hK ↦ ?_⟩
    have hD : Du = 0 := Subsingleton.elim _ _
    refine (hDu.setLAverage_enorm_sub_normed_convolution_le φ hK (hball hx hφ) le_rfl).trans ?_
    rw [hD]
    exact (mul_eq_zero_of_right _ (eLpNorm_zero (ε := E →L[ℝ] F))).trans_le zero_le
  have hn : (1 : ℝ≥0∞) ≤ finrank ℝ E := by exact_mod_cast finrank_pos
  set A : ℝ≥0∞ := ENNReal.ofReal (1 + K ^ finrank ℝ E) * 2 ^ (finrank ℝ E + 1) *
    μ (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ≥0∞).toReal⁻¹)
  have hA : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne)
  obtain ⟨r₁, hr₁, h⟩ := hLp.exists_pos_forall_eLpNorm_restrict_ball_le hn
    (ENNReal.natCast_ne_top _) Ω.isOpen hS hSΩ (ENNReal.div_pos hε.ne' hA)
  refine ⟨min δ r₁, lt_min hδ hr₁, fun x hx φ hφ hK ↦ ?_⟩
  calc ⨍⁻ y in ball x φ.rOut, ‖u y - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ ∂μ
      ≤ A * ENNReal.ofReal (φ.rOut ^ (1 - finrank ℝ E / (finrank ℝ E : ℝ≥0∞).toReal)) *
          eLpNorm Du (finrank ℝ E) (μ.restrict (ball x φ.rOut)) :=
        hDu.setLAverage_enorm_sub_normed_convolution_le φ hK
          (hball hx (hφ.trans (min_le_left _ _))) hn
    _ = A * eLpNorm Du (finrank ℝ E) (μ.restrict (ball x φ.rOut)) := by
        rw [ENNReal.toReal_natCast, div_self (Nat.cast_ne_zero.2 finrank_pos.ne'), sub_self,
          Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ A * (ε / A) := by
        gcongr
        exact h x hx _ (hφ.trans (min_le_right _ _))
    _ ≤ ε := ENNReal.mul_div_le

end TauCeti
