/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Integrable
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Convergence in the BMO seminorm

Let `μ` be a measure on a pseudometric space `X` for which all balls have finite measure, and let
`F` be a Banach space. A sequence `f n : X → F` that is Cauchy for the BMO seminorm need not
converge in any sense itself, since the seminorm ignores constants. This file shows that it has a
limit in the BMO seminorm:

* `TauCeti.bmoSeminorm_le_liminf`: the BMO seminorm is lower semicontinuous under convergence in
  `L¹` of every ball.
* `TauCeti.exists_tendsto_bmoSeminorm_sub_of_cauchy`: **BMO is complete**.

For the last one, fix a ball `s` of positive measure. For a ball `t ⊇ s` the norm of `f - f_s` in
`L¹(t)` is at most a constant times `‖f‖_{BMO}`, so the functions `f n - (f n)_s` form a Cauchy
sequence in `L¹(t)` for every such `t`. They converge in all these spaces to one function `g`, which
is found by completeness of a single weighted space `L¹(∑ k, w k • μ.restrict (t k))`, for balls
`t k` exhausting `X` and small weights `w k > 0`. By lower semicontinuity
`‖f n - g‖_{BMO} ≤ liminf_m ‖f n - f m‖_{BMO}`, which tends to `0`.

These statements are about functions; the normed spaces BMO and VMO are constructed from them in
`TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Space`.

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 250, Springer,
  2014, Section 3.1.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

variable {X F ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X}

/-- **The BMO seminorm is lower semicontinuous** under convergence in `L¹` of every ball: if the
integrals of `‖g - f i‖` over each ball tend to `0`, then
`‖g‖_{BMO} ≤ liminf_i ‖f i‖_{BMO}`. On each ball, the `f i` need only be eventually integrable,
and `g` only almost everywhere strongly measurable. -/
theorem bmoSeminorm_le_liminf {l : Filter ι} {f : ι → X → F} {g : X → F}
    (hf : ∀ c r, ∀ᶠ i in l, IntegrableOn (f i) (ball c r) μ)
    (hg : ∀ c r, AEStronglyMeasurable g (μ.restrict (ball c r)))
    (h : ∀ c r, Tendsto (fun i => ∫⁻ y in ball c r, ‖g y - f i y‖ₑ ∂μ) l (𝓝 0)) :
    bmoSeminorm g μ ≤ l.liminf fun i => bmoSeminorm (f i) μ := by
  refine bmoSeminorm_le fun c r => ?_
  rcases eq_or_ne (μ (ball c r)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  -- The mean deviations of `g` from `f i` on the ball tend to `0`.
  have hlim : Tendsto (fun i => 2 * ⨍⁻ y in ball c r, ‖g y - f i y‖ₑ ∂μ) l (𝓝 0) := by
    simp_rw [setLAverage_eq]
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.div_const (h c r) (Or.inr h0))
      (Or.inr ENNReal.ofNat_ne_top)
  rw [← ENNReal.liminf_add_of_right_tendsto_zero hlim]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hf c r, (h c r).eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hfi hgf
  refine le_trans ?_
    (add_le_add (setLAverage_enorm_sub_setAverage_le_bmoSeminorm (f i) μ c r) le_rfl)
  by_cases hF : CompleteSpace F
  · -- `g` is integrable on the ball, as the sum of `g - f i` and `f i`.
    have hgi : IntegrableOn g (ball c r) μ := by
      simpa using (show IntegrableOn (g - f i) (ball c r) μ from ⟨(hg c r).sub hfi.1, hgf⟩).add hfi
    exact setLAverage_enorm_sub_setAverage_le_add_two_mul hfi hgi
  -- Without completeness all averages vanish, and the triangle inequality suffices.
  simp only [average_of_not_completeSpace hF, sub_zero]
  calc ⨍⁻ y in ball c r, ‖g y‖ₑ ∂μ ≤ ⨍⁻ y in ball c r, (‖f i y‖ₑ + ‖g y - f i y‖ₑ) ∂μ :=
        setLAverage_mono_ae _ (.of_forall fun y => by
          simpa using eNorm_add_le (f i y) (g y - f i y))
    _ = ⨍⁻ y in ball c r, ‖f i y‖ₑ ∂μ + ⨍⁻ y in ball c r, ‖g y - f i y‖ₑ ∂μ := by
        simp only [setLAverage_eq, lintegral_add_left' hfi.1.eNorm, ENNReal.add_div]
    _ ≤ _ := add_le_add le_rfl (by rw [two_mul]; exact le_add_self)

/-- On a ball `t` of finite measure containing a ball `s` of positive measure, the `L¹` norm of
`f - f_s` is bounded by the BMO seminorm of `f`. -/
private theorem setLIntegral_enorm_sub_setAverage_le (f : X → F) {c c' : X}
    {r r' : ℝ} (hs : μ (ball c r) ≠ 0) (hst : ball c r ⊆ ball c' r') (ht : μ (ball c' r') ≠ ∞) :
    ∫⁻ y in ball c' r', ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ ≤
      μ (ball c' r') * (1 + μ (ball c' r') / μ (ball c r)) * bmoSeminorm f μ := by
  rw [← measure_mul_setLAverage _ ht, mul_assoc]
  gcongr
  refine (setLAverage_enorm_sub_setAverage_le_of_subset hst ?_).trans
    (mul_le_mul_right (setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c' r') _)
  exact (ENNReal.div_mul_cancel hs (ne_top_of_le_ne_top ht (measure_mono hst))).ge

/-- **The weighted measure.** Let the ball `s = B(x₀, m)` have positive measure. There is a measure
`ν ≪ μ` for which the norm of `u - u_s` in `L¹(ν)` is at most the BMO seminorm of `u`, and for which
convergence in `L¹(ν)` implies convergence in `L¹(μ)` on every ball. -/
private theorem exists_measure_lintegral_enorm_sub_setAverage_le
    (hμ : ∀ (c : X) (r : ℝ), μ (ball c r) ≠ ∞) {x₀ : X} {m : ℕ} (hm : μ (ball x₀ m) ≠ 0) :
    ∃ ν : Measure X, ν ≪ μ ∧
      (∀ u : X → F, ∫⁻ y, ‖u y - ⨍ z in ball x₀ m, u z ∂μ‖ₑ ∂ν ≤ bmoSeminorm u μ) ∧
      ∀ c r, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : X → ℝ≥0∞, ∫⁻ y in ball c r, u y ∂μ ≤ C * ∫⁻ y, u y ∂ν := by
  -- Balls `t k` exhausting `X`, with the constants `K k` of the previous lemma.
  set t : ℕ → Set X := fun k => ball x₀ (m + k : ℕ)
  have hst (k : ℕ) : ball x₀ (m : ℝ) ⊆ t k := ball_subset_ball (by simp)
  set K : ℕ → ℝ≥0∞ := fun k => μ (t k) * (1 + μ (t k) / μ (ball x₀ m))
  have hK (k : ℕ) : K k ≠ ∞ := ENNReal.mul_ne_top (hμ _ _)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.div_ne_top (hμ _ _) hm⟩)
  -- Weights `w k > 0` with `∑ k, w k * K k ≤ 1`.
  obtain ⟨ε, hε, hεsum⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  set w : ℕ → ℝ≥0∞ := fun k => ε k / K k
  have hw (k : ℕ) : w k ≠ 0 := ENNReal.div_ne_zero.2 ⟨by simpa using (hε k).ne', hK k⟩
  have hν (u : X → ℝ≥0∞) : ∫⁻ y, u y ∂(Measure.sum fun k => w k • μ.restrict (t k)) =
      ∑' k, w k * ∫⁻ y in t k, u y ∂μ := by
    simp [lintegral_sum_measure, lintegral_smul_measure]
  refine ⟨Measure.sum fun k => w k • μ.restrict (t k), Measure.absolutelyContinuous_sum_left
    fun k => (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _,
    fun u => ?_, fun c r => ?_⟩
  · rw [hν]
    calc ∑' k, w k * ∫⁻ y in t k, ‖u y - ⨍ z in ball x₀ m, u z ∂μ‖ₑ ∂μ
        ≤ ∑' k, ε k * bmoSeminorm u μ := tsum_le_tsum fun k => by
          refine (mul_le_mul_right
            (setLIntegral_enorm_sub_setAverage_le u hm (hst k) (hμ _ _)) _).trans ?_
          rw [← mul_assoc]
          gcongr
          exact ENNReal.mul_le_of_le_div le_rfl
      _ ≤ 1 * bmoSeminorm u μ := by rw [ENNReal.tsum_mul_right]; gcongr
      _ = bmoSeminorm u μ := one_mul _
  · obtain ⟨k, hk⟩ := exists_nat_ge (r + dist c x₀)
    have hsub : ball c r ⊆ t k := ball_subset_ball' (hk.trans (by simp))
    have hwk : w k ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top
      (mul_ne_zero (fun h0 => hm (measure_mono_null (hst k) h0)) (by simp))
    refine ⟨(w k)⁻¹, ENNReal.inv_ne_top.2 (hw k), fun u => ?_⟩
    calc ∫⁻ y in ball c r, u y ∂μ ≤ ∫⁻ y in t k, u y ∂μ := lintegral_mono_set hsub
      _ = (w k)⁻¹ * (w k * ∫⁻ y in t k, u y ∂μ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (hw k) hwk, one_mul]
      _ ≤ (w k)⁻¹ * ∑' k, w k * ∫⁻ y in t k, u y ∂μ := by
        gcongr
        exact le_tsum (fun k => w k * ∫⁻ y in t k, u y ∂μ) k
      _ = _ := by rw [hν]

/-- **Normalized functions converge.** Let `s = B(x₀, m)` have positive measure. If the functions
`f n` are Cauchy in the BMO seminorm, then `f n - (f n)_s` converge in `L¹` of every ball to one
function. -/
private theorem exists_tendsto_setLIntegral_sub_setAverage [CompleteSpace F]
    (hμ : ∀ (c : X) (r : ℝ), μ (ball c r) ≠ ∞) {f : ℕ → X → F}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hfin : ∀ n, bmoSeminorm (f n) μ ≠ ∞)
    (hc : Tendsto (fun p : ℕ × ℕ => bmoSeminorm (f p.1 - f p.2) μ) atTop (𝓝 0))
    {x₀ : X} {m : ℕ} (hm : μ (ball x₀ m) ≠ 0) :
    ∃ g : X → F, StronglyMeasurable g ∧ (∀ c r, IntegrableOn g (ball c r) μ) ∧ ∀ c r,
      Tendsto (fun n => ∫⁻ y in ball c r, ‖f n y - (⨍ z in ball x₀ m, f n z ∂μ) - g y‖ₑ ∂μ)
        atTop (𝓝 0) := by
  have hint (n : ℕ) (c : X) (r : ℝ) : IntegrableOn (f n) (ball c r) μ :=
    (hf n).restrict.integrableOn_ball_of_bmoSeminorm_ne_top (hfin n) (hμ c r)
  obtain ⟨ν, hνμ, hνle, hball⟩ :=
    exists_measure_lintegral_enorm_sub_setAverage_le (F := F) hμ hm
  -- The normalized functions are a Cauchy sequence in `L¹(ν)`.
  set h : ℕ → X → F := fun n y => f n y - ⨍ z in ball x₀ m, f n z ∂μ
  have hhm (n : ℕ) : AEStronglyMeasurable (h n) ν :=
    ((hf n).sub aestronglyMeasurable_const).mono_ac hνμ
  have hh (n : ℕ) : MemLp (h n) 1 ν := by
    rw [memLp_one_iff_integrable]
    exact ⟨hhm n, (hνle (f n)).trans_lt (hfin n).lt_top⟩
  have hhsub (n n' : ℕ) : eLpNorm (h n - h n') 1 ν ≤ bmoSeminorm (f n - f n') μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hhm n).sub (hhm n'))]
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (hνle (f n - f n'))
    simp only [Pi.sub_apply, h, setAverage_fun_sub (hint n _ _) (hint n' _ _)]
    congr 1
    abel
  have hcauchy : CauchySeq fun n => (hh n).toLp := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
        fun p => hhsub p.1 p.2)
    simpa only [dist_edist, Lp.edist_toLp_toLp, Function.comp_def, ENNReal.toReal_zero] using this
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hgν : Integrable g ν := L1.integrable_coeFn g
  have hlim : Tendsto (fun n => ∫⁻ y, ‖h n y - g y‖ₑ ∂ν) atTop (𝓝 0) := by
    rw [← Lp.toLp_coeFn g (Lp.memLp g), Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at hg
    simpa only [eLpNorm_one_eq_lintegral_eNorm ((hhm _).sub hgν.aestronglyMeasurable),
      Pi.sub_apply] using hg
  refine ⟨g, Lp.stronglyMeasurable g, fun c r => ?_, fun c r => ?_⟩
  · obtain ⟨C, hC, hCle⟩ := hball c r
    exact ⟨(Lp.stronglyMeasurable g).aestronglyMeasurable,
      (hCle _).trans_lt (ENNReal.mul_lt_top hC.lt_top hgν.hasFiniteIntegral)⟩
  · obtain ⟨C, hC, hCle⟩ := hball c r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hC)) (fun _ => zero_le)
      fun n => hCle _

/-- **BMO is complete.** If all balls have finite measure, a sequence of a.e. strongly measurable
functions with finite BMO seminorms that is Cauchy in the BMO seminorm converges in the BMO seminorm
to a strongly measurable function that is integrable on every ball and has finite BMO seminorm. -/
theorem exists_tendsto_bmoSeminorm_sub_of_cauchy [CompleteSpace F]
    (hμ : ∀ (c : X) (r : ℝ), μ (ball c r) ≠ ∞) {f : ℕ → X → F}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hfin : ∀ n, bmoSeminorm (f n) μ ≠ ∞)
    (hc : Tendsto (fun p : ℕ × ℕ => bmoSeminorm (f p.1 - f p.2) μ) atTop (𝓝 0)) :
    ∃ g : X → F, StronglyMeasurable g ∧ (∀ c r, IntegrableOn g (ball c r) μ) ∧
      bmoSeminorm g μ ≠ ∞ ∧ Tendsto (fun n => bmoSeminorm (f n - g) μ) atTop (𝓝 0) := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · have h0 (u : X → F) : bmoSeminorm u (0 : Measure X) = 0 := by
      rw [bmoSeminorm_congr_ae (g := 0) (by simp [Filter.EventuallyEq]), bmoSeminorm_zero]
    exact ⟨0, stronglyMeasurable_zero, fun _ _ => integrableOn_zero, by simp [h0], by simp [h0]⟩
  -- Some ball `B(x₀, m)` has positive measure.
  obtain ⟨x₀⟩ : Nonempty X := by
    by_contra! h
    exact hμ0 μ.eq_zero_of_isEmpty
  obtain ⟨m, hm⟩ : ∃ m : ℕ, μ (ball x₀ m) ≠ 0 := by
    by_contra! h
    exact hμ0 (Measure.measure_univ_eq_zero.1
      (by rw [← iUnion_ball_nat x₀]; exact measure_iUnion_null h))
  obtain ⟨g, hgm, hgi, hg⟩ := exists_tendsto_setLIntegral_sub_setAverage hμ hf hfin hc hm
  have hint (n : ℕ) (c : X) (r : ℝ) : IntegrableOn (f n) (ball c r) μ :=
    (hf n).restrict.integrableOn_ball_of_bmoSeminorm_ne_top (hfin n) (hμ c r)
  -- By lower semicontinuity, `‖f n - g‖` is at most `liminf_k ‖f n - f k‖`.
  have hle (n : ℕ) : bmoSeminorm (f n - g) μ ≤
      atTop.liminf fun k => bmoSeminorm (f n - f k) μ := by
    have hshift (k : ℕ) : bmoSeminorm (f n - f k) μ =
        bmoSeminorm (fun y => (f n - f k) y + ⨍ z in ball x₀ m, f k z ∂μ) μ :=
      (bmoSeminorm_add_const ((hf n).sub (hf k)) _).symm
    simp_rw [hshift]
    refine bmoSeminorm_le_liminf (fun c r => Eventually.of_forall fun k => ?_)
      (fun c r => ((hint n c r).sub (hgi c r)).1) fun c r => ?_
    · exact ((hint n c r).sub (hint k c r)).add (integrableOn_const (hμ c r))
    · refine (hg c r).congr fun k => lintegral_congr fun y => ?_
      simp only [Pi.sub_apply]
      congr 1
      abel
  have hlim : Tendsto (fun n => bmoSeminorm (f n - g) μ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨⟨N, N'⟩, hN⟩ := ENNReal.tendsto_atTop_zero.1 hc ε hε
    refine ⟨N, fun n hn => (hle n).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)⟩
    obtain ⟨k, hk, hk'⟩ := (hb.and (eventually_ge_atTop N')).exists
    exact hk.trans (hN (n, k) ⟨hn, hk'⟩)
  refine ⟨g, hgm, hgi, ?_, hlim⟩
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const ENNReal.zero_lt_top).exists
  have hsub := bmoSeminorm_sub_le (hf n) ((hf n).sub hgm.aestronglyMeasurable)
  rw [sub_sub_cancel] at hsub
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin n, hn.ne⟩) hsub

end TauCeti
