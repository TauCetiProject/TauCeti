/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Series of simple poles

Let `c k` and `p k` be complex numbers with `‖p k‖ → ∞` along the cofinite filter, and consider
`f a = ∑' k, c k / (a + p k)`, where a term with a vanishing denominator is `0`. The series
converges for every `a` exactly when `∑ c k / p k` converges (otherwise `f` is the junk value
`0`); `f` is analytic at every point that is a pole `−p k` only of terms with `c k = 0`; and if
`∑ c k / p k` converges, then at a pole `−p k₀` that no other term shares,
`(a + p k₀) f a → c k₀`, so that `f` has a simple pole there when `c k₀ ≠ 0`.

## Main results

* `TauCeti.summable_div_add_iff`: the series converges for some, equivalently every, `a` exactly
  when `∑ c k / p k` converges.
* `TauCeti.analyticAt_tsum_div_add`: its sum is analytic away from the poles.
* `TauCeti.tendsto_mul_tsum_div_add`: the residue `c k₀` at an unshared pole `−p k₀`.
-/

public section

open Filter Topology

namespace TauCeti

variable {ι : Type*} {c p : ι → ℂ}

/-- If `‖p k‖ → ∞`, then eventually `‖a + p k‖ ≥ (1 + ‖p k‖) / 3`. -/
private theorem eventually_le_norm_add (hp : Tendsto (fun k ↦ ‖p k‖) cofinite atTop) (a : ℂ) :
    ∀ᶠ k in cofinite, (1 + ‖p k‖) / 3 ≤ ‖a + p k‖ := by
  filter_upwards [hp.eventually_ge_atTop (3 * ‖a‖ + 2)] with k hk
  have h := norm_sub_le (a + p k) a
  rw [add_sub_cancel_left] at h
  linarith [norm_nonneg a]

/-- If `∑ c k / p k` converges and `‖p k‖ → ∞`, then so does `∑ ‖c k‖ / (1 + ‖p k‖)`. -/
private theorem summable_norm_div_one_add (hc : Summable fun k ↦ c k / p k)
    (hp : Tendsto (fun k ↦ ‖p k‖) cofinite atTop) :
    Summable fun k ↦ ‖c k‖ / (1 + ‖p k‖) := by
  refine hc.norm.of_norm_bounded_eventually ?_
  filter_upwards [hp.eventually_gt_atTop 0] with k hk
  rw [norm_div, norm_div, norm_norm, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖p k‖)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hk (by linarith)

/-- If the poles `−p k` tend to infinity, the series `∑ c k / (a + p k)` converges exactly when
`∑ c k / p k` does, for every `a`; a term with a vanishing denominator is `0`. -/
theorem summable_div_add_iff (hp : Tendsto (fun k ↦ ‖p k‖) cofinite atTop) (a : ℂ) :
    (Summable fun k ↦ c k / (a + p k)) ↔ Summable fun k ↦ c k / p k := by
  refine ⟨fun hc ↦ (hc.norm.mul_left 2).of_norm_bounded_eventually ?_, fun hc ↦
    ((summable_norm_div_one_add hc hp).mul_left 3).of_norm_bounded_eventually ?_⟩
  · filter_upwards [hp.eventually_ge_atTop (2 * ‖a‖ + 1)] with k hk
    have h := norm_add_le a (p k)
    have h' := norm_sub_le (a + p k) a
    rw [add_sub_cancel_left] at h'
    rw [norm_div, norm_div, mul_div_assoc', div_le_div_iff₀ (by linarith [norm_nonneg a])
      (by linarith [norm_nonneg a])]
    nlinarith [norm_nonneg (c k), norm_nonneg a]
  · filter_upwards [eventually_le_norm_add hp a] with k hk
    rw [norm_div, mul_div_assoc', div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hk)
      (by positivity)]
    nlinarith [norm_nonneg (c k)]

/-- If `‖p k‖ → ∞` and `a₀` is a pole only of terms with `c k = 0`, then the distances from `a₀`
to the poles that carry a nonzero coefficient are bounded below by `θ (1 + ‖p k‖)` for some
`θ > 0`. -/
private theorem exists_pos_mul_le_norm_add (hp : Tendsto (fun k ↦ ‖p k‖) cofinite atTop)
    {a₀ : ℂ} (h : ∀ k, a₀ + p k = 0 → c k = 0) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ k, c k ≠ 0 → θ * (1 + ‖p k‖) ≤ ‖a₀ + p k‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun k ↦ isEmptyElim k⟩
  -- `δ` bounds below the distances from `a₀` to the poles that carry a nonzero coefficient
  let g : ι → ℝ := fun k ↦ ‖a₀ + p k‖ + if c k = 0 then 1 else 0
  have hg : Tendsto g cofinite atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_atTop_add_const_right _ (-‖a₀‖) hp)
    have h₁ := norm_sub_le (a₀ + p k) a₀
    rw [add_sub_cancel_left] at h₁
    have h₂ : (0 : ℝ) ≤ if c k = 0 then 1 else 0 := by split_ifs <;> norm_num
    linarith
  obtain ⟨k₀, hk₀⟩ := hg.exists_forall_le
  have hδ : 0 < g k₀ := by
    by_cases h0 : c k₀ = 0
    · simp only [g, h0, ite_true]
      positivity
    · simpa only [g, h0, ite_false, add_zero, norm_pos_iff] using fun h' ↦ h0 (h k₀ h')
  -- for large `‖p k‖` the bound `(1 + ‖p k‖) / 2` takes over
  refine ⟨min (1 / 2) (g k₀ / (2 * ‖a₀‖ + 2)), by positivity, fun k hk ↦ ?_⟩
  have h₁ : g k₀ ≤ ‖a₀ + p k‖ := by simpa only [g, hk, ite_false, add_zero] using hk₀ k
  have h₂ := norm_sub_le (a₀ + p k) a₀
  rw [add_sub_cancel_left] at h₂
  rcases le_or_gt (2 * ‖a₀‖ + 1) ‖p k‖ with hpk | hpk
  · nlinarith [min_le_left (1 / 2) (g k₀ / (2 * ‖a₀‖ + 2)), norm_nonneg (p k)]
  · have h₃ := min_le_right (1 / 2) (g k₀ / (2 * ‖a₀‖ + 2))
    have h₄ : g k₀ / (2 * ‖a₀‖ + 2) * (1 + ‖p k‖) ≤ g k₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [norm_nonneg (p k)]

/-- A series `∑ c k / (a + p k)` with poles `−p k` tending to infinity and with `∑ c k / p k`
convergent is analytic in `a` at every point `a₀` that is a pole only of terms with `c k = 0`.
If `∑ c k / p k` diverges, so does the series for every `a`, and its sum is the junk value `0`. -/
theorem analyticAt_tsum_div_add (hp : Tendsto (fun k ↦ ‖p k‖) cofinite atTop) {a₀ : ℂ}
    (h : ∀ k, a₀ + p k = 0 → c k = 0) :
    AnalyticAt ℂ (fun a ↦ ∑' k, c k / (a + p k)) a₀ := by
  by_cases hc : Summable fun k ↦ c k / p k
  swap
  · simp only [tsum_eq_zero_of_not_summable (mt (summable_div_add_iff hp _).1 hc)]
    exact analyticAt_const
  obtain ⟨θ, hθ, hθle⟩ := exists_pos_mul_le_norm_add hp h
  have hdist : ∀ k, c k ≠ 0 → ∀ a ∈ Metric.ball a₀ (θ / 2),
      θ / 2 * (1 + ‖p k‖) ≤ ‖a + p k‖ := by
    intro k hk a ha
    have h₂ : ‖a₀ + p k‖ ≤ ‖a + p k‖ + ‖a - a₀‖ := by
      calc ‖a₀ + p k‖ = ‖(a + p k) - (a - a₀)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [Metric.mem_ball, dist_eq_norm] at ha
    nlinarith [hθle k hk, norm_nonneg (p k)]
  refine DifferentiableOn.analyticAt (s := Metric.ball a₀ (θ / 2)) ?_
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
  refine Complex.differentiableOn_tsum_of_summable_norm
    ((summable_norm_div_one_add hc hp).mul_left (2 / θ)) (fun k ↦ ?_) Metric.isOpen_ball
    (fun k a ha ↦ ?_)
  · by_cases hk : c k = 0
    · simp only [hk, zero_div]
      exact differentiableOn_const 0
    · refine (differentiableOn_const _).div (differentiableOn_id.add_const _) fun a ha ↦ ?_
      exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hdist k hk a ha))
  · by_cases hk : c k = 0
    · simp [hk]
    · calc ‖c k / (a + p k)‖ ≤ ‖c k‖ / (θ / 2 * (1 + ‖p k‖)) := by
            rw [norm_div]
            exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hdist k hk a ha)
        _ = 2 / θ * (‖c k‖ / (1 + ‖p k‖)) := by
            field_simp

/-- **Residue at a simple pole.** If the series `f a = ∑ c k / (a + p k)` has poles `−p k`
tending to infinity, `∑ c k / p k` converges, and no other term has its pole at `−p k₀`, then
`(a + p k₀) f a → c k₀` as `a → −p k₀`, `a ≠ −p k₀`. -/
theorem tendsto_mul_tsum_div_add (hc : Summable fun k ↦ c k / p k)
    (hp : Tendsto (fun k ↦ ‖p k‖) cofinite atTop) {k₀ : ι} (hk₀ : ∀ k, p k = p k₀ → k = k₀) :
    Tendsto (fun a ↦ (a + p k₀) * ∑' k, c k / (a + p k)) (𝓝[≠] (-p k₀)) (𝓝 (c k₀)) := by
  classical
  -- split off the term `k₀`; the rest is analytic at `−p k₀`
  let c' : ι → ℂ := fun k ↦ if k = k₀ then 0 else c k
  have hsplit (a : ℂ) :
      ∑' k, c k / (a + p k) = c k₀ / (a + p k₀) + ∑' k, c' k / (a + p k) := by
    rw [((summable_div_add_iff hp a).2 hc).tsum_eq_add_tsum_ite k₀]
    congr 2 with k
    by_cases hk : k = k₀ <;> simp [c', hk]
  have hcont := (analyticAt_tsum_div_add (c := c') hp (a₀ := -p k₀) fun k hk ↦ by
    simp [c', hk₀ k (by linear_combination hk)]).continuousAt
  have h0 : Tendsto (fun a ↦ c k₀ + (a + p k₀) * ∑' k, c' k / (a + p k))
      (𝓝[≠] (-p k₀)) (𝓝 (c k₀)) := by
    have hlin : ContinuousAt (fun a : ℂ ↦ a + p k₀) (-p k₀) := by fun_prop
    simpa using ((hlin.mul hcont).tendsto.const_add (c k₀)).mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a + p k₀ ≠ 0 := fun h' ↦
    Set.mem_compl_singleton_iff.1 ha (by linear_combination h')
  rw [hsplit, mul_add, mul_div_cancel₀ _ ha']

end TauCeti
