/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous and differentiable majorants of a modulus

Averaging a monotone modulus over `[r, 2r]` gives a continuous majorant. Integrating that
majorant gives a differentiable bound on the first-order error. In finite coordinates, adding
squares makes the bound strict away from the origin without changing the derivative there.

The averaging argument follows L. C. Evans, *Partial Differential Equations*, 2nd ed., §10.1.2,
Lemma (touching by a differentiable test function).
-/

public section

namespace TauCeti

open Filter Set MeasureTheory
open scoped Topology

/-- Integrals over `[r, 2r]` of a function vanishing on `(-∞, 0]` vanish for `r ≤ 0`. -/
private theorem intervalIntegral_two_mul_eq_zero {f : ℝ → ℝ} (hf : ∀ t ≤ 0, f t = 0) {r : ℝ}
    (hr : r ≤ 0) : ∫ s in r..2 * r, f s = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ hf s ?_]
  · simp
  rcases Set.mem_uIcc.1 hs with h | h <;> linarith [h.1, h.2]

/-- On `[0, ∞)`, a monotone modulus tending to zero at zero lies below a continuous majorant.
The majorant vanishes on `(-∞, 0]` and equals the average `r⁻¹ ∫_r^{2r} ρ` for `r > 0`. -/
theorem exists_continuous_majorant_of_monotone {ρ : ℝ → ℝ} (hρ : Monotone ρ)
    (hρt : Tendsto ρ (𝓝 0) (𝓝 0)) :
    ∃ ρ₁ : ℝ → ℝ, Continuous ρ₁ ∧ (∀ t ≤ 0, ρ₁ t = 0) ∧ ∀ t, 0 ≤ t → ρ t ≤ ρ₁ t := by
  let η (t : ℝ) := max (ρ t) 0
  have hη : Monotone η := hρ.max monotone_const
  have hη₀ (t : ℝ) (ht : t ≤ 0) : η t = 0 :=
    max_eq_right ((hρ ht).trans_eq (eq_of_tendsto_nhds hρt))
  have hηt : Tendsto η (𝓝 0) (𝓝 0) := by
    simpa only [max_self] using hρt.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hint : ∀ a b, IntervalIntegrable η volume a b := fun _ _ ↦ hη.intervalIntegrable
  have hηnn (t : ℝ) : 0 ≤ η t := le_max_right _ _
  set ρ₁ : ℝ → ℝ := fun r ↦ (∫ s in r..2 * r, η s) / r with hρ₁
  have hρ₁0 : ∀ r ≤ 0, ρ₁ r = 0 := fun r hr ↦ by
    simp only [hρ₁, intervalIntegral_two_mul_eq_zero hη₀ hr, zero_div]
  have hle : ∀ r, 0 < r → η r ≤ ρ₁ r ∧ ρ₁ r ≤ η (2 * r) := by
    intro r hr
    have h₁ := intervalIntegral.integral_mono_on (by linarith : r ≤ 2 * r)
      intervalIntegrable_const (hint r (2 * r)) fun s hs ↦ hη hs.1
    have h₂ := intervalIntegral.integral_mono_on (by linarith : r ≤ 2 * r)
      (hint r (2 * r)) intervalIntegrable_const fun s hs ↦ hη hs.2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
    exact ⟨(le_div_iff₀ hr).2 (by linarith), (div_le_iff₀ hr).2 (by linarith)⟩
  refine ⟨ρ₁, continuous_iff_continuousAt.2 fun r ↦ ?_, hρ₁0, fun s hs ↦ ?_⟩
  · rcases ne_or_eq r 0 with hr | rfl
    · have hA : Continuous fun r ↦ ∫ s in r..2 * r, η s := by
        have hP := intervalIntegral.continuous_primitive hint 0
        exact ((hP.comp (continuous_const.mul continuous_id)).sub hP).congr fun r ↦
          intervalIntegral.integral_interval_sub_left (hint 0 _) (hint 0 _)
      exact hA.continuousAt.div continuousAt_id hr
    · rw [ContinuousAt, hρ₁0 0 le_rfl]
      refine squeeze_zero (g := fun r ↦ η (2 * |r|)) (fun r ↦ ?_) (fun r ↦ ?_) ?_
      · rcases le_or_gt r 0 with hr | hr
        · exact (hρ₁0 r hr).symm.le
        · exact (hηnn r).trans (hle r hr).1
      · rcases le_or_gt r 0 with hr | hr
        · rw [hρ₁0 r hr]
          exact hηnn _
        · rw [abs_of_pos hr]
          exact (hle r hr).2
      · have h2 : Tendsto (fun r : ℝ ↦ 2 * |r|) (𝓝 0) (𝓝 0) :=
          (continuous_const.mul continuous_abs).tendsto' 0 0 (by simp)
        exact hηt.comp h2
  · refine (show ρ s ≤ η s from le_max_left _ _).trans ?_
    rcases hs.lt_or_eq with hs | rfl
    · exact (hle s hs).1
    · rw [hη₀ 0 le_rfl, hρ₁0 0 le_rfl]

/-- A monotone `ρ : ℝ → ℝ` that tends to `0` at `0` has a nonnegative
`C¹` majorant `σ` of `r ↦ r * ρ r` on `[0, ∞)` with `σ 0 = 0`. -/
theorem exists_contDiff_majorant_mul_of_monotone {ρ : ℝ → ℝ} (hρ : Monotone ρ)
    (hρt : Tendsto ρ (𝓝 0) (𝓝 0)) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ 1 σ ∧ σ 0 = 0 ∧ (∀ t, 0 ≤ σ t) ∧ ∀ r, 0 ≤ r → r * ρ r ≤ σ r := by
  have hρnn : ∀ t, 0 ≤ t → 0 ≤ ρ t := fun t ht ↦ (eq_of_tendsto_nhds hρt).symm.le.trans (hρ ht)
  obtain ⟨ρ₁, hρ₁c, hρ₁0, hρρ₁⟩ := exists_continuous_majorant_of_monotone hρ hρt
  -- The second average `σ r = ∫_r^{2r} ρ₁ = B (2r) - B r`, with `B` a `C¹` primitive of `ρ₁`.
  set B : ℝ → ℝ := fun r ↦ ∫ s in 0..r, ρ₁ s
  have hBd : ∀ r, HasDerivAt B (ρ₁ r) r := fun r ↦ (hρ₁c.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hBc : ContDiff ℝ 1 B := by
    rw [contDiff_one_iff_deriv, show deriv B = ρ₁ from funext fun r ↦ (hBd r).deriv]
    exact ⟨fun r ↦ (hBd r).differentiableAt, hρ₁c⟩
  have hσ : ∀ r, B (2 * r) - B r = ∫ s in r..2 * r, ρ₁ s := fun r ↦
    intervalIntegral.integral_interval_sub_left (hρ₁c.intervalIntegrable _ _)
      (hρ₁c.intervalIntegrable _ _)
  have hσle : ∀ r, 0 ≤ r → r * ρ r ≤ B (2 * r) - B r := by
    intro r hr
    have h := intervalIntegral.integral_mono_on (by linarith : r ≤ 2 * r)
      intervalIntegrable_const (hρ₁c.intervalIntegrable (μ := volume) r (2 * r))
      fun s hs ↦ (hρ hs.1).trans (hρρ₁ s (hr.trans hs.1))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    rw [hσ]
    linarith
  refine ⟨fun r ↦ B (2 * r) - B r, (hBc.comp (contDiff_const.mul contDiff_id)).sub hBc,
    by simp, fun t ↦ ?_, hσle⟩
  rcases le_or_gt t 0 with ht | ht
  · simp only [hσ, intervalIntegral_two_mul_eq_zero hρ₁0 ht, le_refl]
  · exact (mul_nonneg ht.le (hρnn t ht.le)).trans (hσle t ht.le)

/-- If `G w ≤ ε ‖w‖` for small positive `‖w‖` and every `ε > 0`, then there is a
monotone modulus `ρ` tending to zero at zero such that `G w ≤ ‖w‖ ρ(‖w‖)` for `0 < ‖w‖ ≤ r₀`. -/
theorem exists_monotone_modulus_of_eventually_le_mul_norm {E : Type*} [SeminormedAddCommGroup E]
    {G : E → ℝ}
    (hG : ∀ ε > 0, ∀ᶠ w in 𝓝 0, 0 < ‖w‖ → G w ≤ ε * ‖w‖) :
    ∃ ρ : ℝ → ℝ, Monotone ρ ∧ (∀ t ≤ 0, ρ t = 0) ∧ Tendsto ρ (𝓝 0) (𝓝 0) ∧
      ∃ r₀ > 0, ∀ w, 0 < ‖w‖ → ‖w‖ ≤ r₀ → G w ≤ ‖w‖ * ρ ‖w‖ := by
  obtain ⟨r₀, hr₀, hr₀G⟩ : ∃ r₀ > 0, ∀ w, 0 < ‖w‖ → ‖w‖ ≤ r₀ → G w ≤ ‖w‖ := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hG 1 one_pos)
    exact ⟨δ / 2, by positivity, fun w hw₀ hw ↦ by
      simpa using h (show dist w 0 < δ by rw [dist_zero_right]; linarith) hw₀⟩
  -- The monotone modulus `ρ r = sup {G w / ‖w‖ | 0 < ‖w‖ ≤ min r r₀} ∪ {0}`.
  set S : ℝ → Set ℝ := fun r ↦
    insert 0 ((fun w ↦ G w / ‖w‖) '' {w | 0 < ‖w‖ ∧ ‖w‖ ≤ min r r₀})
  have hSbdd : ∀ r, BddAbove (S r) := fun r ↦ ⟨1, by
    rintro _ (rfl | ⟨w, ⟨hw0, hw⟩, rfl⟩)
    · exact zero_le_one
    · exact (div_le_one hw0).2 (hr₀G w hw0 (hw.trans (min_le_right _ _)))⟩
  refine ⟨fun r ↦ sSup (S r), fun r r' h ↦ csSup_le_csSup (hSbdd r') (insert_nonempty _ _)
    (insert_subset_insert (image_mono fun w hw ↦ ⟨hw.1, hw.2.trans (min_le_min_right _ h)⟩)),
    fun r hr ↦ le_antisymm (csSup_le (insert_nonempty _ _) ?_)
      (le_csSup (hSbdd r) (mem_insert _ _)),
    Metric.tendsto_nhds.2 fun ε hε ↦ ?_, r₀, hr₀, fun w hw0 hw ↦ ?_⟩
  · rintro _ (rfl | ⟨w, ⟨hw0, hw⟩, rfl⟩)
    · exact le_rfl
    · linarith [hw.trans (min_le_left _ _)]
  · obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hG (ε / 2) (half_pos hε))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
    have hnn : 0 ≤ sSup (S r) := le_csSup (hSbdd r) (mem_insert _ _)
    have hle : sSup (S r) ≤ ε / 2 := csSup_le (insert_nonempty _ _) (by
      rintro _ (rfl | ⟨w, ⟨hw0, hw⟩, rfl⟩)
      · positivity
      · rw [div_le_iff₀ hw0]
        refine h ?_ hw0
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
        rw [dist_zero_right]
        linarith [hw.trans (min_le_left _ _), le_abs_self r])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · have h : G w / ‖w‖ ≤ sSup (S ‖w‖) :=
      le_csSup (hSbdd _) (mem_insert_of_mem _ ⟨w, ⟨hw0, le_min le_rfl hw⟩, rfl⟩)
    rwa [div_le_iff₀ hw0, mul_comm] at h

/-- On `Fin n → ℝ` with the sup norm: if `G w ≤ ε ‖w‖` near but not at `0` for every `ε > 0`, then a
nonnegative `C¹` function `Ψ` with `Ψ 0 = 0` lies strictly above `G` at every `w ≠ 0` near `0`. -/
theorem exists_contDiff_strict_majorant_of_eventually_le_mul_norm {n : ℕ}
    {G : (Fin n → ℝ) → ℝ}
    (hG : ∀ ε > 0, ∀ᶠ w in 𝓝[≠] 0, G w ≤ ε * ‖w‖) :
    ∃ Ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 Ψ ∧ Ψ 0 = 0 ∧ (∀ w, 0 ≤ Ψ w) ∧
      ∀ᶠ w in 𝓝[≠] 0, G w < Ψ w := by
  obtain ⟨ρ, hmono, -, hρt, r₀, hr₀, hGρ⟩ :=
    exists_monotone_modulus_of_eventually_le_mul_norm fun ε hε ↦
      (eventually_nhdsWithin_iff.1 (hG ε hε)).mono fun _ hw hpos ↦ hw (norm_pos_iff.1 hpos)
  obtain ⟨σ, hσ, hσ0, hσnn, hσle⟩ := exists_contDiff_majorant_mul_of_monotone hmono hρt
  -- The summand `h t = σ t + σ (-t) + t ^ 2` dominates `σ |t| + |t| ^ 2`.
  set h : ℝ → ℝ := fun t ↦ σ t + σ (-t) + t ^ 2 with hh
  have hhnn : ∀ t, 0 ≤ h t := fun t ↦ by
    have := hσnn t
    have := hσnn (-t)
    positivity
  have hhabs : ∀ t, σ |t| + |t| ^ 2 ≤ h t := fun t ↦ by
    rcases abs_choice t with ht | ht <;> rw [ht] <;> simp only [hh, neg_sq] <;>
      linarith [hσnn t, hσnn (-t)]
  have hc : ∀ i : Fin n, ContDiff ℝ 1 fun w : Fin n → ℝ ↦ w i := fun i ↦
    contDiff_apply ℝ (fun _ ↦ ℝ) i
  refine ⟨fun w ↦ ∑ i, h (w i), ContDiff.sum fun i _ ↦
    ((hσ.comp (hc i)).add (hσ.comp (hc i).neg)).add ((hc i).pow 2), by simp [hh, hσ0], fun w ↦
    Finset.sum_nonneg fun i _ ↦ hhnn _, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : Fin n → ℝ) hr₀)] with w hw hwr
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨i, hi⟩ : ∃ i, ‖w‖ ≤ ‖w i‖ := by
    by_contra! H
    exact lt_irrefl _ ((pi_norm_lt_iff hw0).2 H)
  have hi' : |w i| = ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact le_antisymm (norm_le_pi_norm w i) hi
  calc G w ≤ σ ‖w‖ := (hGρ w hw0 (by simpa using hwr)).trans (hσle _ hw0.le)
    _ < σ ‖w‖ + ‖w‖ ^ 2 := by linarith [pow_pos hw0 2]
    _ ≤ h (w i) := hi' ▸ hhabs (w i)
    _ ≤ ∑ j, h (w j) := Finset.single_le_sum (fun j _ ↦ hhnn (w j)) (Finset.mem_univ i)

end TauCeti
