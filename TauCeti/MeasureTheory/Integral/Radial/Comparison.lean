/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Comparing radial integrals through balls

Let `μ` and `ν` be measures on a pseudo-metric space, `x` a point and `c ∈ [0, ∞]`. If
`μ (B_t(x)) ≤ c ν (B_t(x))` for the open balls of every radius `t ∈ (0, ρ)`, then the same
comparison holds for the integrals of every continuous radial profile `y ↦ ψ(d(y, x))` that is
nonincreasing in the distance and vanishes from a radius `s < ρ` on
(`TauCeti.lintegral_ofReal_comp_dist_le_mul`). By the layer-cake formula the integral of such a
profile is an integral of the measures of its strict superlevel sets, and these are open balls
about `x` of radius at most `s`.

In geometric measure theory this turns a bound on concentric balls, such as
`‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for the first variation of a varifold, into the bound for the smooth
radial cut-offs that are used as test functions in the monotonicity formula.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ} {s : ℝ}

/-- The strict superlevel sets at positive levels of a continuous radial profile, nonincreasing in
the distance and vanishing from the radius `s` on, are open balls of radius at most `s`. -/
private theorem exists_setOf_lt_comp_dist_eq_ball (hψ : Continuous ψ) (hψa : Antitone ψ)
    (hψs : ∀ r, s ≤ r → ψ r = 0) (x : X) {t : ℝ} (ht : 0 < t) :
    ∃ a ≤ s, {y | t < ψ (dist y x)} = ball x a := by
  set A := {r | t < ψ r}
  have hAs : ∀ r ∈ A, r < s := fun r hr ↦ not_le.1 fun h ↦ by
    simp only [A, mem_ofPred_eq, hψs r h] at hr
    linarith
  rcases A.eq_empty_or_nonempty with hA | hA
  · refine ⟨min s 0, min_le_left _ _, ?_⟩
    rw [ball_eq_empty.2 (min_le_right _ _)]
    exact eq_empty_of_forall_notMem fun y hy ↦ hA.subset hy
  have hbdd : BddAbove A := ⟨s, fun r hr ↦ (hAs r hr).le⟩
  refine ⟨sSup A, csSup_le hA fun r hr ↦ (hAs r hr).le, ?_⟩
  ext y
  simp only [mem_ofPred_eq, mem_ball]
  constructor
  · -- `A` is open, so it contains a point beyond `dist y x`.
    intro hy
    obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hψ) _ hy
    have hmem : dist y x + ε / 2 ∈ A :=
      hεA (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
    exact (lt_add_of_pos_right _ (half_pos hε)).trans_le (le_csSup hbdd hmem)
  · intro hy
    obtain ⟨b, hbA, hb⟩ := exists_lt_of_lt_csSup hA hy
    exact hbA.trans_le (hψa hb.le)

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X} {x : X} {c : ℝ≥0∞} {ρ : ℝ}

/-- **Comparing radial integrals through balls.** If `μ (B_t(x)) ≤ c ν (B_t(x))` for every
`t ∈ (0, ρ)`, then `∫ ψ(d(y, x)) dμ(y) ≤ c ∫ ψ(d(y, x)) dν(y)` for every continuous profile `ψ`
that is nonincreasing on `[0, ∞)` and vanishes on `[s, ∞)` for some `s < ρ`. -/
theorem lintegral_ofReal_comp_dist_le_mul (hψ : Continuous ψ) (hψa : AntitoneOn ψ (Ici 0))
    (hψs : ∀ r, s ≤ r → ψ r = 0) (hsρ : s < ρ)
    (h : ∀ t ∈ Ioo 0 ρ, μ (ball x t) ≤ c * ν (ball x t)) :
    ∫⁻ y, ENNReal.ofReal (ψ (dist y x)) ∂μ ≤ c * ∫⁻ y, ENNReal.ofReal (ψ (dist y x)) ∂ν := by
  -- Replace `ψ` by `r ↦ ψ (max r 0)`, which agrees with it on distances and is antitone on `ℝ`.
  set ψ' : ℝ → ℝ := fun r ↦ ψ (max r 0)
  have hψ' : Continuous ψ' := hψ.comp (continuous_id.max continuous_const)
  have hψ'a : Antitone ψ' := fun a b hab ↦
    hψa (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hψ's (r : ℝ) (hr : s ≤ r) : ψ' r = 0 := hψs _ (hr.trans (le_max_left r 0))
  have hψ'0 (r : ℝ) : 0 ≤ ψ' r :=
    (hψ's _ (le_max_right r s)).symm.le.trans (hψ'a (le_max_left r s))
  have heq (y : X) : ψ (dist y x) = ψ' (dist y x) := by simp [ψ', dist_nonneg]
  simp_rw [heq]
  have hf : Measurable fun y ↦ ψ' (dist y x) :=
    (hψ'.comp (continuous_id.dist continuous_const)).measurable
  have hanti (m : Measure X) : Antitone fun t : ℝ ↦ m {y | t < ψ' (dist y x)} :=
    fun _ _ htt' ↦ measure_mono fun _ hy ↦ htt'.trans_lt hy
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ ↦ hψ'0 _) hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun _ ↦ hψ'0 _) hf.aemeasurable,
    ← lintegral_const_mul _ ((hanti ν).measurable)]
  refine setLIntegral_mono ((hanti ν).measurable.const_mul c) fun t ht ↦ ?_
  obtain ⟨a, has, hball⟩ := exists_setOf_lt_comp_dist_eq_ball hψ' hψ'a hψ's x ht
  rw [hball]
  rcases lt_or_ge 0 a with ha | ha
  · exact h a ⟨ha, has.trans_lt hsρ⟩
  · simp [ball_eq_empty.2 ha]

end TauCeti
