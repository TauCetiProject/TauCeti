/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Competition.Rates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Calculus.Deriv.Growth

/-!
# Long-time limits of the two-species competition system

Each coordinate is bounded and eventually monotone. The resulting limit is an
equilibrium, and neither limiting growth rate can be positive. This selects the
surviving boundary equilibria in the exclusion case and forces the common intersection
in the coexistence case.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {r₁ r₂ K₁ K₂ a b : ℝ} {z : ℝ → ℝ × ℝ}

/-- The first coordinate converges by eventual monotonicity and the rectangle bound. -/
private theorem exists_tendsto_competition_fst (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (h1 : 0 < (z 0).1) (h2 : 0 < (z 0).2) :
    ∃ x : ℝ, Tendsto (fun t ↦ (z t).1) atTop (𝓝 x) := by
  obtain ⟨T, hT, hm⟩ := competition_fst_eventually_monotone hr₁ hr₂ hK₁ hK₂ ha hb hz h1 h2
  let f := fun t ↦ (z (max T t)).1
  have he : f =ᶠ[atTop] fun t ↦ (z t).1 :=
    (eventually_ge_atTop T).mono fun t ht ↦ by simp [f, max_eq_right ht]
  have bound (t : ℝ) := competition_mem_Icc hr₁.le hr₂.le hK₁ hK₂ ha.le hb.le
    ordConnected_Ici hz (mem_Ici.mpr le_rfl) ⟨h1.le, h2.le⟩
    (mem_Ici.mpr (hT.trans (le_max_left T t))) (hT.trans (le_max_left T t))
  rcases hm with hm | hm
  · have hf : Monotone f := fun _ _ h ↦
      hm (le_max_left _ _) (le_max_left _ _) (max_le_max_left _ h)
    have hbdd : BddAbove (range f) :=
      ⟨max (z 0).1 K₁, by rintro _ ⟨t, rfl⟩; exact (bound t).2.1⟩
    exact ⟨_, (tendsto_atTop_ciSup hf hbdd).congr' he⟩
  · have hf : Antitone f := fun _ _ h ↦
      hm (le_max_left _ _) (le_max_left _ _) (max_le_max_left _ h)
    have hbdd : BddBelow (range f) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (bound t).1.1⟩
    exact ⟨_, (tendsto_atTop_ciInf hf hbdd).congr' he⟩

/-- A positive coordinate cannot have a positive limiting growth rate along a convergent
trajectory. Such a rate would force its logarithm to tend to infinity. -/
theorem competitionRate_nonpos_of_tendsto
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (h1 : 0 < (z 0).1) {p : ℝ × ℝ} (hp : Tendsto z atTop (𝓝 p)) :
    competitionRate r₁ K₁ a p ≤ 0 := by
  by_contra! hpos
  have hx (t : ℝ) (ht : 0 < t) : 0 < (z t).1 := by
    rw [competition_fst_eq_exp ordConnected_Ici hz (mem_Ici.mpr le_rfl) ht.le]
    exact mul_pos (Real.exp_pos _) h1
  have hd : ∀ᶠ t in atTop, HasDerivAt (fun u ↦ Real.log (z u).1)
      (competitionRate r₁ K₁ a (z t)) t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    refine (((hasDerivWithinAt_competition_fst hz ht.le).hasDerivAt (Ici_mem_nhds ht)).log
      (hx t ht).ne').congr_deriv ?_
    rw [competitionRate_def, div_eq_iff (hx t ht).ne']
    ring
  have hlog := tendsto_atTop_atTop_of_tendsto_deriv hpos hd
    (continuous_competitionRate.continuousAt.tendsto.comp hp)
  obtain ⟨t, ht, hu, hv⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hlog.eventually (eventually_gt_atTop (p.1 + 1))).and
      (hp.fst_nhds.eventually (gt_mem_nhds (lt_add_one p.1))))).exists
  exact hu.not_ge ((Real.log_le_self (hx t ht).le).trans hv.le)

/-- A positive solution has a limit in the closed quadrant. The limit is an
equilibrium at which both growth rates are nonpositive. -/
theorem exists_tendsto_competition (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (h1 : 0 < (z 0).1) (h2 : 0 < (z 0).2) :
    ∃ p, Tendsto z atTop (𝓝 p) ∧ 0 ≤ p ∧ competitionField r₁ r₂ K₁ K₂ a b p = 0 ∧
      competitionRate r₁ K₁ a p ≤ 0 ∧ competitionRate r₂ K₂ b p.swap ≤ 0 := by
  obtain ⟨x, hx⟩ := exists_tendsto_competition_fst hr₁ hr₂ hK₁ hK₂ ha hb hz h1 h2
  have hs := isIntegralCurveOn_competition_swap hz
  obtain ⟨y, hy⟩ := exists_tendsto_competition_fst hr₂ hr₁ hK₂ hK₁ hb ha hs h2 h1
  have hl : Tendsto z atTop (𝓝 (x, y)) := hx.prodMk_nhds hy
  refine ⟨(x, y), hl, ge_of_tendsto hl ?_, ?_, competitionRate_nonpos_of_tendsto hz h1 hl,
    competitionRate_nonpos_of_tendsto hs h2 (continuous_swap.continuousAt.tendsto.comp hl)⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact competition_nonneg ordConnected_Ici hz (mem_Ici.mpr le_rfl) ⟨h1.le, h2.le⟩ ht
  · refine apply_eq_zero_of_tendsto_atTop_of_hasDerivAt
      (contDiff_competitionField (n := 1)).continuous.continuousAt ?_ hl
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (hz t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- At an equilibrium limit, each absent coordinate has nonpositive growth. This rules
out the origin and gives the necessary conditions at the two remaining axial equilibria. -/
theorem competition_limit_cases (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (h1 : 0 < (z 0).1) (h2 : 0 < (z 0).2) :
    ∃ p, Tendsto z atTop (𝓝 p) ∧ 0 ≤ p ∧
      ((p = (K₁, 0) ∧ K₂ ≤ b * K₁) ∨ (p = (0, K₂) ∧ K₁ ≤ a * K₂) ∨
        (p.1 + a * p.2 = K₁ ∧ p.2 + b * p.1 = K₂)) := by
  obtain ⟨p, ht, hp, he, hx, hy⟩ := exists_tendsto_competition hr₁ hr₂ hK₁ hK₂ ha hb hz h1 h2
  refine ⟨p, ht, hp, ?_⟩
  rw [competitionRate_def] at hx hy
  have hP := (one_le_div hK₁).mp
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right hx hr₁))
  have hQ := (one_le_div hK₂).mp
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right hy hr₂))
  rcases (competitionField_eq_zero_iff hr₁.ne' hr₂.ne' hK₁.ne' hK₂.ne' p).mp he with
    rfl | rfl | rfl | hl
  · exact (hK₁.not_ge (by simpa using hP)).elim
  · exact Or.inl ⟨rfl, by simpa using hQ⟩
  · exact Or.inr (Or.inl ⟨rfl, by simpa using hP⟩)
  · exact Or.inr (Or.inr hl)

/-- Competitive exclusion when the first coordinate can increase at the second axial
equilibrium and the second coordinate decreases at the first. -/
theorem tendsto_competition_of_exclusion (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (h1 : 0 < (z 0).1) (h2 : 0 < (z 0).2)
    (hab : a * K₂ < K₁) (hba : K₂ < b * K₁) :
    Tendsto z atTop (𝓝 (K₁, 0)) := by
  obtain ⟨p, ht, hp, ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨hx, hy⟩⟩ :=
    competition_limit_cases hr₁ hr₂ hK₁ hK₂ ha hb hz h1 h2
  · exact ht
  · exact (hab.not_ge h).elim
  have he : (b * K₁ - K₂) * p.1 + (K₁ - a * K₂) * p.2 = 0 := by
    linear_combination K₁ * hy - K₂ * hx
  have hx0 : 0 ≤ p.1 := hp.1
  have hy0 : 0 ≤ p.2 := hp.2
  have hx' := (add_eq_zero_iff_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr hba.le) hx0) (mul_nonneg (sub_nonneg.mpr hab.le) hy0)).mp he
  rw [(mul_eq_zero.mp hx'.1).resolve_left (sub_pos.mpr hba).ne',
    (mul_eq_zero.mp hx'.2).resolve_left (sub_pos.mpr hab).ne', mul_zero, add_zero] at hx
  exact (hK₁.ne hx).elim

/-- The exclusion result with the coordinates interchanged. -/
theorem tendsto_competition_of_exclusion_swap (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (h1 : 0 < (z 0).1) (h2 : 0 < (z 0).2)
    (hab : K₁ < a * K₂) (hba : b * K₁ < K₂) :
    Tendsto z atTop (𝓝 (0, K₂)) := by
  have ht := tendsto_competition_of_exclusion hr₂ hr₁ hK₂ hK₁ hb ha
    (isIntegralCurveOn_competition_swap hz) h2 h1 hba hab
  exact continuous_swap.continuousAt.tendsto.comp ht

/-- Coexistence when both coordinates can increase at the opposite axial equilibrium. -/
theorem tendsto_competition_of_coexistence (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (h1 : 0 < (z 0).1) (h2 : 0 < (z 0).2)
    (hab : a * K₂ < K₁) (hba : b * K₁ < K₂) :
    Tendsto z atTop (𝓝 ((K₁ - a * K₂) / (1 - a * b), (K₂ - b * K₁) / (1 - a * b))) := by
  have hd : a * b ≠ 1 := by
    intro he
    have h := (mul_lt_mul_of_pos_left hba ha).trans hab
    rw [← mul_assoc, he, one_mul] at h
    exact lt_irrefl _ h
  obtain ⟨p, ht, _, ⟨_, h⟩ | ⟨_, h⟩ | hl⟩ :=
    competition_limit_cases hr₁ hr₂ hK₁ hK₂ ha hb hz h1 h2
  · exact (hba.not_ge h).elim
  · exact (hab.not_ge h).elim
  · rwa [← (competition_intersection_iff_of_mul_ne_one hd p).mp hl]

/-- In the bistable parameter range the three nonzero equilibria are the only
possible limits of positive solutions. -/
theorem tendsto_competition_of_bistable (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (h1 : 0 < (z 0).1) (h2 : 0 < (z 0).2)
    (hab : K₁ < a * K₂) (hba : K₂ < b * K₁) :
    Tendsto z atTop (𝓝 (K₁, 0)) ∨ Tendsto z atTop (𝓝 (0, K₂)) ∨
      Tendsto z atTop (𝓝 ((K₁ - a * K₂) / (1 - a * b), (K₂ - b * K₁) / (1 - a * b))) := by
  have hd : a * b ≠ 1 := by
    intro he
    have h := hab.trans (mul_lt_mul_of_pos_left hba ha)
    rw [← mul_assoc, he, one_mul] at h
    exact lt_irrefl _ h
  obtain ⟨p, ht, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | hl⟩ :=
    competition_limit_cases hr₁ hr₂ hK₁ hK₂ ha hb hz h1 h2
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · rw [← (competition_intersection_iff_of_mul_ne_one hd p).mp hl]
    exact Or.inr (Or.inr ht)

end TauCeti
