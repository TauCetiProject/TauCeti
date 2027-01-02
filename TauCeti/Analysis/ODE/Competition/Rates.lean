/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Competition.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ExistUnique

/-!
# Invariant regions for the competition system

Opposite signs of the two growth rates persist forwards. At a boundary with one rate
zero its derivative points into the region, and at a common zero uniqueness fixes the
trajectory. If the rates never have opposite weak signs, continuity keeps them both
positive or both negative.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti

/-- Per-capita growth of the first coordinate, extended to the axis by the same formula.
Apply this function to the swapped point to get the other rate. -/
def competitionRate (r K a : ℝ) (p : ℝ × ℝ) : ℝ := r * (1 - (p.1 + a * p.2) / K)

theorem competitionRate_def (r K a : ℝ) (p : ℝ × ℝ) :
    competitionRate r K a p = r * (1 - (p.1 + a * p.2) / K) := (rfl)

variable {r₁ r₂ K₁ K₂ a b : ℝ} {z : ℝ → ℝ × ℝ} {s : Set ℝ} {t t₀ : ℝ}

/-- The growth rate is continuous on the entire plane. -/
@[fun_prop]
theorem continuous_competitionRate : Continuous (competitionRate r₁ K₁ a) := by
  unfold competitionRate
  fun_prop

/-- Each component of the vector field is the coordinate times its per-capita rate. -/
theorem competitionField_eq_mul_rate (p : ℝ × ℝ) :
    competitionField r₁ r₂ K₁ K₂ a b p =
      (p.1 * competitionRate r₁ K₁ a p, p.2 * competitionRate r₂ K₂ b p.swap) := by
  ext <;> simp only [competitionField_fst, competitionField_snd, competitionRate,
    Prod.fst_swap, Prod.snd_swap] <;> ring

/-- Along a trajectory the growth rate has a linear derivative in the two current rates. -/
theorem hasDerivWithinAt_competitionRate
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s) (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ competitionRate r₁ K₁ a (z u))
      (-(r₁ / K₁) * ((z t).1 * competitionRate r₁ K₁ a (z t) +
        a * (z t).2 * competitionRate r₂ K₂ b (z t).swap)) s t := by
  have h := (((hasDerivWithinAt_competition_fst hz ht).add
    ((hasDerivWithinAt_competition_snd hz ht).const_mul a)).div_const K₁).const_sub 1
  apply (h.const_mul r₁).congr_deriv
  simp only [competitionRate, Prod.fst_swap, Prod.snd_swap]
  ring

/-- A trajectory meeting an equilibrium on a connected time set is constant. -/
theorem competition_eq_of_field_eq_zero (hs : IsPreconnected s)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) s)
    (ht : t ∈ s) (he : competitionField r₁ r₂ K₁ K₂ a b (z t) = 0) :
    EqOn z (fun _ ↦ z t) s := by
  refine IsIntegralCurveOn.eqOn_of_contDiffAt hz ?_ hs
    (fun _ _ ↦ contDiff_competitionField.contDiffAt) ht rfl
  intro u _
  exact (hasDerivWithinAt_const u s (z t)).congr_deriv he.symm

/-- A nonnegative value stays nonnegative immediately to the right if the right derivative
is positive whenever the value is zero. -/
private theorem eventually_nonneg_right {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Ioi t) t) (hf : 0 ≤ f t) (hp : f t = 0 → 0 < d) :
    ∀ᶠ u in 𝓝[>] t, 0 ≤ f u := by
  rcases hf.eq_or_lt with he | he
  · have hs := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp hd
    filter_upwards [hs.eventually (lt_mem_nhds (hp he.symm)), self_mem_nhdsWithin] with u hu htu
    rw [slope_def_field, he.symm, sub_zero] at hu
    rw [lt_div_iff₀ (sub_pos.mpr htu), zero_mul] at hu
    exact hu.le
  · exact (hd.continuousWithinAt.eventually (lt_mem_nhds he)).mono fun _ h ↦ h.le

/-- The two weak sign constraints define a closed region in a closed time interval. -/
private theorem isClosed_opposite_signs {P Q : ℝ → ℝ} (hp : ContinuousOn P (Icc t₀ t))
    (hq : ContinuousOn Q (Icc t₀ t)) :
    IsClosed ({u | 0 ≤ P u ∧ Q u ≤ 0} ∩ Icc t₀ t) := by
  have hh := (isClosed_Icc.isClosed_le (continuousOn_const (c := 0)) hp).inter
    (isClosed_Icc.isClosed_le hq (continuousOn_const (c := 0)))
  convert hh using 1
  ext
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

/-- The region of nonnegative first and nonpositive second growth rates is invariant
forwards along a positive solution. -/
theorem competitionRate_invariant (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (ht₀ : 0 ≤ t₀) (hx : 0 < (z t₀).1) (hy : 0 < (z t₀).2)
    (hp : 0 ≤ competitionRate r₁ K₁ a (z t₀))
    (hq : competitionRate r₂ K₂ b (z t₀).swap ≤ 0) (hle : t₀ ≤ t) :
    0 ≤ competitionRate r₁ K₁ a (z t) ∧ competitionRate r₂ K₂ b (z t).swap ≤ 0 := by
  let P := fun u ↦ competitionRate r₁ K₁ a (z u)
  let Q := fun u ↦ competitionRate r₂ K₂ b (z u).swap
  let S := {u | 0 ≤ P u ∧ Q u ≤ 0}
  have hc := hz.continuousOn.mono (show Icc t₀ t ⊆ Ici 0 from
    fun _ hu ↦ ht₀.trans hu.1)
  have hcl : IsClosed (S ∩ Icc t₀ t) := isClosed_opposite_signs
    (continuous_competitionRate.comp_continuousOn hc)
    (continuous_competitionRate.comp_continuousOn (continuous_swap.comp_continuousOn hc))
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin ⟨hp, hq⟩ ?_ (right_mem_Icc.mpr hle)
  rintro u ⟨⟨hu, hv⟩, hu₀, _⟩
  have hu' : u ∈ Ici (0 : ℝ) := ht₀.trans hu₀
  have ⟨h1, h2⟩ := competition_pos ordConnected_Ici hz ht₀ hx hy hu'
  by_cases he : P u = 0 ∧ Q u = 0
  · have heq := competition_eq_of_field_eq_zero isPreconnected_Ici hz hu' (by
      rw [competitionField_eq_mul_rate]
      exact Prod.ext (mul_eq_zero_of_right _ he.1) (mul_eq_zero_of_right _ he.2))
    filter_upwards [self_mem_nhdsWithin] with v hvu
    have h := heq (show v ∈ Ici (0 : ℝ) from le_trans hu' (le_of_lt hvu))
    change 0 ≤ competitionRate _ _ _ (z v) ∧ competitionRate _ _ _ (z v).swap ≤ 0
    rw [h]
    exact ⟨hu, hv⟩
  have hsub : Ioi u ⊆ Ici (0 : ℝ) := fun _ h ↦ le_trans hu' (le_of_lt h)
  have hP := eventually_nonneg_right ((hasDerivWithinAt_competitionRate hz hu').mono hsub) hu
    (fun h ↦ by
      rw [h, mul_zero, zero_add]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos hr₁ hK₁))
        (mul_neg_of_pos_of_neg (mul_pos ha h2) (lt_of_le_of_ne hv fun h' ↦ he ⟨h, h'⟩)))
  have hQ := eventually_nonneg_right
    ((hasDerivWithinAt_competitionRate (isIntegralCurveOn_competition_swap hz) hu').mono hsub).neg
    (neg_nonneg.mpr hv) (fun h ↦ by
      change -competitionRate r₂ K₂ b (z u).swap = 0 at h
      rw [neg_eq_zero.mp h, mul_zero, zero_add]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hr₂ hK₂))
        (mul_pos (mul_pos hb h1) (lt_of_le_of_ne hu fun h' ↦ he ⟨h'.symm, neg_eq_zero.mp h⟩))))
  filter_upwards [hP, hQ] with v hpv hqv
  exact ⟨hpv, neg_nonneg.mp hqv⟩

/-- The first growth rate eventually keeps a weak sign. If it ever vanishes, the sign
of the other rate at that time selects an invariant region. -/
theorem competitionRate_eventually_sign (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (hx : 0 < (z 0).1) (hy : 0 < (z 0).2) :
    (∀ᶠ t in atTop, 0 ≤ competitionRate r₁ K₁ a (z t)) ∨
      ∀ᶠ t in atTop, competitionRate r₁ K₁ a (z t) ≤ 0 := by
  let P := fun t ↦ competitionRate r₁ K₁ a (z t)
  by_cases he : ∃ u ∈ Ici (0 : ℝ), P u = 0
  · obtain ⟨u, hu, hP⟩ := he
    obtain ⟨h1, h2⟩ := competition_pos ordConnected_Ici hz (mem_Ici.mpr le_rfl) hx hy hu
    rcases le_total (competitionRate r₂ K₂ b (z u).swap) 0 with hQ | hQ
    · left
      filter_upwards [eventually_ge_atTop u] with t ht
      exact (competitionRate_invariant hr₁ hr₂ hK₁ hK₂ ha hb hz hu h1 h2 hP.ge hQ ht).1
    · right
      filter_upwards [eventually_ge_atTop u] with t ht
      exact (competitionRate_invariant hr₂ hr₁ hK₂ hK₁ hb ha
        (isIntegralCurveOn_competition_swap hz) hu h2 h1 hQ hP.le ht).2
  have hc : ContinuousOn P (Ici 0) := continuous_competitionRate.comp_continuousOn hz.continuousOn
  by_cases hp : ∀ t ∈ Ici (0 : ℝ), 0 ≤ P t
  · exact Or.inl ((eventually_ge_atTop 0).mono hp)
  push Not at hp
  obtain ⟨u, hu, hneg⟩ := hp
  right
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact le_of_not_gt fun hpos ↦ he
    (isPreconnected_Ici.intermediate_value hu ht hc ⟨hneg.le, hpos.le⟩)

/-- The first coordinate is monotone or antitone after a finite time. The second follows
by interchanging the two coordinates. -/
theorem competition_fst_eventually_monotone (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (ha : 0 < a) (hb : 0 < b)
    (hz : IsIntegralCurveOn z (fun _ ↦ competitionField r₁ r₂ K₁ K₂ a b) (Ici 0))
    (hx : 0 < (z 0).1) (hy : 0 < (z 0).2) :
    ∃ T : ℝ, 0 ≤ T ∧ (MonotoneOn (fun u ↦ (z u).1) (Ici T) ∨
      AntitoneOn (fun u ↦ (z u).1) (Ici T)) := by
  let x := fun u ↦ (z u).1
  have hd (u : ℝ) (hu : 0 < u) :
      HasDerivAt x (x u * competitionRate r₁ K₁ a (z u)) u := by
    refine ((hasDerivWithinAt_competition_fst hz hu.le).hasDerivAt
      (Ici_mem_nhds hu)).congr_deriv ?_
    dsimp [x, competitionRate]
    ring
  have hp (u : ℝ) (hu : 0 < u) : 0 < x u :=
    (competition_pos ordConnected_Ici hz (mem_Ici.mpr le_rfl) hx hy hu.le).1
  have hc := continuous_fst.comp_continuousOn hz.continuousOn
  rcases competitionRate_eventually_sign hr₁ hr₂ hK₁ hK₂ ha hb hz hx hy with h | h
  · obtain ⟨T, hT⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
    have ht := (hT T le_rfl).2.le
    refine ⟨T, ht, Or.inl (monotoneOn_of_deriv_nonneg (convex_Ici T)
      (hc.mono (Ici_subset_Ici.mpr ht)) (fun u hu ↦
        (hd u (hT u (interior_subset hu)).2).differentiableAt.differentiableWithinAt) ?_)⟩
    intro u hu
    obtain ⟨hq, hu'⟩ := hT u (interior_subset hu)
    exact (hd u hu').deriv.symm ▸ mul_nonneg (hp u hu').le hq
  · obtain ⟨T, hT⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
    have ht := (hT T le_rfl).2.le
    refine ⟨T, ht, Or.inr (antitoneOn_of_deriv_nonpos (convex_Ici T)
      (hc.mono (Ici_subset_Ici.mpr ht)) (fun u hu ↦
        (hd u (hT u (interior_subset hu)).2).differentiableAt.differentiableWithinAt) ?_)⟩
    intro u hu
    obtain ⟨hq, hu'⟩ := hT u (interior_subset hu)
    exact (hd u hu').deriv.symm ▸ mul_nonpos_of_nonneg_of_nonpos (hp u hu').le hq

end TauCeti
