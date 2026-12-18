/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Average.Ball
import TauCeti.Topology.Order.BoundaryBlowUp

/-!
# Minimum principles for extended ball means

For a lower semicontinuous function, a minimum strictly above `⊥` propagates across every
ball of finite measure on which the mean does not exceed the value at the centre. Such balls
at arbitrarily small scales suffice. This allows comparison with functions satisfying a local
sub-mean-value inequality, even when the latter is only known along a sequence of radii.

The weak principle uses lower limits along the domain at the frontier and at infinity.
It requires neither continuity up to the frontier nor connectedness of the domain.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [μ.IsOpenPosMeasure]
  {Ω : Set E} {s : E → EReal} {a : E}

/-- At a minimum above `⊥`, the super-mean-value inequality for a single radius forces
constancy throughout the open ball if it has finite measure. -/
theorem eqOn_const_of_ballMean_le {r : ℝ} (hfin : μ (ball a r) ≠ ⊤)
    (hs : LowerSemicontinuousOn s (ball a r))
    (hbot : s a ≠ ⊥) (hmin : IsMinOn s (closedBall a r) a)
    (hmean : ballMean s a r μ ≤ s a) : EqOn s (Function.const E (s a)) (ball a r) := by
  intro y hy
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) (hmin (ball_subset_closedBall hy))
  have heq := EReal.coe_toReal (ne_top_of_lt h) hbot
  have hlt := lt_ballMean_of_exists_lt (c := (s a).toReal) hfin hs
    (fun z hz ↦ heq.le.trans (hmin hz)) ⟨y, hy, heq.trans_lt h⟩
  exact hlt.not_ge (hmean.trans heq.ge)

private theorem isOpen_minimum_set [IsLocallyFiniteMeasure μ]
    (hΩ : IsOpen Ω) (hs : LowerSemicontinuousOn s Ω)
    (hmean : ∀ x ∈ Ω, ∃ᶠ r in 𝓝[>] 0, ballMean s x r μ ≤ s x)
    (hbot : s a ≠ ⊥) (hmin : IsMinOn s Ω a) : IsOpen (Ω ∩ s ⁻¹' Iic (s a)) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have heq : s x = s a := le_antisymm hx.2 (hmin hx.1)
  obtain ⟨U, hU, hfin⟩ := μ.finiteAt_nhds x
  obtain ⟨r, hr, hpos, hball⟩ := ((hmean x hx.1).and_eventually
    (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (eventually_closedBall_subset
      (inter_mem (hΩ.mem_nhds hx.1) hU))))).exists
  have hsub := hball.trans inter_subset_left
  have hμ : μ (ball x r) < ⊤ :=
    (measure_mono (ball_subset_closedBall.trans (hball.trans inter_subset_right))).trans_lt hfin
  have hconst := eqOn_const_of_ballMean_le hμ.ne (hs.mono (ball_subset_closedBall.trans hsub))
    (heq ▸ hbot) (fun y hy ↦ heq.le.trans (hmin (hsub hy))) hr
  exact mem_of_superset (ball_mem_nhds x hpos) fun y hy ↦
    ⟨hsub (ball_subset_closedBall hy), (hconst hy).le.trans heq.le⟩

/-- **Strong minimum principle** for the super-mean-value inequality along arbitrarily
small positive radii on a preconnected open set. -/
theorem eqOn_const_of_ballMean_le_of_isMinOn [IsLocallyFiniteMeasure μ]
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hs : LowerSemicontinuousOn s Ω)
    (hmean : ∀ x ∈ Ω, ∃ᶠ r in 𝓝[>] 0, ballMean s x r μ ≤ s x)
    (ha : a ∈ Ω) (hbot : s a ≠ ⊥) (hmin : IsMinOn s Ω a) :
    EqOn s (Function.const E (s a)) Ω := by
  have ho := isOpen_minimum_set hΩ hs hmean hbot hmin
  have hsub : Ω ⊆ Ω ∩ s ⁻¹' Iic (s a) := by
    refine hconn.subset_of_closure_inter_subset ho ⟨a, ha, ha, mem_preimage.2 self_mem_Iic⟩ ?_
    obtain ⟨v, hv, heq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hs (s a)
    rw [heq]
    exact fun _ hy ↦ ⟨hy.2, closure_minimal inter_subset_right hv hy.1⟩
  exact fun y hy ↦ le_antisymm (hsub hy).2 (hmin hy)

variable [ProperSpace E] [IsFiniteMeasureOnCompacts μ]

/-- **Weak minimum principle** for extended ball means. A common lower bound on the
boundary lower limits, including at infinity, holds throughout the open set. -/
theorem le_of_ballMean_le_of_le_liminf [PreconnectedSpace E] [NoncompactSpace E]
    (hΩ : IsOpen Ω) (hs : LowerSemicontinuousOn s Ω) (hbot : ∀ x ∈ Ω, s x ≠ ⊥)
    (hmean : ∀ x ∈ Ω, ∃ᶠ r in 𝓝[>] 0, ballMean s x r μ ≤ s x) {c : EReal}
    (hbd : ∀ y ∈ frontier Ω, c ≤ liminf s (𝓝[Ω] y))
    (hinf : ¬ Bornology.IsBounded Ω → c ≤ liminf s (cocompact E ⊓ 𝓟 Ω)) :
    ∀ x ∈ Ω, c ≤ s x := by
  have hfar : c ≤ liminf s (cocompact E ⊓ 𝓟 Ω) := by
    by_cases hb : Bornology.IsBounded Ω
    · rw [inf_principal_eq_bot.2 (mem_of_superset hb.isCompact_closure.compl_mem_cocompact
        (compl_subset_compl.2 subset_closure)), liminf_bot]
      exact le_top
    exact hinf hb
  -- A sublevel strictly below the boundary data cannot reach the frontier or infinity.
  have hcompact (r : EReal) (hr : r < c) : IsCompact (Ω ∩ s ⁻¹' Iic r) := by
    refine hs.isCompact_inter_preimage_Iic_of_lt_liminf ?_ (hr.trans_le hfar)
    rw [hΩ.frontier_eq] at hbd
    exact fun y hy ↦ hr.trans_le (hbd y hy)
  intro x hx
  by_contra! hlt
  obtain ⟨z, hz, hm⟩ := LowerSemicontinuousOn.exists_isMinOn (s := Ω ∩ s ⁻¹' Iic (s x))
    ⟨x, hx, mem_preimage.2 self_mem_Iic⟩ (hcompact _ hlt) (hs.mono inter_subset_left)
  have hmin : IsMinOn s Ω z := by
    intro y hy
    rcases le_total (s y) (s x) with h | h
    · exact hm ⟨hy, h⟩
    · exact le_trans hz.2 h
  -- The minimum set would be a nonempty compact clopen subset of the ambient space.
  have hK := hcompact (s z) (lt_of_le_of_lt hz.2 hlt)
  have ho := isOpen_minimum_set hΩ hs hmean (hbot z hz.1) hmin
  exact hK.ne_univ (IsClopen.eq_univ ⟨hK.isClosed, ho⟩ ⟨z, hz.1, mem_preimage.2 self_mem_Iic⟩)

end TauCeti
