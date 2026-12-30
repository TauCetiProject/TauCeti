/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Approximation

/-!
# Checks for the localized approximation of critical gauge transformations

* On the unit ball, a gauge transformation in `G^{k,d/k}_loc(Ω)`, `1 ≤ k < d`, is a limit of gauge
  transformations of the same class that are unchanged on the half-ball `⟪e, x⟫ < 0` and off the
  ball, and smooth with values in `G` on the half-ball `0 < ⟪e, x⟫`
  (`TauCeti.Examples.GaugeApproximation.exists_seq_eq_on_halfBall_contDiffOn_halfBall`). The
  closures of the two half-balls meet
  (`TauCeti.Examples.GaugeApproximation.zero_mem_closure_halfBall_inter_closure_halfBall`): the
  approximation theorem asks for disjoint open sets only.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Frobenius Topology RealInnerProductSpace

namespace TauCeti.Examples.GaugeApproximation

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
  {Ω : Opens E} {O : E → Matrix n n 𝕜} {k : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The closures of the two open half-balls cut out by a hyperplane through the centre meet. -/
theorem zero_mem_closure_halfBall_inter_closure_halfBall {e : E} (he : e ≠ 0) :
    (0 : E) ∈ closure (ball 0 1 ∩ {x | ⟪e, x⟫ < 0}) ∩ closure (ball 0 1 ∩ {x | 0 < ⟪e, x⟫}) := by
  have hlim (c : ℝ) : Tendsto (fun t : ℝ => (c * t) • e) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => (c * t) • e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have he2 : 0 < ⟪e, e⟫ := real_inner_self_pos.2 he
  refine ⟨mem_closure_of_tendsto (hlim (-1)) ?_, mem_closure_of_tendsto (hlim 1) ?_⟩
  · filter_upwards [(hlim (-1)).eventually (ball_mem_nhds 0 one_pos), self_mem_nhdsWithin]
      with t ht ht0
    refine ⟨ht, ?_⟩
    rw [mem_ofPred_eq, real_inner_smul_right]
    have := mul_pos (mem_Ioi.1 ht0) he2
    linarith
  · filter_upwards [(hlim 1).eventually (ball_mem_nhds 0 one_pos), self_mem_nhdsWithin]
      with t ht ht0
    refine ⟨ht, ?_⟩
    rw [mem_ofPred_eq, real_inner_smul_right, one_mul]
    exact mul_pos ht0 he2

/-- **Approximation across a hyperplane.** Let `d` be the dimension, `1 ≤ k < d`, and let
`O ∈ G^{k,d/k}_loc(Ω)`, where `Ω` contains the closed unit ball. Then `O` is the limit in
`W^{k,d/k}_loc(Ω)` of gauge transformations `O' j ∈ G^{k,d/k}_loc(Ω)` that are equal to `O` on the
open half-ball `⟪e, x⟫ < 0` and off the unit ball, and are smooth with values in `G` on the open
half-ball `0 < ⟪e, x⟫`. -/
theorem exists_seq_eq_on_halfBall_contDiffOn_halfBall (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O μ) (hΩ : closedBall (0 : E) 1 ⊆ Ω) (e : E) :
    ∃ O' : ℕ → E → Matrix n n 𝕜, (∀ j, G.MemWkpLoc k (finrank ℝ E / k) Ω (O' j) μ) ∧
      (∀ j, ∀ x ∈ ball (0 : E) 1, ⟪e, x⟫ < 0 → O' j x = O x) ∧
      (∀ j, ∀ x ∉ ball (0 : E) 1, O' j x = O x) ∧
      (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (O' j) (ball 0 1 ∩ {x | 0 < ⟪e, x⟫})) ∧
      (∀ j, ∀ x ∈ ball (0 : E) 1 ∩ {x | 0 < ⟪e, x⟫},
        O' j x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) ∧
      TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O' O atTop μ := by
  have hc : Continuous fun x : E => ⟪e, x⟫ := by fun_prop
  have hcl : closure (ball (0 : E) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  obtain ⟨O', hO', hV, hU, hW, hG, ht⟩ := h.exists_seq_contDiffOn_tendstoWkpLoc hk hkd
    (U := ⟨ball 0 1, isOpen_ball⟩)
    ((isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure hcl) (hcl.trans hΩ)
    (V := ⟨ball 0 1 ∩ {x | ⟪e, x⟫ < 0}, isOpen_ball.inter (isOpen_lt hc continuous_const)⟩)
    (W := ⟨ball 0 1 ∩ {x | 0 < ⟪e, x⟫}, isOpen_ball.inter (isOpen_lt continuous_const hc)⟩)
    (fun x hx => hx.1) (disjoint_left.2 fun x ⟨_, hx⟩ ⟨_, hx'⟩ => by
      rw [mem_ofPred_eq] at hx hx'
      exact lt_asymm hx hx')
  exact ⟨O', hO', fun j x hx hex => hV j x ⟨hx, hex⟩, hU, hW, hG, ht⟩

end TauCeti.Examples.GaugeApproximation
