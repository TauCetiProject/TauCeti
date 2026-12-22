/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# Simple function approximation from a dense range

A simple function of finite measure support can be approximated in every Bochner seminorm by
postcomposing simple functions with a prescribed dense-range map. The preimages can be chosen to
vanish off the original support, so the same approximation works in both `L¹` and `Lᵖ`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.SimpleFunc

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A simple function of finite measure support can be approximated in all `Lᵖ` seminorms at once
by mapping simple functions through a zero-preserving map with dense range. The approximants
before applying the map are supported within the support of the original function. -/
theorem exists_seq_map_tendsto_eLpNorm_sub {E F : Type*} [Zero E]
    [SeminormedAddCommGroup F] (g : SimpleFunc α F) (hg : μ (Function.support g) < ∞)
    (L : E → F) (hL : DenseRange L) (hL₀ : L 0 = 0) :
    ∃ u : ℕ → SimpleFunc α E, (∀ n, Function.support (u n) ⊆ Function.support g) ∧
      ∀ p, Tendsto (fun n ↦ eLpNorm (⇑((u n).map L) - ⇑g) p μ) atTop (𝓝 0) := by
  classical
  have hseq (y : F) : ∃ v : ℕ → E, (y = 0 → ∀ n, v n = 0) ∧
      Tendsto (fun n ↦ L (v n)) atTop (𝓝 y) := by
    by_cases hy : y = 0
    · exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, by simpa only [hy, hL₀] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : F)) atTop (𝓝 0))⟩
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 (hL y)
    choose v hv using hw
    exact ⟨v, fun hy' ↦ (hy hy').elim, hlim.congr fun n ↦ (hv n).symm⟩
  choose v hv₀ hv using hseq
  refine ⟨fun n ↦ g.map (fun y ↦ v y n), fun n x hx ↦ ?_, fun p ↦ ?_⟩
  · by_contra h
    exact hx (by simpa only [SimpleFunc.map_apply] using hv₀ _ (Function.notMem_support.1 h) n)
  have hb : MemLp ((Function.support g).indicator (fun _ : α ↦ (1 : ℝ))) p μ :=
    memLp_indicator_const p g.measurableSet_support.nullMeasurableSet _ (Or.inr hg.ne)
  refine TauCeti.tendsto_eLpNorm_zero_of_eventually_le_mul hb.eLpNorm_ne_top
    (.of_forall fun n ↦ ((g.map (fun y ↦ v y n)).map L).aestronglyMeasurable.sub
      g.aestronglyMeasurable) fun δ hδ ↦ ?_
  have hsmall : ∀ᶠ n in atTop, ∀ y ∈ g.range, dist (L (v y n)) y < (δ : ℝ) :=
    (eventually_all_finset g.range).2 fun y _ ↦ Metric.tendsto_nhds.1 (hv y) δ hδ
  filter_upwards [hsmall] with n hn
  refine .of_forall fun x ↦ ?_
  by_cases hx : x ∈ Function.support g
  · rw [Pi.sub_apply, SimpleFunc.map_apply, SimpleFunc.map_apply, indicator_of_mem hx, eNorm_one,
      mul_one, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    have hdist := (hn (g x) (g.mem_range_self x)).le
    rw [dist_eq_norm] at hdist
    exact_mod_cast hdist
  · simp [hx, Function.notMem_support.1 hx, hv₀ 0 rfl, hL₀]

end MeasureTheory.SimpleFunc
