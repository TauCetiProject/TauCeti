/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.SeparatedLimits
public import TauCeti.Topology.Algebra.Group.Telescoping

/-!
# One-ended limits of ordered integer sums

If the sums over `(a, b]` converge as `a → -∞` and `b → +∞` independently, they define
a path by taking the lower limit with each upper endpoint fixed. This path tends to the
original two-ended limit. No unconditional summability is required.
-/

public section

open Filter Topology Finset

/-- An ordered two-ended sum in a complete seminormed additive commutative group defines
lower partial sums at every integer time, and these converge to the two-ended sum. -/
theorem Filter.Tendsto.exists_tendsto_sum_Ioc_atBot {G : Type*} [SeminormedAddCommGroup G]
    [CompleteSpace G]
    {d : ℤ → G} {t : G}
    (h : Tendsto (fun p : ℤ × ℤ ↦ ∑ k ∈ Ioc p.1 p.2, d k) (atBot ×ˢ atTop) (𝓝 t)) :
    ∃ g : ℤ → G, (∀ j, Tendsto (fun a ↦ ∑ k ∈ Ioc a j, d k) atBot (𝓝 (g j))) ∧
      Tendsto g atTop (𝓝 t) := by
  have hsplit {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
      (∑ k ∈ Ioc a b, d k) + ∑ k ∈ Ioc b c, d k = ∑ k ∈ Ioc a c, d k := by
    rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc hab hbc]
  have h' : Tendsto (fun p : ℤ × ℤ ↦ (∑ k ∈ Ioc p.1 0, d k) + ∑ k ∈ Ioc 0 p.2, d k)
      (atBot ×ˢ atTop) (𝓝 t) := by
    refine h.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_le_atBot 0),
      tendsto_snd.eventually (eventually_ge_atTop 0)] with p ha hb
    exact (hsplit ha hb).symm
  obtain ⟨l, r, hl, hr, hlr⟩ := h'.exists_tendsto_add_prod
    (u := fun a : ℤ ↦ ∑ k ∈ Ioc a 0, d k) (v := fun b : ℤ ↦ ∑ k ∈ Ioc 0 b, d k)
  refine ⟨fun j ↦ l + (∑ k ∈ Ioc 0 j, d k) - ∑ k ∈ Ioc j 0, d k, fun j ↦ ?_, ?_⟩
  · refine ((hl.add_const _).sub_const _).congr' ?_
    filter_upwards [eventually_le_atBot (min 0 j)] with a ha
    rcases le_total 0 j with hj | hj
    · simp only [Ioc_eq_empty_of_le hj, sum_empty, sub_zero]
      exact hsplit (ha.trans (min_le_left _ _)) hj
    · simp only [Ioc_eq_empty_of_le hj, sum_empty, add_zero]
      exact (sub_eq_iff_eq_add).2 (hsplit (ha.trans (min_le_right _ _)) hj).symm
  · rw [← hlr]
    refine (hr.const_add l).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj
    simp [Ioc_eq_empty_of_le hj]

