/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.UniformSpace.Compact

/-!
# Shrinking sphere tests for spacetime sets

By the mean curvature flow shrinking law, a sphere about `c` passing through `x` at time `t`
has initial squared radius `dist x c ^ 2 + 2 * n * t`. Before extinction this tests only centres
distinct from `x`. Compactness of bounded pieces of the initial set allows passage to the
closure of the track, as in the construction of level set flow. At a non-isolated
point `x`, a further limit in the centre recovers the test at `c = x`.
-/

public section

namespace Set

open Topology

variable {E : Type*} {K : Set E} {W : Set (E × ℝ)} {n : ℕ}

section

variable [Dist E]

/-- Every shrinking sphere of dimension `n` meeting the track at positive time before
extinction must have met `K` initially. This tests only spherical barriers. -/
def AvoidsShrinkingSpheres (W : Set (E × ℝ)) (K : Set E) (n : ℕ) : Prop :=
  ∀ ⦃x t⦄, (x, t) ∈ W → 0 < t → ∀ c, x ≠ c →
    ∃ y ∈ K, dist y c ^ 2 = dist x c ^ 2 + 2 * n * t

/-- The distinct-centre tests characterizing spherical avoidance. -/
theorem avoidsShrinkingSpheres_iff :
    W.AvoidsShrinkingSpheres K n ↔
      ∀ ⦃x t⦄, (x, t) ∈ W → 0 < t → ∀ c, x ≠ c →
        ∃ y ∈ K, dist y c ^ 2 = dist x c ^ 2 + 2 * n * t :=
  Iff.rfl

/-- Restricting the track and enlarging the initial set preserve avoidance. -/
theorem AvoidsShrinkingSpheres.mono {W' : Set (E × ℝ)} {K' : Set E}
    (h : W.AvoidsShrinkingSpheres K n) (hW : W' ⊆ W) (hK : K ⊆ K') :
    W'.AvoidsShrinkingSpheres K' n := by
  intro x t hx ht c hc
  obtain ⟨y, hy, he⟩ := h (hW hx) ht c hc
  exact ⟨y, hK hy, he⟩

/-- A union of tracks passes the sphere tests exactly when each track does. -/
@[simp] theorem avoidsShrinkingSpheres_sUnion {S : Set (Set (E × ℝ))} :
    (⋃₀ S).AvoidsShrinkingSpheres K n ↔ ∀ W ∈ S, W.AvoidsShrinkingSpheres K n := by
  refine ⟨fun h _ hw => h.mono (subset_sUnion_of_mem hw) Subset.rfl, ?_⟩
  rintro h x t ⟨W, hw, hx⟩
  exact h W hw hx

end

variable [PseudoMetricSpace E]

private theorem isClosed_sphereTest
    (hK : ∀ c r, IsCompact (K ∩ Metric.closedBall c r)) (n : ℕ) :
    IsClosed {p : (E × ℝ) × E | ∃ y ∈ K,
      dist y p.2 ^ 2 = dist p.1.1 p.2 ^ 2 + 2 * n * p.1.2} := by
  have h : IsClosed {p : ((E × ℝ) × E) × E |
      dist p.2 p.1.2 ^ 2 = dist p.1.1.1 p.1.2 ^ 2 + 2 * n * p.1.1.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  let R (q : (E × ℝ) × E) := dist q.1.1 q.2 ^ 2 + 2 * n * q.1.2
  have hR : Continuous R := by
    unfold R
    fun_prop
  -- Nearby centres move by less than one and the squared radius grows by less than one.
  have hc := h.relPreimage_of_isCompact (hK p.2 (R p + 3))
  have hn := hc.isOpen_compl.mem_nhds (x := p) (by
    rintro ⟨y, hy, he⟩
    exact hp ⟨y, hy.1, he⟩)
  filter_upwards [hn, (isOpen_lt hR (continuous_const (y := R p + 1))).mem_nhds
    (x := p) (by simp),
    continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds p.2 zero_lt_one)]
      with q hq hr hd
  rintro ⟨y, hy, he⟩
  refine hq ⟨y, ⟨hy, ?_⟩, he⟩
  rw [Metric.mem_closedBall]
  rw [mem_preimage, Metric.mem_ball] at hd
  simp only [R] at hr ⊢
  nlinarith [dist_triangle y q.2 p.2, sq_nonneg (dist y q.2 - 1)]

/-- The sphere tests pass to the closed track if closed balls cut out compact pieces of `K`. -/
theorem AvoidsShrinkingSpheres.closure (h : W.AvoidsShrinkingSpheres K n)
    (hK : ∀ c r, IsCompact (K ∩ Metric.closedBall c r)) :
    (closure W).AvoidsShrinkingSpheres K n := by
  intro x t hx ht d hd
  -- If x and d are inseparable, allow nearby points to equal d and test at x instead.
  have ho : IsOpen {p : E × ℝ | 0 < p.2 ∧ (dist p.1 d = 0 → dist x d = 0)} := by
    have ht' : IsOpen {p : E × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    refine ht'.inter (t := {p : E × ℝ | dist p.1 d = 0 → dist x d = 0}) ?_
    by_cases hxd : dist x d = 0
    · simp [hxd]
    · simp only [hxd, imp_false]
      exact isOpen_ne_fun (continuous_fst.dist continuous_const) continuous_const
  refine closure_minimal ?_
    ((isClosed_sphereTest hK n).preimage (f := fun p => (p, d)) (by fun_prop))
    (ho.inter_closure (t := W) ⟨⟨ht, id⟩, hx⟩)
  rintro ⟨z, s⟩ ⟨⟨hs, hz⟩, hw⟩
  by_cases hzd : z = d
  · subst z
    have he (y : E) : dist y x = dist y d :=
      dist_congr_left (hz (dist_self d))
    simpa only [mem_preimage, mem_ofPred_eq, he] using h hw hs x hd.symm
  exact h hw hs d hzd

/-- When closed balls cut out compact pieces of `K`, even a sphere going extinct at a
positive-time point of the closed track with non-isolated spatial coordinate has an
initial contact. -/
theorem AvoidsShrinkingSpheres.exists_dist_sq (h : AvoidsShrinkingSpheres W K n)
    (hK : ∀ c r, IsCompact (K ∩ Metric.closedBall c r))
    {x : E} [Filter.NeBot (𝓝[≠] x)] {t : ℝ}
    (hx : (x, t) ∈ _root_.closure W) (ht : 0 < t) (c : E) :
    ∃ y ∈ K, dist y c ^ 2 = dist x c ^ 2 + 2 * n * t := by
  refine closure_minimal (s := {x}ᶜ) ?_
    ((isClosed_sphereTest hK n).preimage (f := fun d => ((x, t), d)) (by fun_prop))
    (dense_compl_singleton x c)
  exact fun d hd => h.closure hK hx ht d (Ne.symm hd)

/-- In a nontrivial space, a singleton initial set leaves no positive-time points
in the closed track when the sphere dimension satisfies `0 < n`. -/
theorem AvoidsShrinkingSpheres.notMem_closure_of_singleton [Nontrivial E] {p : E}
    (h : W.AvoidsShrinkingSpheres {p} n) (hn : 0 < n)
    {x : E} {t : ℝ} (ht : 0 < t) : (x, t) ∉ _root_.closure W := by
  intro hx
  have test := h.closure
    (fun _ _ => isCompact_singleton.inter_right Metric.isClosed_closedBall) hx ht
  simp only [mem_singleton_iff, exists_eq_left] at test
  by_cases hxp : x = p
  · obtain ⟨c, hc⟩ := exists_ne x
    have he := test c hc.symm
    rw [hxp] at he
    exact (ne_of_lt (lt_add_of_pos_right _ (by positivity))) he
  · have he := test p hxp
    rw [dist_self, zero_pow (by decide : 2 ≠ 0)] at he
    exact (ne_of_lt (by positivity : 0 < dist x p ^ 2 + 2 * n * t)) he

/-- For positive sphere dimension, at every positive time some initial point is missing
from the track if the initial
set is nonempty and bounded. No compactness or attainment of a maximum is needed. -/
theorem AvoidsShrinkingSpheres.exists_notMem_of_isBounded [Nontrivial E]
    (h : W.AvoidsShrinkingSpheres K n) (hK : Bornology.IsBounded K) (hne : K.Nonempty)
    (hn : 0 < n) {t : ℝ} (ht : 0 < t) : ∃ x ∈ K, (x, t) ∉ W := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, hc⟩ := exists_ne p
  -- Choose a near-maximal squared distance among points eligible for the test.
  let S := (fun x => dist x c ^ 2) '' (K \ {c})
  have hS : S.Nonempty := ⟨_, p, ⟨hp, hc.symm⟩, rfl⟩
  have hb : BddAbove S := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall c).mp hK
    refine ⟨r ^ 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp (hr hx.1)) 2
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hS
    (sub_lt_self (sSup S) (by positivity : 0 < 2 * (n : ℝ) * t))
  refine ⟨x, hx.1, fun hw => ?_⟩
  obtain ⟨y, hy, he⟩ := h hw ht c hx.2
  have hyc : y ≠ c := by
    rintro rfl
    rw [dist_self, zero_pow (by decide : 2 ≠ 0)] at he
    exact (ne_of_lt (by positivity)) he
  exact (not_lt_of_ge (le_csSup hb (show dist y c ^ 2 ∈ S from
    ⟨y, ⟨hy, hyc⟩, rfl⟩))) (he.symm ▸ sub_lt_iff_lt_add.mp hlt)

/-- A bounded static track passes the sphere tests precisely in the degenerate cases.
For positive dimension a nonempty static unit sphere fails at every positive time. -/
theorem avoidsShrinkingSpheres_prod_iff [Nontrivial E] (hK : Bornology.IsBounded K)
    {T : Set ℝ} :
    (K ×ˢ T).AvoidsShrinkingSpheres K n ↔ K = ∅ ∨ n = 0 ∨ T ⊆ Iic 0 := by
  constructor
  · intro h
    by_cases hk : K = ∅
    · exact Or.inl hk
    by_cases hn : n = 0
    · exact Or.inr (Or.inl hn)
    refine Or.inr (Or.inr fun t ht => le_of_not_gt fun hpos => ?_)
    obtain ⟨x, hx, hmiss⟩ := h.exists_notMem_of_isBounded hK
      (ne_empty_iff_nonempty.mp hk) (Nat.pos_of_ne_zero hn) hpos
    exact hmiss ⟨hx, ht⟩
  · rintro (rfl | rfl | hT) x t hx ht c _
    · exact False.elim hx.1
    · exact ⟨x, hx.1, by simp⟩
    · exact False.elim (ht.not_ge (hT hx.2))

end Set
