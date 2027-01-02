/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Basic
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

/-- A positive-time point of the closed track, paired with a centre in the closure of the
points distinct from it, is a limit of positive-time points of the track paired with
centres distinct from them. Thus closed conditions on such pairs pass to the closed track,
including at `d = x` when `x` is non-isolated. -/
theorem mem_closure_pos_ne_of_mem_closure [TopologicalSpace E] [R0Space E] {x d : E} {t : ℝ}
    (hx : (x, t) ∈ closure W) (ht : 0 < t) (hd : d ∈ closure {x}ᶜ) :
    ((x, t), d) ∈ closure {q : (E × ℝ) × E | q.1 ∈ W ∧ 0 < q.1.2 ∧ q.1.1 ≠ q.2} := by
  refine closure_minimal (t := {c | ((x, t), c) ∈ closure _}) (fun c hc => ?_)
    (isClosed_closure.preimage (by fun_prop)) hd
  rw [mem_ofPred_eq, mem_closure_iff_nhds]
  intro u hu
  obtain ⟨v, hv, w, hw, hvw⟩ := mem_nhds_prod_iff.mp hu
  have hpos : ∀ᶠ p : E × ℝ in 𝓝 (x, t), 0 < p.2 :=
    continuous_snd.continuousAt.eventually_const_lt ht
  have hsep : ∀ᶠ p : E × ℝ in 𝓝 (x, t), p.1 = c → c ⤳ x := by
    by_cases h : c ⤳ x
    · simp [h]
    obtain ⟨a, ha, hca⟩ := Filter.not_le.mp (mt specializes_iff_pure.mpr h)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds ha] with p hp hpc
    exact (hca (Filter.mem_pure.mpr (hpc ▸ hp))).elim
  obtain ⟨⟨z, s⟩, ⟨hz, hs, hzs⟩, hW⟩ :=
    mem_closure_iff_nhds.mp hx _ (Filter.inter_mem hv (hpos.and hsep))
  by_cases hzc : z = c
  · -- A track point at the centre `c` forces `x` to be inseparable from `c`; use centre `x`.
    have hxw : x ∈ w := mem_of_mem_nhds ((hzs hzc).symm.nhds_le_nhds hw)
    exact ⟨((z, s), x), hvw ⟨hz, hxw⟩, hW, hs, hzc.trans_ne hc⟩
  exact ⟨((z, s), c), hvw ⟨hz, mem_of_mem_nhds hw⟩, hW, hs, hzc⟩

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
  refine closure_minimal ?_ (isClosed_sphereTest hK n)
    (mem_closure_pos_ne_of_mem_closure hx ht (subset_closure hd.symm))
  exact fun _ ⟨hq, hs, hne⟩ => h hq hs _ hne

/-- When closed balls cut out compact pieces of `K`, even a sphere going extinct at a
positive-time point of the closed track with non-isolated spatial coordinate has an
initial contact. -/
theorem AvoidsShrinkingSpheres.exists_dist_sq (h : AvoidsShrinkingSpheres W K n)
    (hK : ∀ c r, IsCompact (K ∩ Metric.closedBall c r))
    {x : E} [Filter.NeBot (𝓝[≠] x)] {t : ℝ}
    (hx : (x, t) ∈ _root_.closure W) (ht : 0 < t) (c : E) :
    ∃ y ∈ K, dist y c ^ 2 = dist x c ^ 2 + 2 * n * t := by
  refine closure_minimal ?_ (isClosed_sphereTest hK n)
    (mem_closure_pos_ne_of_mem_closure hx ht (dense_compl_singleton x c))
  exact fun _ ⟨hq, hs, hne⟩ => h hq hs _ hne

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

end Set
