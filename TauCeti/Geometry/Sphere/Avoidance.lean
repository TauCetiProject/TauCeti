/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Shrinking sphere tests for spacetime sets

A sphere about `c` passing through `x` at time `t` has initial squared radius
`dist x c ^ 2 + 2 * n * t`. Before extinction this tests only centres distinct from
`x`. Compact initial data allow passage to the closure of the track, as in
the construction of level set flow. At a non-isolated point `x`, a further limit
in the centre recovers the test at `c = x`.
-/

public section

namespace Set

open Topology

variable {E : Type*} [MetricSpace E] {K : Set E} {W : Set (E × ℝ)} {n : ℕ}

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

private theorem isClosed_sphereTest (hK : IsCompact K) (n : ℕ) :
    IsClosed {p : (E × ℝ) × E | ∃ y ∈ K,
      dist y p.2 ^ 2 = dist p.1.1 p.2 ^ 2 + 2 * n * p.1.2} := by
  have h : IsClosed {p : ((E × ℝ) × E) × E |
      dist p.2 p.1.2 ^ 2 = dist p.1.1.1 p.1.2 ^ 2 + 2 * n * p.1.1.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact h.relPreimage_of_isCompact hK

/-- For compact initial data the distinct-centre tests pass to the closed track. -/
theorem AvoidsShrinkingSpheres.closure (h : W.AvoidsShrinkingSpheres K n)
    (hK : IsCompact K) : (closure W).AvoidsShrinkingSpheres K n := by
  intro x t hx ht d hd
  have ho : IsOpen {p : E × ℝ | 0 < p.2 ∧ p.1 ≠ d} :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_const)
  refine closure_minimal ?_
    ((isClosed_sphereTest hK n).preimage (f := fun p => (p, d)) (by fun_prop))
    (ho.inter_closure (t := W) ⟨⟨ht, hd⟩, hx⟩)
  rintro ⟨z, s⟩ ⟨⟨hs, hz⟩, hw⟩
  exact h hw hs d hz

/-- For compact initial data, even a sphere going extinct at a positive-time point
of the closed track with non-isolated spatial coordinate has an initial contact. -/
theorem AvoidsShrinkingSpheres.exists_dist_sq (h : AvoidsShrinkingSpheres W K n)
    (hK : IsCompact K) {x : E} [Filter.NeBot (𝓝[≠] x)] {t : ℝ}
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
  have test := h.closure isCompact_singleton hx ht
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
