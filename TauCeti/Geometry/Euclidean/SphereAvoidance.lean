/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Shrinking sphere tests for spacetime sets

A sphere about `c` passing through `x` at time `t` has initial squared radius
`dist x c ^ 2 + 2 * n * t`. Before extinction this tests only centres distinct from
`x`. Compact initial data allow passage both to the closure of the track (as in
the construction of level set flow) and to the missing centre.
-/

public section

namespace TauCeti

open Set Topology

variable {E : Type*} [MetricSpace E] {K : Set E} {W : Set (E × ℝ)} {n : ℕ}

/-- Every shrinking sphere of dimension `n` meeting the track at positive time before
extinction must have met `K` initially. This tests only spherical barriers. -/
def AvoidsShrinkingSpheres (W : Set (E × ℝ)) (K : Set E) (n : ℕ) : Prop :=
  ∀ ⦃x t⦄, (x, t) ∈ W → 0 < t → ∀ c, x ≠ c →
    ∃ y ∈ K, dist y c ^ 2 = dist x c ^ 2 + 2 * n * t

private theorem isClosed_sphereTest (hK : IsCompact K) (n : ℕ) :
    IsClosed {p : (E × ℝ) × E | ∃ y ∈ K,
      dist y p.2 ^ 2 = dist p.1.1 p.2 ^ 2 + 2 * n * p.1.2} := by
  let := isCompact_iff_compactSpace.mp hK
  have h : IsClosed {p : ((E × ℝ) × E) × K |
      dist p.2.val p.1.2 ^ 2 = dist p.1.1.1 p.1.2 ^ 2 + 2 * n * p.1.1.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext
  simp [Subtype.exists]

/-- For compact initial data, even a sphere going extinct at a positive-time point
of the closed track has an initial contact. -/
theorem AvoidsShrinkingSpheres.exists_dist_sq (h : AvoidsShrinkingSpheres W K n)
    (hK : IsCompact K) {x : E} [Filter.NeBot (𝓝[≠] x)] {t : ℝ}
    (hx : (x, t) ∈ closure W) (ht : 0 < t) (c : E) :
    ∃ y ∈ K, dist y c ^ 2 = dist x c ^ 2 + 2 * n * t := by
  refine closure_minimal (s := {x}ᶜ) ?_
    ((isClosed_sphereTest hK n).preimage (f := fun d => ((x, t), d)) (by fun_prop))
    (dense_compl_singleton x c)
  intro d hd
  have ho : IsOpen {p : E × ℝ | 0 < p.2 ∧ p.1 ≠ d} :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_const)
  refine closure_minimal ?_
    ((isClosed_sphereTest hK n).preimage (f := fun p => (p, d)) (by fun_prop))
    (ho.inter_closure (t := W) ⟨⟨ht, Ne.symm hd⟩, hx⟩)
  rintro ⟨z, s⟩ ⟨⟨hs, hz⟩, hw⟩
  exact h hw hs d hz

/-- A point as initial data leaves no positive-time points in the closed track
at non-isolated locations. -/
theorem AvoidsShrinkingSpheres.notMem_closure_singleton {p : E}
    (h : AvoidsShrinkingSpheres W {p} n) (hn : 0 < n)
    {x : E} [Filter.NeBot (𝓝[≠] x)] {t : ℝ} (ht : 0 < t) : (x, t) ∉ closure W := by
  intro hx
  obtain ⟨y, hy, he⟩ := h.exists_dist_sq isCompact_singleton hx ht p
  rw [Set.mem_singleton_iff.mp hy, dist_self, zero_pow (by decide : 2 ≠ 0)] at he
  exact (ne_of_lt (by positivity : 0 < dist x p ^ 2 + 2 * n * t)) he

end TauCeti
