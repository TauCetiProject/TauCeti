/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Transverse
public import TauCeti.Geometry.Manifold.Morse.Stable.Pair
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Gluing the broken configurations of a Morse–Smale pair

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, and `X₀`, `X₁`
pseudo-gradients adapted to them, forming a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`). The intersections
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)` are the moduli spaces behind continuation maps between Morse complexes.
A limit of points of such an intersection breaks at most at the source or at the target
(`IsMorseSmalePair.exists_mem_unstableSet_inter_stableSet_of_mem_closure`), into a configuration
of one of two kinds:

* **at the source**: a trajectory of `X₀` from `p` to a critical point `a` of `f₀`, followed by a
  point `y` of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`;
* **at the target**: a point `y` of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)` for a critical point `b` of `f₁`,
  followed by a trajectory of `X₁` from `b` to `r`.

This file proves the converse, the gluing step: every such configuration is a limit of points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, along orbits following the broken trajectory. This includes the
configurations in which `y` is the critical point `a` (or `b`) itself, which occur for instance
when `X₀ = X₁` and `a = r` (or `b = p`). At the source, `W^s_{X₁}(r)` is a
set flattened near `y` and transverse there to `W^u_{X₀}(a)`, by the Morse–Smale condition of the
pair, so the gluing of `X₀` into a transverse set applies
(`IsMorseSmale.exists_mem_unstableSet_inter_flow_mem_of_isSliceChart`), whether or not `y = a`.
At the target, reversing both fields turns the configuration into one breaking at the source for
the Morse–Smale pair `(-X₁, -X₀)` (`IsMorseSmalePair.neg`).

Gluing one break at a time, the same holds for configurations broken any number of times at both
ends, with no condition on the Morse indices
(`IsMorseSmalePair.exists_mem_unstableSet_inter_stableSet_forall_flow_mem`): a chain of
trajectories of `X₀` from `p` to `a`, a point `y` of `W^u_{X₀}(a) ∩ W^s_{X₁}(b)` and a chain of
trajectories of `X₁` from `b` to `r` are approximated by points of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`
near `y` whose orbits under both flows pass near the components of the chains. The breaks at the
target are glued first, the last one first, and then those at the source to the result; a point
close enough to an already glued one passes near the same components at the same times, since the
flows at fixed times are continuous.

When `ind p = ind r + 1`, the intersection is one-dimensional and these configurations are the
two kinds of ends that pair up in the proof that a continuation map is a chain map
(`IsMorseSmalePair.closure_unstableSet_inter_stableSet_subset`). Each of them, including those
with `y` the critical point where it breaks, is then an endpoint: recording a point `x` of the
intersection by
`x` together with the point of its `X₀`-orbit on the level of a point `a₁` of the trajectory from
`p` to `a`, a configuration breaking at the source has a neighbourhood among these records
homeomorphic to a half-open interval `[0, δ)` (`IsMorseSmalePair.exists_homeomorph_Ico_of_source`,
the case of a stable manifold of `IsMorseSmale.exists_homeomorph_Ico_of_isSliceChart`), and
likewise at the target with the `X₁`-orbits (`IsMorseSmalePair.exists_homeomorph_Ico_of_target`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`:

* `exists_mem_unstableSet_inter_stableSet_flow_mem_of_source`,
  `mem_closure_unstableSet_inter_stableSet_of_source`: a configuration breaking at the source is
  a limit of points of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, whose `X₀`-orbits pass near the trajectory of
  `X₀`.
* `exists_mem_unstableSet_inter_stableSet_flow_mem_of_target`,
  `mem_closure_unstableSet_inter_stableSet_of_target`: a configuration breaking at the target is
  a limit of points of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, whose `X₁`-orbits pass near the trajectory of
  `X₁`.
* `exists_mem_unstableSet_inter_stableSet_forall_flow_mem_of_source`,
  `exists_mem_unstableSet_inter_stableSet_forall_flow_mem_of_target`: the same for a chain of
  breaks at the source, respectively at the target.
* `exists_mem_unstableSet_inter_stableSet_forall_flow_mem`, `exists_seq_tendsto_broken`: a
  configuration broken any number of times at the source and at the target is a limit of points
  of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` whose orbits pass near all its components.
* `exists_homeomorph_Ico_of_source`, `exists_homeomorph_Ico_of_target`: for `ind p = ind r + 1`,
  a configuration breaking at the source or at the target, possibly at the critical point where it
  breaks (`y = a`, respectively `y = b`), is an endpoint of the compactified one-dimensional
  intersection.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the continuation map is a chain map, by counting the
  ends of the one-dimensional moduli spaces of continuation trajectories).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories) and Chapter 6 (invariance of Morse homology by
  continuation).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p r a b a₁ a₂ y : M}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- **Gluing at the source.** Let `(X₀, X₁)` be a Morse–Smale pair with `X₀` Morse–Smale, `a₁` a
point of a trajectory of `X₀` from `p` to a critical point `a ≠ p`, and `y` a point of
`W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, possibly `a` itself. For all neighbourhoods `N₁` of `a₁` and `N` of
`y`, some point of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` lies in `N` and its `X₀`-orbit passes through
`N₁`. -/
theorem exists_mem_unstableSet_inter_stableSet_flow_mem_of_source
    (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : p ≠ a) (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r) {N₁ N : Set M}
    (hN₁ : N₁ ∈ 𝓝 a₁) (hN : N ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r, w ∈ N ∧ ∃ s : ℝ, hX₀.flow s w ∈ N₁ := by
  -- `W^s_{X₁}(r)` is flattened near `y` and, by the pair condition, transverse to `W^u_{X₀}(a)`.
  obtain ⟨L, φ, -, hyφ, hφ, hS⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hy.2) hy.2
  exact h₀.exists_mem_unstableSet_inter_flow_mem_of_isSliceChart hf₀ hpa ha₁ hy.1 hφ hS hyφ
    hy.2 (by rw [sup_comm]; exact h.span_mtangentConeAt_sup_eq_top hy) hN₁ hN

/-- **Configurations breaking at the source are limits.** Let `(X₀, X₁)` be a Morse–Smale pair
with `X₀` Morse–Smale. If a trajectory of `X₀` runs from `p` to a critical point `a ≠ p`, then
every point `y` of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, `a` included, lies in the closure of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`. -/
theorem mem_closure_unstableSet_inter_stableSet_of_source (h : IsMorseSmalePair hX₀ hX₁)
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hpa : p ≠ a)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r) :
    y ∈ closure (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) := by
  refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
  obtain ⟨w, hw, hwN, -⟩ :=
    h.exists_mem_unstableSet_inter_stableSet_flow_mem_of_source h₀ hf₀ hpa ha₁ hy
      Filter.univ_mem hN
  exact ⟨w, hwN, hw⟩

/-- **Gluing at the target.** Let `(X₀, X₁)` be a Morse–Smale pair with `X₁` Morse–Smale, `a₂` a
point of a trajectory of `X₁` from a critical point `b` to `r ≠ b`, and `y` a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(b)`, possibly `b` itself. For all neighbourhoods `N₂` of `a₂` and `N` of
`y`, some point of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` lies in `N` and its `X₁`-orbit passes through
`N₂`. -/
theorem exists_mem_unstableSet_inter_stableSet_flow_mem_of_target
    (h : IsMorseSmalePair hX₀ hX₁) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hbr : b ≠ r)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b) {N₂ N : Set M}
    (hN₂ : N₂ ∈ 𝓝 a₂) (hN : N ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r, w ∈ N ∧ ∃ s : ℝ, hX₁.flow s w ∈ N₂ := by
  -- Reversing both fields, the configuration breaks at the source for the pair `(-X₁, -X₀)`.
  have hrev := (h.neg hf₀ hf₁).exists_mem_unstableSet_inter_stableSet_flow_mem_of_source
    (h₁.neg hf₁) hf₁.neg hbr.symm (a₁ := a₂) (y := y) (r := p)
    (hX₁.unstableSet_inter_stableSet_eq_neg hX₁ hf₁ hf₁ b r ▸ ha₂)
    (hX₀.unstableSet_inter_stableSet_eq_neg hX₁ hf₀ hf₁ p b ▸ hy) hN₂ hN
  rw [← hX₀.unstableSet_inter_stableSet_eq_neg hX₁ hf₀ hf₁] at hrev
  obtain ⟨w, hw, hwN, s, hs⟩ := hrev
  exact ⟨w, hw, hwN, -s, by rwa [hX₁.neg_flow hf₁, Flow.reverse_apply] at hs⟩

/-- **Configurations breaking at the target are limits.** Let `(X₀, X₁)` be a Morse–Smale pair
with `X₁` Morse–Smale. If a trajectory of `X₁` runs from a critical point `b` to `r ≠ b`, then
every point `y` of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)`, `b` included, lies in the closure of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`. -/
theorem mem_closure_unstableSet_inter_stableSet_of_target (h : IsMorseSmalePair hX₀ hX₁)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hbr : b ≠ r)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b) :
    y ∈ closure (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) := by
  refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
  obtain ⟨w, hw, hwN, -⟩ :=
    h.exists_mem_unstableSet_inter_stableSet_flow_mem_of_target h₁ hf₀ hf₁ hbr ha₂ hy
      Filter.univ_mem hN
  exact ⟨w, hwN, hw⟩

/-- **Half-open charts at the source.** Let `(X₀, X₁)` be a Morse–Smale pair with `X₀`
Morse–Smale, `a₁` a point of a trajectory of `X₀` from `p` to a critical point `a` with
`ind p = ind a + 1`, and `y` a point of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, possibly `a` itself, where
`ind a = ind r`.
Record a point `x` of the one-dimensional intersection `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` by the pair
`(w, x)`, where `w` is the point of its `X₀`-orbit on the level of `a₁`, and the configuration
breaking at the source by `(a₁, y)`. Then `(a₁, y)` has a neighbourhood among these pairs
homeomorphic to a half-open interval `[0, δ)`, with `(a₁, y)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_source (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r) :
    ∃ (N : Set (M × M)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × M) = (a₁, y) ∧
      N ⊆ insert (a₁, y) {w | w.2 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
        f₀ w.1 = f₀ a₁ ∧ ∃ t, hX₀.flow t w.1 = w.2} ∧
      N ∈ 𝓝[insert (a₁, y) {w | w.2 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
        f₀ w.1 = f₀ a₁ ∧ ∃ t, hX₀.flow t w.1 = w.2}] (a₁, y) := by
  -- `W^s_{X₁}(r)` is flattened near `y`, of dimension `n - ind a`, and transverse to `W^u_{X₀}(a)`.
  obtain ⟨L, φ, hL, hyφ, hφ, hS⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hy.2) hy.2
  exact h₀.exists_homeomorph_Ico_of_isSliceChart hf₀ hpa ha₁ hy.1 hφ hS hyφ hy.2
    (by rw [har]; exact hL) (by rw [sup_comm]; exact h.span_mtangentConeAt_sup_eq_top hy)

/-- **Half-open charts at the target.** Let `(X₀, X₁)` be a Morse–Smale pair with `X₁`
Morse–Smale, `a₂` a point of a trajectory of `X₁` from a critical point `b` to `r` with
`ind b = ind r + 1`, and `y` a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)`, possibly `b` itself, where
`ind p = ind b`.
Record a point `x` of the one-dimensional intersection `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` by the pair
`(w, x)`, where `w` is the point of its `X₁`-orbit on the level of `a₂`, and the configuration
breaking at the target by `(a₂, y)`. Then `(a₂, y)` has a neighbourhood among these pairs
homeomorphic to a half-open interval `[0, δ)`, with `(a₂, y)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_target (h : IsMorseSmalePair hX₀ hX₁) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b) :
    ∃ (N : Set (M × M)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × M) = (a₂, y) ∧
      N ⊆ insert (a₂, y) {w | w.2 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
        f₁ w.1 = f₁ a₂ ∧ ∃ t, hX₁.flow t w.1 = w.2} ∧
      N ∈ 𝓝[insert (a₂, y) {w | w.2 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
        f₁ w.1 = f₁ a₂ ∧ ∃ t, hX₁.flow t w.1 = w.2}] (a₂, y) := by
  -- Reversing both fields, the configuration breaks at the source for the pair `(-X₁, -X₀)`,
  -- with the Morse indices `n - ind` of `-f₁` and `-f₀`.
  have hb := hf₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX₁.mfderiv_eq_zero_of_mem_stableSet hy.2)
  have hr := hf₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX₁.mfderiv_eq_zero_of_mem_stableSet ha₂.2)
  have hp := hf₀.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX₀.mfderiv_eq_zero_of_mem_unstableSet hy.1)
  have hset : {w : M × M | w.2 ∈ (hX₁.neg hf₁).flow.unstableSet r ∩
      (hX₀.neg hf₀).flow.stableSet p ∧ (-f₁) w.1 = (-f₁) a₂ ∧
        ∃ t, (hX₁.neg hf₁).flow t w.1 = w.2} =
      {w | w.2 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
        f₁ w.1 = f₁ a₂ ∧ ∃ t, hX₁.flow t w.1 = w.2} := by
    ext w
    rw [mem_ofPred_eq, mem_ofPred_eq, ← hX₀.unstableSet_inter_stableSet_eq_neg hX₁ hf₀ hf₁,
      hX₁.neg_flow hf₁, Pi.neg_apply, Pi.neg_apply, neg_inj]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨-t, ?_⟩⟩
    · rwa [Flow.reverse_apply] at ht
    · rwa [Flow.reverse_apply, neg_neg]
  rw [← hset]
  exact (h.neg hf₀ hf₁).exists_homeomorph_Ico_of_source (h₁.neg hf₁) hf₁.neg
    (hb.manifoldMorseIndex_neg_eq_add_one_of_eq_add_one hr hbr)
    (by have := hb.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
        have := hp.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
        omega)
    (hX₁.unstableSet_inter_stableSet_eq_neg hX₁ hf₁ hf₁ b r ▸ ha₂)
    (hX₀.unstableSet_inter_stableSet_eq_neg hX₁ hf₀ hf₁ p b ▸ hy)

/-! ### Gluing chains of breaks -/

section Chain

open Filter

/-- **Gluing a chain at the source.** Let `(X₀, X₁)` be a Morse–Smale pair with `X₀` Morse–Smale,
`x 0, …, x k` a chain of critical points of `f₀`, consecutive ones distinct, with a point `z j` of a
trajectory of `X₀` from `x j` to `x (j + 1)` for each `j`, and `y` a point of
`W^u_{X₀}(x k) ∩ W^s_{X₁}(r)`, possibly `x k` itself. For all neighbourhoods `N j` of the points
`z j` and `U` of `y`, some point of `W^u_{X₀}(x 0) ∩ W^s_{X₁}(r)` lies in `U` and its `X₀`-orbit
passes through every `N j`. The breaks are glued one at a time, the last one first. -/
theorem exists_mem_unstableSet_inter_stableSet_forall_flow_mem_of_source
    (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX₀.flow.unstableSet (x j.castSucc) ∩ hX₀.flow.stableSet (x j.succ))
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩ hX₁.flow.stableSet r)
    {N : Fin k → Set M} (hN : ∀ j, N j ∈ 𝓝 (z j)) {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet (x 0) ∩ hX₁.flow.stableSet r, w ∈ U ∧
      ∃ s : Fin k → ℝ, ∀ j, hX₀.flow (s j) w ∈ N j := by
  induction k generalizing y U with
  | zero => exact ⟨y, hy, mem_of_mem_nhds hU, Fin.elim0, fun j ↦ j.elim0⟩
  | succ k ih =>
    -- Glue the tail `z 1, …, z (k + 1)`, from `x 1`, to `y`, through the interiors of the
    -- neighbourhoods.
    obtain ⟨w', hw', hw'U, s', hs'⟩ := ih (x := fun j ↦ x j.succ) (z := fun j ↦ z j.succ)
      (N := fun j ↦ interior (N j.succ)) (fun j ↦ by simpa using hxne j.succ)
      (fun j ↦ by simpa using hz j.succ) (by simpa using hy)
      (fun j ↦ interior_mem_nhds.2 (hN j.succ)) (interior_mem_nhds.2 hU)
    -- Points close enough to `w'` lie in `U` and pass through the same neighbourhoods at the same
    -- times.
    have hO : interior U ∩ ⋂ j, hX₀.flow (s' j) ⁻¹' interior (N j.succ) ∈ 𝓝 w' :=
      (isOpen_interior.inter (isOpen_iInter_of_finite fun j ↦ isOpen_interior.preimage
        (hX₀.flow.continuous_toFun (s' j)))).mem_nhds ⟨hw'U, mem_iInter.2 hs'⟩
    -- Glue the first component `z 0` to `w'` at `x 1`.
    obtain ⟨w, hw, hwO, σ, hσ⟩ :=
      h.exists_mem_unstableSet_inter_stableSet_flow_mem_of_source h₀ hf₀ (hxne 0) (hz 0) hw'
        (hN 0) hO
    refine ⟨w, by simpa using hw, interior_subset hwO.1, Fin.cases σ s', fun j ↦ ?_⟩
    induction j using Fin.cases with
    | zero => simpa using hσ
    | succ j => simpa using interior_subset (mem_iInter.1 hwO.2 j)

/-- **Gluing a chain at the target.** Let `(X₀, X₁)` be a Morse–Smale pair with `X₁` Morse–Smale,
and `x 0, …, x l` a chain of critical points of `f₁`, consecutive ones distinct, indexed from its
end: for each `j` a point `z j` lies on a trajectory of `X₁` from `x (j + 1)` to `x j`. Let `y` be
a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(x l)`, possibly `x l` itself. For all neighbourhoods `N j` of
the points `z j` and `U` of `y`, some point of `W^u_{X₀}(p) ∩ W^s_{X₁}(x 0)` lies in `U` and its
`X₁`-orbit passes through every `N j`. The chain is indexed from `x 0` as the chain of a broken
half-trajectory of `-X₁` leaving `x 0`. -/
theorem exists_mem_unstableSet_inter_stableSet_forall_flow_mem_of_target
    (h : IsMorseSmalePair hX₀ hX₁) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {l : ℕ} {x : Fin (l + 1) → M} {z : Fin l → M}
    (hxne : ∀ j : Fin l, x j.succ ≠ x j.castSucc)
    (hz : ∀ j : Fin l, z j ∈ hX₁.flow.unstableSet (x j.succ) ∩ hX₁.flow.stableSet (x j.castSucc))
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet (x (Fin.last l)))
    {N : Fin l → Set M} (hN : ∀ j, N j ∈ 𝓝 (z j)) {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet (x 0), w ∈ U ∧
      ∃ s : Fin l → ℝ, ∀ j, hX₁.flow (s j) w ∈ N j := by
  induction l generalizing y U with
  | zero => exact ⟨y, hy, mem_of_mem_nhds hU, Fin.elim0, fun j ↦ j.elim0⟩
  | succ l ih =>
    -- Glue `y` to the components `z 1, …, z (l + 1)`, which run to `x 1`, through the interiors of
    -- the neighbourhoods.
    obtain ⟨w', hw', hw'U, s', hs'⟩ := ih (x := fun j ↦ x j.succ) (z := fun j ↦ z j.succ)
      (N := fun j ↦ interior (N j.succ)) (fun j ↦ by simpa using hxne j.succ)
      (fun j ↦ by simpa using hz j.succ) (by simpa using hy)
      (fun j ↦ interior_mem_nhds.2 (hN j.succ)) (interior_mem_nhds.2 hU)
    -- Points close enough to `w'` lie in `U` and pass through the same neighbourhoods at the same
    -- times.
    have hO : interior U ∩ ⋂ j, hX₁.flow (s' j) ⁻¹' interior (N j.succ) ∈ 𝓝 w' :=
      (isOpen_interior.inter (isOpen_iInter_of_finite fun j ↦ isOpen_interior.preimage
        (hX₁.flow.continuous_toFun (s' j)))).mem_nhds ⟨hw'U, mem_iInter.2 hs'⟩
    -- Glue `w'` to the last component `z 0`, from `x 1` to `x 0`.
    obtain ⟨w, hw, hwO, σ, hσ⟩ :=
      h.exists_mem_unstableSet_inter_stableSet_flow_mem_of_target h₁ hf₀ hf₁ (hxne 0) (hz 0) hw'
        (hN 0) hO
    refine ⟨w, by simpa using hw, interior_subset hwO.1, Fin.cases σ s', fun j ↦ ?_⟩
    induction j using Fin.cases with
    | zero => simpa using hσ
    | succ j => simpa using interior_subset (mem_iInter.1 hwO.2 j)

/-- **Configurations broken at the source and at the target are limits.** Let `(X₀, X₁)` be a
Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse functions. Let `x 0, …, x k` be
a chain of critical points of `f₀` joined by trajectories of `X₀` through points `z j`, from `x j`
to `x (j + 1)`, and `x' 0, …, x' l` a chain of critical points of `f₁` joined by trajectories of
`X₁` through points `z' j`, from `x' (j + 1)` to `x' j`, consecutive points of each chain distinct,
and let `y` be a point of `W^u_{X₀}(x k) ∩ W^s_{X₁}(x' l)`. For all neighbourhoods `N j` of the
`z j`, `N' j` of the `z' j` and `U` of `y`, some point of `W^u_{X₀}(x 0) ∩ W^s_{X₁}(x' 0)` lies in
`U`, its `X₀`-orbit passes through every `N j` and its `X₁`-orbit through every `N' j`. There is no
condition on the Morse indices. -/
theorem exists_mem_unstableSet_inter_stableSet_forall_flow_mem (h : IsMorseSmalePair hX₀ hX₁)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {k l : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX₀.flow.unstableSet (x j.castSucc) ∩ hX₀.flow.stableSet (x j.succ))
    {x' : Fin (l + 1) → M} {z' : Fin l → M} (hxne' : ∀ j : Fin l, x' j.succ ≠ x' j.castSucc)
    (hz' : ∀ j : Fin l,
      z' j ∈ hX₁.flow.unstableSet (x' j.succ) ∩ hX₁.flow.stableSet (x' j.castSucc))
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩ hX₁.flow.stableSet (x' (Fin.last l)))
    {N : Fin k → Set M} (hN : ∀ j, N j ∈ 𝓝 (z j)) {N' : Fin l → Set M}
    (hN' : ∀ j, N' j ∈ 𝓝 (z' j)) {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet (x 0) ∩ hX₁.flow.stableSet (x' 0), w ∈ U ∧
      (∃ s : Fin k → ℝ, ∀ j, hX₀.flow (s j) w ∈ N j) ∧
        ∃ s' : Fin l → ℝ, ∀ j, hX₁.flow (s' j) w ∈ N' j := by
  -- Glue the chain at the target first, through the interiors of the neighbourhoods.
  obtain ⟨w', hw', hw'U, s', hs'⟩ :=
    h.exists_mem_unstableSet_inter_stableSet_forall_flow_mem_of_target h₁ hf₀ hf₁ hxne' hz' hy
      (fun j ↦ interior_mem_nhds.2 (hN' j)) (interior_mem_nhds.2 hU)
  -- Points close enough to `w'` lie in `U` and their `X₁`-orbits pass through the same
  -- neighbourhoods at the same times.
  have hO : interior U ∩ ⋂ j, hX₁.flow (s' j) ⁻¹' interior (N' j) ∈ 𝓝 w' :=
    (isOpen_interior.inter (isOpen_iInter_of_finite fun j ↦ isOpen_interior.preimage
      (hX₁.flow.continuous_toFun (s' j)))).mem_nhds ⟨hw'U, mem_iInter.2 hs'⟩
  -- Then glue the chain at the source to `w'`.
  obtain ⟨w, hw, hwO, s, hs⟩ :=
    h.exists_mem_unstableSet_inter_stableSet_forall_flow_mem_of_source h₀ hf₀ hxne hz hw' hN hO
  exact ⟨w, hw, interior_subset hwO.1, ⟨s, hs⟩, s',
    fun j ↦ interior_subset (mem_iInter.1 hwO.2 j)⟩

/-- **Configurations broken at the source and at the target are limits of sequences.** Under the
hypotheses of `IsMorseSmalePair.exists_mem_unstableSet_inter_stableSet_forall_flow_mem`, there are
points `w n` of `W^u_{X₀}(x 0) ∩ W^s_{X₁}(x' 0)` tending to `y`, and times `s j n` and `s' j n`,
such that `flow_{X₀} (s j n) (w n)` tends to `z j` and `flow_{X₁} (s' j n) (w n)` tends to `z' j`
for each `j`. -/
theorem exists_seq_tendsto_broken (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {k l : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX₀.flow.unstableSet (x j.castSucc) ∩ hX₀.flow.stableSet (x j.succ))
    {x' : Fin (l + 1) → M} {z' : Fin l → M} (hxne' : ∀ j : Fin l, x' j.succ ≠ x' j.castSucc)
    (hz' : ∀ j : Fin l,
      z' j ∈ hX₁.flow.unstableSet (x' j.succ) ∩ hX₁.flow.stableSet (x' j.castSucc))
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩ hX₁.flow.stableSet (x' (Fin.last l))) :
    ∃ (w : ℕ → M) (s : Fin k → ℕ → ℝ) (s' : Fin l → ℕ → ℝ),
      (∀ n, w n ∈ hX₀.flow.unstableSet (x 0) ∩ hX₁.flow.stableSet (x' 0)) ∧
      Tendsto w atTop (𝓝 y) ∧
      (∀ j, Tendsto (fun n ↦ hX₀.flow (s j n) (w n)) atTop (𝓝 (z j))) ∧
      ∀ j, Tendsto (fun n ↦ hX₁.flow (s' j n) (w n)) atTop (𝓝 (z' j)) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  choose B hB using fun j ↦ (𝓝 (z j)).exists_antitone_basis
  choose B' hB' using fun j ↦ (𝓝 (z' j)).exists_antitone_basis
  obtain ⟨C, hC⟩ := (𝓝 y).exists_antitone_basis
  choose w hw hwC hss using fun n ↦
    h.exists_mem_unstableSet_inter_stableSet_forall_flow_mem h₀ h₁ hf₀ hf₁ hxne hz hxne' hz' hy
      (N := fun j ↦ B j n) (fun j ↦ (hB j).mem n) (N' := fun j ↦ B' j n) (fun j ↦ (hB' j).mem n)
      (hC.mem n)
  choose s hs using fun n ↦ (hss n).1
  choose s' hs' using fun n ↦ (hss n).2
  exact ⟨w, fun j n ↦ s n j, fun j n ↦ s' n j, hw, hC.tendsto hwC,
    fun j ↦ (hB j).tendsto fun n ↦ hs n j, fun j ↦ (hB' j).tendsto fun n ↦ hs' n j⟩

end Chain

end IsMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
