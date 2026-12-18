/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Broken
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.Morse.Prod
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Pair.Prod
import TauCeti.Geometry.Manifold.TangentCone.Graph
import TauCeti.Geometry.Manifold.TangentCone.Prod
import TauCeti.LinearAlgebra.Prod.Graph

/-!
# Gluing the broken configurations of a Morse–Smale map

Let `f₀` be a Morse function on a compact boundaryless manifold `M`, `f₁` one on `M'`, `X₀` and
`X₁` Morse–Smale pseudo-gradients adapted to them, and `φ : M → M'` a smooth map which is
Morse–Smale for `(X₀, X₁)` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). The intersections
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` are the moduli spaces behind the continuation map along `φ`, and
the direct map of Barraud, Damian, Humilière and Oancea, Chapter 6. A limit of their points breaks
at the source, along trajectories of `X₀` leaving `p`, or at the target, along trajectories of `X₁`
arriving at `r`. This file proves the converse, the gluing step, which for the identity of `M` is
`TauCeti.Geometry.Manifold.Morse.Gluing.Pair`.

For the identity, a break at the target turns into a break at the source by reversing both fields.
Along a general map there is no such symmetry, and the proof instead reads both breaks at once in
the product `M × M'`. The product field `(X₀, -X₁)` (`TauCeti.IsAdaptedPseudoGradient.prod`) is a
Morse–Smale pseudo-gradient adapted to `f₀ ∘ fst - f₁ ∘ snd`, with unstable manifolds
`W^u_{X₀}(a) × W^s_{X₁}(b)`, so that

`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r) ≅ W^u_{(X₀, -X₁)}(p, r) ∩ graph φ`

through `w ↦ (w, φ w)`. The graph of `φ` is flattened by a chart of the maximal atlas of `M × M'`
near each of its points, with tangent space the graph of the differential of `φ`
(`ContMDiff.exists_isSliceChart_graph`), and the Morse–Smale condition for `φ` at a point
`y ∈ W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)` says exactly that this graph meets `W^u_{(X₀, -X₁)}(a, b)`
transversally at `(y, φ y)` (`LinearMap.codisjoint_graph_prod_iff`). A trajectory of `(X₀, -X₁)`
from `(p, r)` to `(a, b)` is a trajectory of `X₀` from `p` to `a` together with a trajectory of `X₁`
from `b` to `r`, either of which may be constant. So the gluing of a broken trajectory into a
transverse set (`IsMorseSmale.exists_mem_unstableSet_inter_flow_mem_of_isSliceChart`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`), applied to `(X₀, -X₁)` and the graph, glues a break at
the source and a break at the target in a single step
(`IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem`). The breaks at the
source alone and at the target alone are the cases of a constant trajectory of `X₁`, respectively of
`X₀`.

Gluing one break at a time, the same holds for configurations broken any number of times at both
ends, with no condition on the Morse indices
(`IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem` and its
sequential form `IsMorseSmaleMap.exists_seq_tendsto_broken`). These give the density of the
unbroken configurations in the continuation spaces along `φ`, the hypothesis `hU` of the existence
theorem for representing continuation chain systems
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `exists_mem_unstableSet_inter_preimage_stableSet_flow_mem`: a break at the source and a break at
  the target, glued at once.
* `exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_source`,
  `mem_closure_unstableSet_inter_preimage_stableSet_of_source`: a configuration breaking at the
  source is a limit of points of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`, whose `X₀`-orbits pass near the
  trajectory of `X₀`.
* `exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_target`,
  `mem_closure_unstableSet_inter_preimage_stableSet_of_target`: a configuration breaking at the
  target is a limit of such points, whose images under `φ` have `X₁`-orbits passing near the
  trajectory of `X₁`.
* `exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem`, `exists_seq_tendsto_broken`:
  a configuration broken any number of times at the source and at the target is a limit of points
  of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` whose orbits pass near all its components.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories along a map and the direct maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories) and Chapter 6 (invariance of Morse homology by
  continuation).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

namespace IsMorseSmaleMap

variable {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {φ : M → M'} {p a a₁ y : M} {r b a₂ : M'}

/-- **Gluing a break at the source and a break at the target at once.** Let `X₀` and `X₁` be
Morse–Smale pseudo-gradients adapted to Morse functions and `φ : M → M'` a smooth Morse–Smale map.
Let `z = (z₁, z₂)`, with `z₁` a point of a trajectory of `X₀` from `p` to `a` and `z₂` one of a
trajectory of `X₁` from `b` to `r`, either of which may be constant, but not both:
`(p, r) ≠ (a, b)`. Let `y` be a point of `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)`, possibly `a` itself.
For all neighbourhoods `N₁` of `z` and `N` of `y`, some point `w` of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` lies in `N`, and for some time `s` the points `flow_{X₀} s w` and
`flow_{X₁} (-s) (φ w)` lie together in `N₁`. -/
theorem exists_mem_unstableSet_inter_preimage_stableSet_flow_mem (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) (hne : (p, r) ≠ (a, b))
    {z : M × M'} (hz₁ : z.1 ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₂ : z.2 ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) {N₁ : Set (M × M')}
    {N : Set M} (hN₁ : N₁ ∈ 𝓝 z) (hN : N ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r, w ∈ N ∧
      ∃ s : ℝ, (hX₀.flow s w, hX₁.flow (-s) (φ w)) ∈ N₁ := by
  -- The product field `(X₀, -X₁)`: its unstable manifolds are `W^u_{X₀} × W^s_{X₁}`.
  have hu (c : M × M') : (hX₀.prod (hX₁.neg hf₁)).flow.unstableSet c =
      hX₀.flow.unstableSet c.1 ×ˢ hX₁.flow.stableSet c.2 := by
    rw [hX₀.unstableSet_prod (hX₁.neg hf₁), ← hX₁.stableSet_eq_unstableSet_neg hf₁]
  have hs (c : M × M') : (hX₀.prod (hX₁.neg hf₁)).flow.stableSet c =
      hX₀.flow.stableSet c.1 ×ˢ hX₁.flow.unstableSet c.2 := by
    rw [hX₀.stableSet_prod (hX₁.neg hf₁), ← hX₁.unstableSet_eq_stableSet_neg hf₁]
  -- The graph of `φ`, flattened near `(y, φ y)`, is transverse there to `W^u(a, b)`.
  obtain ⟨Z, L, χ, hχ, hZ, hyχ, hyZ, hZg, hspan⟩ := hφ.exists_isSliceChart_graph (by simp) y
  have htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × E') Z (y, φ y)) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × E')
        ((hX₀.prod (hX₁.neg hf₁)).flow.unstableSet (a, b)) (y, φ y)) = ⊤ := by
    rw [hspan, hu]
    refine eq_top_iff.2 ((codisjoint_iff.1 ((LinearMap.codisjoint_graph_prod_iff _).2
      (codisjoint_iff.2 (isMorseSmaleMap_iff.1 h hy)))).ge.trans (sup_le_sup_left ?_ _))
    have hle := prod_span_mtangentConeAt_le (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E')) (p := (y, φ y))
      (subset_closure hy.1) (subset_closure (show φ y ∈ hX₁.flow.stableSet b from hy.2))
    rw [modelWithCornersSelf_prod]
    exact hle
  obtain ⟨⟨w, w'⟩, ⟨hwu, hwZ⟩, hwN, s, hws⟩ :=
    (h₀.prod (h₁.neg hf₁)).exists_mem_unstableSet_inter_flow_mem_of_isSliceChart
      (hf₀.comp_fst_add_comp_snd_chartedSpaceProd hf₁.neg) (p := (p, r)) (q := (a, b)) hne
      (by rw [hu, hs]; exact ⟨⟨hz₁.1, hz₂.2⟩, ⟨hz₁.2, hz₂.1⟩⟩) (by rw [hu]; exact hy) hχ hZ hyχ
      hyZ htr hN₁ (continuous_fst.continuousAt.preimage_mem_nhds hN)
  obtain rfl : w' = φ w := hZg _ hwZ
  rw [hu] at hwu
  refine ⟨w, hwu, hwN, s, ?_⟩
  rwa [hX₀.flow_prod_apply (hX₁.neg hf₁), hX₁.neg_flow hf₁, Flow.reverse_apply] at hws

/-- **Gluing at the source.** Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted to Morse
functions and `φ` a smooth Morse–Smale map, `a₁` a point of a trajectory of `X₀` from `p` to a
critical point `a ≠ p`, and `y` a point of `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(r)`, possibly `a` itself.
For all neighbourhoods `N₁` of `a₁` and `N` of `y`, some point of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`
lies in `N` and its `X₀`-orbit passes through `N₁`. -/
theorem exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_source
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) (hpa : p ≠ a)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet r) {N₁ N : Set M}
    (hN₁ : N₁ ∈ 𝓝 a₁) (hN : N ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r, w ∈ N ∧
      ∃ s : ℝ, hX₀.flow s w ∈ N₁ := by
  -- The trajectory of `X₁` is the constant one at the critical point `r`.
  have hr := hX₁.mem_unstableSet_inter_stableSet_self (hX₁.mfderiv_eq_zero_of_mem_stableSet hy.2)
  obtain ⟨w, hw, hwN, s, hs⟩ := h.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem h₀ h₁
    hf₀ hf₁ hφ (z := (a₁, r)) (by simp [hpa]) ha₁ hr hy
    (continuous_fst.continuousAt.preimage_mem_nhds hN₁) hN
  exact ⟨w, hw, hwN, s, hs⟩

/-- **Configurations breaking at the source are limits.** If a trajectory of `X₀` runs from `p` to
a critical point `a ≠ p`, then every point `y` of `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(r)`, `a` included,
lies in the closure of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`. -/
theorem mem_closure_unstableSet_inter_preimage_stableSet_of_source
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) (hpa : p ≠ a)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet r) :
    y ∈ closure (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) := by
  refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
  obtain ⟨w, hw, hwN, -⟩ :=
    h.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_source h₀ h₁ hf₀ hf₁ hφ hpa ha₁
      hy univ_mem hN
  exact ⟨w, hwN, hw⟩

/-- **Gluing at the target.** Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted to Morse
functions and `φ` a smooth Morse–Smale map, `a₂` a point of a trajectory of `X₁` from a critical
point `b` to `r ≠ b`, and `y` a point of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(b)`. For all neighbourhoods
`N₂` of `a₂` and `N` of `y`, some point `w` of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` lies in `N` and the
`X₁`-orbit of `φ w` passes through `N₂`. -/
theorem exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_target
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) (hbr : b ≠ r)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet b) {N₂ : Set M'} {N : Set M}
    (hN₂ : N₂ ∈ 𝓝 a₂) (hN : N ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r, w ∈ N ∧
      ∃ s : ℝ, hX₁.flow s (φ w) ∈ N₂ := by
  -- The trajectory of `X₀` is the constant one at the critical point `p`.
  have hp := hX₀.mem_unstableSet_inter_stableSet_self (hX₀.mfderiv_eq_zero_of_mem_unstableSet hy.1)
  obtain ⟨w, hw, hwN, s, hs⟩ := h.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem h₀ h₁
    hf₀ hf₁ hφ (z := (p, a₂)) (by simp [hbr.symm]) hp ha₂ hy
    (continuous_snd.continuousAt.preimage_mem_nhds hN₂) hN
  exact ⟨w, hw, hwN, -s, hs⟩

/-- **Configurations breaking at the target are limits.** If a trajectory of `X₁` runs from a
critical point `b` to `r ≠ b`, then every point `y` of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(b)` lies in the
closure of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`. -/
theorem mem_closure_unstableSet_inter_preimage_stableSet_of_target
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) (hbr : b ≠ r)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    y ∈ closure (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) := by
  refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
  obtain ⟨w, hw, hwN, -⟩ :=
    h.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_target h₀ h₁ hf₀ hf₁ hφ hbr ha₂
      hy univ_mem hN
  exact ⟨w, hwN, hw⟩

section Chain

/-- **Gluing a chain at the source.** Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted to
Morse functions and `φ` a smooth Morse–Smale map, `x 0, …, x k` a chain of critical points of `f₀`,
consecutive ones distinct, with a point `z j` of a trajectory of `X₀` from `x j` to `x (j + 1)` for
each `j`, and `y` a point of `W^u_{X₀}(x k) ∩ φ⁻¹ W^s_{X₁}(r)`. For all neighbourhoods `N j` of the
points `z j` and `U` of `y`, some point of `W^u_{X₀}(x 0) ∩ φ⁻¹ W^s_{X₁}(r)` lies in `U` and its
`X₀`-orbit passes through every `N j`. -/
theorem exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem_of_source
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX₀.flow.unstableSet (x j.castSucc) ∩ hX₀.flow.stableSet (x j.succ))
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩ φ ⁻¹' hX₁.flow.stableSet r)
    {N : Fin k → Set M} (hN : ∀ j, N j ∈ 𝓝 (z j)) {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet (x 0) ∩ φ ⁻¹' hX₁.flow.stableSet r, w ∈ U ∧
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
    have hO : U ∩ ⋂ j, hX₀.flow (s' j) ⁻¹' N j.succ ∈ 𝓝 w' :=
      inter_mem (mem_interior_iff_mem_nhds.1 hw'U) <| iInter_mem.2 fun j ↦
        (hX₀.flow.continuous_toFun (s' j)).continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.1 (hs' j))
    -- Glue the first component `z 0` to `w'` at `x 1`.
    obtain ⟨w, hw, hwO, σ, hσ⟩ :=
      h.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_source h₀ h₁ hf₀ hf₁ hφ
        (hxne 0) (hz 0) hw' (hN 0) hO
    refine ⟨w, by simpa using hw, hwO.1, Fin.cases σ s', fun j ↦ ?_⟩
    induction j using Fin.cases with
    | zero => simpa using hσ
    | succ j => simpa using mem_iInter.1 hwO.2 j

/-- **Gluing a chain at the target.** Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted to
Morse functions and `φ` a smooth Morse–Smale map, and `x 0, …, x l` a chain of critical points of
`f₁`, consecutive ones distinct, indexed from its end: for each `j` a point `z j` lies on a
trajectory of `X₁` from `x (j + 1)` to `x j`. Let `y` be a point of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(x l)`. For all neighbourhoods `N j` of the points `z j` and `U` of `y`,
some point `w` of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(x 0)` lies in `U` and the `X₁`-orbit of `φ w` passes
through every `N j`. -/
theorem exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem_of_target
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) {l : ℕ} {x : Fin (l + 1) → M'} {z : Fin l → M'}
    (hxne : ∀ j : Fin l, x j.succ ≠ x j.castSucc)
    (hz : ∀ j : Fin l, z j ∈ hX₁.flow.unstableSet (x j.succ) ∩ hX₁.flow.stableSet (x j.castSucc))
    (hy : y ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet (x (Fin.last l)))
    {N : Fin l → Set M'} (hN : ∀ j, N j ∈ 𝓝 (z j)) {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet (x 0), w ∈ U ∧
      ∃ s : Fin l → ℝ, ∀ j, hX₁.flow (s j) (φ w) ∈ N j := by
  induction l generalizing y U with
  | zero => exact ⟨y, hy, mem_of_mem_nhds hU, Fin.elim0, fun j ↦ j.elim0⟩
  | succ l ih =>
    -- Glue the tail `z 1, …, z (l + 1)`, arriving at `x 1`, to `y`, through the interiors of the
    -- neighbourhoods.
    obtain ⟨w', hw', hw'U, s', hs'⟩ := ih (x := fun j ↦ x j.succ) (z := fun j ↦ z j.succ)
      (N := fun j ↦ interior (N j.succ)) (fun j ↦ by simpa using hxne j.succ)
      (fun j ↦ by simpa using hz j.succ) (by simpa using hy)
      (fun j ↦ interior_mem_nhds.2 (hN j.succ)) (interior_mem_nhds.2 hU)
    -- Points close enough to `w'` lie in `U`, and their images pass through the same
    -- neighbourhoods at the same times.
    have hO : U ∩ ⋂ j, (fun w ↦ hX₁.flow (s' j) (φ w)) ⁻¹' N j.succ ∈ 𝓝 w' :=
      inter_mem (mem_interior_iff_mem_nhds.1 hw'U) <| iInter_mem.2 fun j ↦
        ((hX₁.flow.continuous_toFun (s' j)).comp hφ.continuous).continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.1 (hs' j))
    -- Glue the last component `z 0` to `w'` at `x 1`.
    obtain ⟨w, hw, hwO, σ, hσ⟩ :=
      h.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_target h₀ h₁ hf₀ hf₁ hφ
        (hxne 0) (hz 0) hw' (hN 0) hO
    refine ⟨w, by simpa using hw, hwO.1, Fin.cases σ s', fun j ↦ ?_⟩
    induction j using Fin.cases with
    | zero => simpa using hσ
    | succ j => simpa using mem_iInter.1 hwO.2 j

/-- **Configurations broken at the source and at the target are limits.** Let `X₀` and `X₁` be
Morse–Smale pseudo-gradients adapted to Morse functions and `φ` a smooth Morse–Smale map. Let
`x 0, …, x k` be a chain of critical points of `f₀` joined by trajectories of `X₀` through points
`z j`, from `x j` to `x (j + 1)`, and `x' 0, …, x' l` a chain of critical points of `f₁` joined by
trajectories of `X₁` through points `z' j`, from `x' (j + 1)` to `x' j`, consecutive points of each
chain distinct, and let `y` be a point of `W^u_{X₀}(x k) ∩ φ⁻¹ W^s_{X₁}(x' l)`. For all
neighbourhoods `N j` of the `z j`, `N' j` of the `z' j` and `U` of `y`, some point `w` of
`W^u_{X₀}(x 0) ∩ φ⁻¹ W^s_{X₁}(x' 0)` lies in `U`, its `X₀`-orbit passes through every `N j` and the
`X₁`-orbit of `φ w` through every `N' j`. There is no condition on the Morse indices. -/
theorem exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) {k l : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX₀.flow.unstableSet (x j.castSucc) ∩ hX₀.flow.stableSet (x j.succ))
    {x' : Fin (l + 1) → M'} {z' : Fin l → M'} (hxne' : ∀ j : Fin l, x' j.succ ≠ x' j.castSucc)
    (hz' : ∀ j : Fin l,
      z' j ∈ hX₁.flow.unstableSet (x' j.succ) ∩ hX₁.flow.stableSet (x' j.castSucc))
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩ φ ⁻¹' hX₁.flow.stableSet (x' (Fin.last l)))
    {N : Fin k → Set M} (hN : ∀ j, N j ∈ 𝓝 (z j)) {N' : Fin l → Set M'}
    (hN' : ∀ j, N' j ∈ 𝓝 (z' j)) {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ w ∈ hX₀.flow.unstableSet (x 0) ∩ φ ⁻¹' hX₁.flow.stableSet (x' 0), w ∈ U ∧
      (∃ s : Fin k → ℝ, ∀ j, hX₀.flow (s j) w ∈ N j) ∧
        ∃ s' : Fin l → ℝ, ∀ j, hX₁.flow (s' j) (φ w) ∈ N' j := by
  -- Glue the chain at the target first, through the interiors of the neighbourhoods.
  obtain ⟨w', hw', hw'U, s', hs'⟩ :=
    h.exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem_of_target h₀ h₁ hf₀ hf₁ hφ
      hxne' hz' hy (fun j ↦ interior_mem_nhds.2 (hN' j)) (interior_mem_nhds.2 hU)
  -- Points close enough to `w'` lie in `U` and their images pass through the same neighbourhoods
  -- at the same times.
  have hO : U ∩ ⋂ j, (fun w ↦ hX₁.flow (s' j) (φ w)) ⁻¹' N' j ∈ 𝓝 w' :=
    inter_mem (mem_interior_iff_mem_nhds.1 hw'U) <| iInter_mem.2 fun j ↦
      ((hX₁.flow.continuous_toFun (s' j)).comp hφ.continuous).continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 (hs' j))
  -- Then glue the chain at the source to `w'`.
  obtain ⟨w, hw, hwO, s, hs⟩ :=
    h.exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem_of_source h₀ h₁ hf₀ hf₁ hφ
      hxne hz hw' hN hO
  exact ⟨w, hw, hwO.1, ⟨s, hs⟩, s', mem_iInter.1 hwO.2⟩

/-- **Configurations broken at the source and at the target are limits of sequences.** Under the
hypotheses of `IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem`,
there are points `w n` of `W^u_{X₀}(x 0) ∩ φ⁻¹ W^s_{X₁}(x' 0)` tending to `y`, and times `s j n`
and `s' j n`, such that `flow_{X₀} (s j n) (w n)` tends to `z j` and `flow_{X₁} (s' j n) (φ (w n))`
tends to `z' j` for each `j`. -/
theorem exists_seq_tendsto_broken (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) {k l : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX₀.flow.unstableSet (x j.castSucc) ∩ hX₀.flow.stableSet (x j.succ))
    {x' : Fin (l + 1) → M'} {z' : Fin l → M'} (hxne' : ∀ j : Fin l, x' j.succ ≠ x' j.castSucc)
    (hz' : ∀ j : Fin l,
      z' j ∈ hX₁.flow.unstableSet (x' j.succ) ∩ hX₁.flow.stableSet (x' j.castSucc))
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩ φ ⁻¹' hX₁.flow.stableSet (x' (Fin.last l))) :
    ∃ (w : ℕ → M) (s : Fin k → ℕ → ℝ) (s' : Fin l → ℕ → ℝ),
      (∀ n, w n ∈ hX₀.flow.unstableSet (x 0) ∩ φ ⁻¹' hX₁.flow.stableSet (x' 0)) ∧
      Tendsto w atTop (𝓝 y) ∧
      (∀ j, Tendsto (fun n ↦ hX₀.flow (s j n) (w n)) atTop (𝓝 (z j))) ∧
      ∀ j, Tendsto (fun n ↦ hX₁.flow (s' j n) (φ (w n))) atTop (𝓝 (z' j)) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  have := Manifold.metrizableSpace 𝓘(ℝ, E') M'
  choose B hB using fun j ↦ (𝓝 (z j)).exists_antitone_basis
  choose B' hB' using fun j ↦ (𝓝 (z' j)).exists_antitone_basis
  obtain ⟨C, hC⟩ := (𝓝 y).exists_antitone_basis
  choose w hw hwC hss using fun n ↦
    h.exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem h₀ h₁ hf₀ hf₁ hφ hxne hz
      hxne' hz' hy (N := fun j ↦ B j n) (fun j ↦ (hB j).mem n) (N' := fun j ↦ B' j n)
      (fun j ↦ (hB' j).mem n) (hC.mem n)
  choose s hs using fun n ↦ (hss n).1
  choose s' hs' using fun n ↦ (hss n).2
  exact ⟨w, fun j n ↦ s n j, fun j n ↦ s' n j, hw, hC.tendsto hwC,
    fun j ↦ (hB j).tendsto fun n ↦ hs n j, fun j ↦ (hB' j).tendsto fun n ↦ hs' n j⟩

end Chain

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
