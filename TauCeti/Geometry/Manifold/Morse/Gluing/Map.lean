/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Broken
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.Boundary.LocalModels
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.Morse.Gluing.Chain
import TauCeti.Geometry.Manifold.Morse.Gluing.Transverse
import TauCeti.Geometry.Manifold.Morse.Prod
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Pair.Prod
import TauCeti.Geometry.Manifold.TangentCone.Graph
import TauCeti.Geometry.Manifold.TangentCone.Prod
import TauCeti.LinearAlgebra.Prod.Graph
import TauCeti.Topology.Neighborhoods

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

through `w ↦ (w, φ w)`. At each point of the graph of `φ`, a chart of the maximal atlas of `M × M'`
flattens a set of points of the graph containing it, with tangent space the graph of the
differential of `φ` (`ContMDiff.exists_isSliceChart_graph`), and the Morse–Smale condition for `φ`
at a point `y ∈ W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)` says exactly that this set meets
`W^u_{(X₀, -X₁)}(a, b)` transversally at `(y, φ y)` (`LinearMap.codisjoint_graph_prod_iff`). A
trajectory of `(X₀, -X₁)` from `(p, r)` to `(a, b)` is a trajectory of `X₀` from `p` to `a` together
with a trajectory of `X₁` from `b` to `r`, either of which may be constant. So the gluing of a
broken trajectory into a transverse set
(`IsMorseSmale.exists_mem_unstableSet_inter_flow_mem_of_isSliceChart`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`), applied to `(X₀, -X₁)` and the graph, glues a break at the
source and a break at the target in a single step
(`IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem`). The breaks at the
source alone and at the target alone are the cases of a constant trajectory of `X₁`, respectively of
`X₀`.

Gluing one break at a time (`TauCeti.exists_mem_forall_mem_of_chain`), the same holds for
configurations broken any number of times at both ends, with no condition on the Morse indices
(`IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem` and its
sequential form `IsMorseSmaleMap.exists_seq_tendsto_broken`). These give the density of the
unbroken configurations in the continuation spaces along `φ` (`Continuation/Dense.lean`), one
ingredient of the hypothesis `hU` of
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`.

When `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` is one-dimensional, a configuration broken once is an endpoint
of its compactification. In the product this is a trajectory of `(X₀, -X₁)` from `(p, r)` to a
critical point `(a, b)` of index one less, broken at `(a, b)`, so the half-open gluing chart into a
transverse set (`IsMorseSmale.exists_homeomorph_Ico_of_isSliceChart`) applies to `(X₀, -X₁)` and
the graph of `φ`, whose dimension `dim M` is the codimension of `W^u_{X₀}(a) × W^s_{X₁}(b)`
exactly when `ind a = ind b`. The flattened part of the graph contains all its points near
`(y, φ y)`, so the records of the chart are those of all of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`: a
point `x` is recorded by `x` and the point of the orbit of `(x, φ x)` on the level of the
trajectory through which the configuration breaks. This gives the half-open charts at a break at
the source (`IsMorseSmaleMap.exists_homeomorph_Ico_of_source`) and at the target
(`IsMorseSmaleMap.exists_homeomorph_Ico_of_target`). For the identity, the latter is the gluing
at the source for the reversed fields (`IsMorseSmalePair.exists_homeomorph_Ico_of_target`), but a
general `φ` has no inverse to reverse along. These are the local models at the boundary of the
compactified one-dimensional intersections along `φ`, whose collars are the input in dimension
one of the representing continuation chain systems along `φ`.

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
* `exists_homeomorph_Ico_of_source`, `exists_homeomorph_Ico_of_target`: when
  `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` is one-dimensional, a configuration broken once at the source or
  at the target is an endpoint of its compactification, recorded through the product.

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

/-- The unstable manifolds of the product field `(X₀, -X₁)` are the products
`W^u_{X₀} × W^s_{X₁}`. -/
private theorem unstableSet_prod_neg (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (c : M × M') :
    (hX₀.prod (hX₁.neg hf₁)).flow.unstableSet c =
      hX₀.flow.unstableSet c.1 ×ˢ hX₁.flow.stableSet c.2 := by
  rw [hX₀.unstableSet_prod (hX₁.neg hf₁), ← hX₁.stableSet_eq_unstableSet_neg hf₁]

/-- The stable manifolds of the product field `(X₀, -X₁)` are the products
`W^s_{X₀} × W^u_{X₁}`. -/
private theorem stableSet_prod_neg (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (c : M × M') :
    (hX₀.prod (hX₁.neg hf₁)).flow.stableSet c =
      hX₀.flow.stableSet c.1 ×ˢ hX₁.flow.unstableSet c.2 := by
  rw [hX₀.stableSet_prod (hX₁.neg hf₁), ← hX₁.unstableSet_eq_stableSet_neg hf₁]

/-- The flow of the product field `(X₀, -X₁)` runs `X₀` forwards and `X₁` backwards. -/
private theorem flow_prod_neg_apply (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (t : ℝ) (c : M × M') :
    (hX₀.prod (hX₁.neg hf₁)).flow t c = (hX₀.flow t c.1, hX₁.flow (-t) c.2) := by
  rw [hX₀.flow_prod_apply (hX₁.neg hf₁), hX₁.neg_flow hf₁, Flow.reverse_apply]

/-- At `(y, φ y)` with `y ∈ W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)`, a set whose tangent space is the graph
of the differential of `φ` is transverse to the unstable manifold `W^u_{X₀}(a) × W^s_{X₁}(b)` of
`(a, b)` for the product field `(X₀, -X₁)`: this is the Morse–Smale condition for `φ` at `y`
(`LinearMap.codisjoint_graph_prod_iff`). -/
private theorem span_mtangentConeAt_sup_eq_top_of_graph (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {Z : Set (M × M')}
    (hspan : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × E') Z (y, φ y)) =
      LinearMap.graph ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E'))
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × E') Z (y, φ y)) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × E')
        ((hX₀.prod (hX₁.neg hf₁)).flow.unstableSet (a, b)) (y, φ y)) = ⊤ := by
  rw [hspan, unstableSet_prod_neg hX₀ hX₁ hf₁]
  refine eq_top_iff.2 ((codisjoint_iff.1 ((LinearMap.codisjoint_graph_prod_iff _).2
    (codisjoint_iff.2 (isMorseSmaleMap_iff.1 h hy)))).ge.trans (sup_le_sup_left ?_ _))
  have hle := prod_span_mtangentConeAt_le (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E')) (p := (y, φ y))
    (subset_closure hy.1) (subset_closure (mem_preimage.1 hy.2))
  rw [modelWithCornersSelf_prod]
  exact hle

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
  -- The graph of `φ`, flattened near `(y, φ y)`, is transverse there to the unstable manifold
  -- `W^u_{X₀}(a) × W^s_{X₁}(b)` of the product field `(X₀, -X₁)`.
  obtain ⟨Z, L, χ, hχ, hZ, hyχ, hyZ, hZg, -, hspan⟩ := hφ.exists_isSliceChart_graph (by simp) y
  obtain ⟨⟨w, w'⟩, ⟨hwu, hwZ⟩, hwN, s, hws⟩ :=
    (h₀.prod (h₁.neg hf₁)).exists_mem_unstableSet_inter_flow_mem_of_isSliceChart
      (hf₀.comp_fst_add_comp_snd_chartedSpaceProd hf₁.neg) (p := (p, r)) (q := (a, b)) hne
      (by rw [unstableSet_prod_neg hX₀ hX₁ hf₁, stableSet_prod_neg hX₀ hX₁ hf₁]
          exact ⟨⟨hz₁.1, hz₂.2⟩, ⟨hz₁.2, hz₂.1⟩⟩)
      (by rw [unstableSet_prod_neg hX₀ hX₁ hf₁]; exact hy) hχ hZ hyχ hyZ
      (span_mtangentConeAt_sup_eq_top_of_graph h hf₁ hspan hy) hN₁
      (continuous_fst.continuousAt.preimage_mem_nhds hN)
  obtain rfl : w' = φ w := hZg _ hwZ
  rw [unstableSet_prod_neg hX₀ hX₁ hf₁] at hwu
  refine ⟨w, hwu, hwN, s, ?_⟩
  rwa [flow_prod_neg_apply hX₀ hX₁ hf₁] at hws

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

/-! ### Half-open charts at a configuration broken once -/

section HalfOpen

/-- The records of `IsMorseSmale.exists_homeomorph_Ico_of_isSliceChart` for the product field
`(X₀, -X₁)` and a flattened part `Z` of the graph of `φ` containing its points near `(y, φ y)`, read
on the first component `x` of the points `(x, φ x)` of the graph: a half-open chart at
`(z, (y, φ y))` among the former gives one at `(z, y)` among the records of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`. -/
private theorem exists_homeomorph_Ico_fst_of_graph (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : Continuous φ) {z : M × M'} {Z : Set (M × M')} (hZg : ∀ w ∈ Z, w.2 = φ w.1)
    (hZ : Z ∈ 𝓝[{w | w.2 = φ w.1}] (y, φ y)) {N : Set ((M × M') × (M × M'))} {δ : ℝ}
    (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N)
    (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : (M × M') × (M × M')) = (z, (y, φ y)))
    (hNR : N ⊆ insert (z, (y, φ y)) {w |
      w.2 ∈ (hX₀.prod (hX₁.neg hf₁)).flow.unstableSet (p, r) ∩ Z ∧
      (f₀ ∘ Prod.fst + (-f₁) ∘ Prod.snd : M × M' → ℝ) w.1 =
        (f₀ ∘ Prod.fst + (-f₁) ∘ Prod.snd : M × M' → ℝ) z ∧
      ∃ t, (hX₀.prod (hX₁.neg hf₁)).flow t w.1 = w.2})
    (hN : N ∈ 𝓝[insert (z, (y, φ y)) {w |
      w.2 ∈ (hX₀.prod (hX₁.neg hf₁)).flow.unstableSet (p, r) ∩ Z ∧
      (f₀ ∘ Prod.fst + (-f₁) ∘ Prod.snd : M × M' → ℝ) w.1 =
        (f₀ ∘ Prod.fst + (-f₁) ∘ Prod.snd : M × M' → ℝ) z ∧
      ∃ t, (hX₀.prod (hX₁.neg hf₁)).flow t w.1 = w.2}] (z, (y, φ y))) :
    ∃ (N' : Set ((M × M') × M)) (e' : Ico (0 : ℝ) δ ≃ₜ N'),
      (e' ⟨0, left_mem_Ico.2 hδ⟩ : (M × M') × M) = (z, y) ∧
      N' ⊆ insert (z, y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
        f₀ v.1.1 - f₁ v.1.2 = f₀ z.1 - f₁ z.2 ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2} ∧
      N' ∈ 𝓝[insert (z, y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
        f₀ v.1.1 - f₁ v.1.2 = f₀ z.1 - f₁ z.2 ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2}] (z, y) := by
  -- Near `(z, y)`, a record `(w, x)` has `(x, φ x)` in the flattened part `Z` of the graph.
  obtain ⟨O, hO, hyO, hOZ⟩ := mem_nhdsWithin.1 hZ
  have hOv : (fun v : (M × M') × M ↦ (v.2, φ v.2)) ⁻¹' O ∈ 𝓝 (z, y) :=
    (continuous_snd.prodMk (hφ.comp continuous_snd)).continuousAt.preimage_mem_nhds
      (hO.mem_nhds hyO)
  refine exists_homeomorph_Ico_image_of_homeomorph_Ico
    (fun w : (M × M') × (M × M') ↦ (w.1, w.2.1)) (fun v : (M × M') × M ↦ (v.1, (v.2, φ v.2)))
    (by fun_prop) (continuous_fst.prodMk (continuous_snd.prodMk (hφ.comp
      continuous_snd))).continuousOn ?_ (fun _ _ ↦ rfl) ?_ hδ e he hNR hN
  · -- The records of the chart lie on the graph, so they are read on their first component.
    rintro w (rfl | ⟨⟨hwu, hwZ⟩, hwf, t, ht⟩)
    · exact ⟨mem_insert _ _, rfl⟩
    have hw : w.2.2 = φ w.2.1 := hZg _ hwZ
    rw [unstableSet_prod_neg hX₀ hX₁ hf₁] at hwu
    rw [flow_prod_neg_apply hX₀ hX₁ hf₁] at ht
    simp only [Pi.add_apply, Function.comp_apply, Pi.neg_apply] at hwf
    exact ⟨Or.inr ⟨⟨hwu.1, mem_preimage.2 (hw ▸ hwu.2)⟩, by linarith, t, congrArg Prod.fst ht,
      (congrArg Prod.snd ht).trans hw⟩, Prod.ext rfl (Prod.ext rfl hw.symm)⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hOv] with v hv hvO
    rcases hv with rfl | ⟨hvS, hvf, t, ht₀, ht₁⟩
    · exact mem_insert _ _
    refine Or.inr ⟨⟨by rw [unstableSet_prod_neg hX₀ hX₁ hf₁]; exact hvS, hOZ ⟨hvO, rfl⟩⟩, ?_, t,
      ?_⟩
    · simp only [Pi.add_apply, Function.comp_apply, Pi.neg_apply]
      linarith
    · rw [flow_prod_neg_apply hX₀ hX₁ hf₁]
      exact Prod.ext ht₀ ht₁

/-- **Half-open charts at a configuration broken once, read in the product.** Let `z` be a point
of a trajectory of the product field `(X₀, -X₁)` from `(p, r)` to `(a, b)`, so that `z.1` lies on a
trajectory of `X₀` from `p` to `a` and `z.2` on one of `X₁` from `b` to `r`, with
`ind p + ind b = ind a + ind r + 1` and `ind a = ind b`, and let `y` be a point of
`W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)`. Recording a point `x` of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` by the
point `w` of the orbit of `(x, φ x)` under `(X₀, -X₁)` on the level of `z` for
`f₀ ∘ fst - f₁ ∘ snd`, together with `x`, the configuration `(z, y)` has a neighbourhood among these
records homeomorphic to `[0, δ)`, with `(z, y)` corresponding to `0`. -/
private theorem exists_homeomorph_Ico_of_prod (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ)
    (hidx : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + manifoldMorseIndex 𝓘(ℝ, E') f₁ b =
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a + manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E') f₁ b) {z : M × M'}
    (hz₁ : z.1 ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₂ : z.2 ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    ∃ (N : Set ((M × M') × M)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : (M × M') × M) = (z, y) ∧
      N ⊆ insert (z, y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
        f₀ v.1.1 - f₁ v.1.2 = f₀ z.1 - f₁ z.2 ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2} ∧
      N ∈ 𝓝[insert (z, y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
        f₀ v.1.1 - f₁ v.1.2 = f₀ z.1 - f₁ z.2 ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2}] (z, y) := by
  -- The Morse index of `f₀ ∘ fst - f₁ ∘ snd` at a pair of critical points `c` is
  -- `ind c.1 + (dim M' - ind c.2)`.
  have hind (c : M × M') (hc₀ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ c.1 = 0)
      (hc₁ : mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ c.2 = 0) :
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + (-f₁) ∘ Prod.snd) c +
          manifoldMorseIndex 𝓘(ℝ, E') f₁ c.2 =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ c.1 + Module.finrank ℝ E' := by
    have hc₁' : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ) 2 (-f₁) c.2 :=
      (hX₁.contMDiffAt_of_mfderiv_eq_zero hc₁).neg.of_le (by simp)
    rw [manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd
      ((hX₀.contMDiffAt_of_mfderiv_eq_zero hc₀).of_le (by simp)) hc₁', add_assoc,
      (hf₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
        hc₁).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank]
  have hpr := hind (p, r) (hX₀.mfderiv_eq_zero_of_mem_unstableSet hz₁.1)
    (hX₁.mfderiv_eq_zero_of_mem_stableSet hz₂.2)
  have hab' := hind (a, b) (hX₀.mfderiv_eq_zero_of_mem_stableSet hz₁.2)
    (hX₁.mfderiv_eq_zero_of_mem_unstableSet hz₂.1)
  -- The graph of `φ`, flattened near `(y, φ y)` onto a copy of `E`, is transverse there to the
  -- unstable manifold `W^u_{X₀}(a) × W^s_{X₁}(b)` of the product field, of codimension `dim M`.
  obtain ⟨Z, L, χ, hχ, hZ, hyχ, hyZ, hZg, hZnhds, hspan⟩ :=
    hφ.exists_isSliceChart_graph (by simp) y
  have hL : Module.finrank ℝ L = Module.finrank ℝ E := by
    rw [← hZ.finrank_span_mtangentConeAt (by simp) hχ (Submodule.isClosed_of_finiteDimensional _)
      hyχ hyZ, hspan]
    -- The differential maps the tangent space of `M` at `y`, which is `E` by definition, to that
    -- of `M'`; naming `E` and `E'` lets the module instances of the model spaces be found.
    exact LinearMap.finrank_graph (M := E) (M₂ := E') _
  obtain ⟨N, δ, hδ, e, he, hNR, hN⟩ :=
    (h₀.prod (h₁.neg hf₁)).exists_homeomorph_Ico_of_isSliceChart
      (hf₀.comp_fst_add_comp_snd_chartedSpaceProd hf₁.neg) (p := (p, r)) (q := (a, b))
      (by dsimp only at hpr hab'; omega)
      (by rw [unstableSet_prod_neg hX₀ hX₁ hf₁, stableSet_prod_neg hX₀ hX₁ hf₁]
          exact ⟨⟨hz₁.1, hz₂.2⟩, ⟨hz₁.2, hz₂.1⟩⟩)
      (by rw [unstableSet_prod_neg hX₀ hX₁ hf₁]; exact hy) hχ hZ hyχ hyZ
      (by rw [hL, Module.finrank_prod]; dsimp only at hab'; omega)
      (span_mtangentConeAt_sup_eq_top_of_graph h hf₁ hspan hy)
  -- Forget the second component `φ x` of the records, which the first one determines.
  obtain ⟨N', e', he', hN'S, hN'⟩ :=
    exists_homeomorph_Ico_fst_of_graph hf₁ hφ.continuous hZg hZnhds hδ e he hNR hN
  exact ⟨N', δ, hδ, e', he', hN'S, hN'⟩

/-- **Half-open charts at the source.** Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted
to Morse functions and `φ` a smooth Morse–Smale map, `a₁` a point of a trajectory of `X₀` from `p`
to a critical point `a` with `ind p = ind a + 1`, and `y` a point of
`W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(r)`, possibly `a` itself, where `ind a = ind r`. Record a point `x` of
the one-dimensional intersection `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` by `(w, x)`, where
`w = (flow_{X₀} (-t) x, flow_{X₁} t (φ x))` is the point of the orbit of `(x, φ x)` under the
product field `(X₀, -X₁)` with `f₀ w.1 - f₁ w.2 = f₀ a₁ - f₁ r`, and the configuration breaking
at the source by `((a₁, r), y)`. Then `((a₁, r), y)` has a neighbourhood among these records
homeomorphic to a half-open interval `[0, δ)`, with `((a₁, r), y)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_source (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E') f₁ r)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet r) :
    ∃ (N : Set ((M × M') × M)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : (M × M') × M) = ((a₁, r), y) ∧
      N ⊆ insert ((a₁, r), y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
        f₀ v.1.1 - f₁ v.1.2 = f₀ a₁ - f₁ r ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2} ∧
      N ∈ 𝓝[insert ((a₁, r), y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩
        φ ⁻¹' hX₁.flow.stableSet r ∧ f₀ v.1.1 - f₁ v.1.2 = f₀ a₁ - f₁ r ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2}] ((a₁, r), y) :=
  -- The trajectory of `X₁` is the constant one at the critical point `r`.
  h.exists_homeomorph_Ico_of_prod h₀ h₁ hf₀ hf₁ hφ (by omega) har (z := (a₁, r)) ha₁
    (hX₁.mem_unstableSet_inter_stableSet_self (hX₁.mfderiv_eq_zero_of_mem_stableSet hy.2)) hy

/-- **Half-open charts at the target.** Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted
to Morse functions and `φ` a smooth Morse–Smale map, `a₂` a point of a trajectory of `X₁` from a
critical point `b` to `r` with `ind b = ind r + 1`, and `y` a point of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(b)`, where `ind p = ind b`. Record a point `x` of the one-dimensional
intersection `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` by `(w, x)`, where
`w = (flow_{X₀} (-t) x, flow_{X₁} t (φ x))` is the point of the orbit of `(x, φ x)` under the
product field `(X₀, -X₁)` with `f₀ w.1 - f₁ w.2 = f₀ p - f₁ a₂`, and the configuration breaking
at the target by `((p, a₂), y)`. Then `((p, a₂), y)` has a neighbourhood among these records
homeomorphic to a half-open interval `[0, δ)`, with `((p, a₂), y)` corresponding to `0`.

Unlike the case of the identity (`IsMorseSmalePair.exists_homeomorph_Ico_of_target`), this is not
the gluing at the source for reversed fields: `φ` need not be invertible. -/
theorem exists_homeomorph_Ico_of_target (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ b)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    ∃ (N : Set ((M × M') × M)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : (M × M') × M) = ((p, a₂), y) ∧
      N ⊆ insert ((p, a₂), y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
        f₀ v.1.1 - f₁ v.1.2 = f₀ p - f₁ a₂ ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2} ∧
      N ∈ 𝓝[insert ((p, a₂), y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩
        φ ⁻¹' hX₁.flow.stableSet r ∧ f₀ v.1.1 - f₁ v.1.2 = f₀ p - f₁ a₂ ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2}] ((p, a₂), y) :=
  -- The trajectory of `X₀` is the constant one at the critical point `p`.
  h.exists_homeomorph_Ico_of_prod h₀ h₁ hf₀ hf₁ hφ (by omega) hpb (z := (p, a₂))
    (hX₀.mem_unstableSet_inter_stableSet_self (hX₀.mfderiv_eq_zero_of_mem_unstableSet hy.1)) ha₂
    hy

end HalfOpen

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
      ∃ s : Fin k → ℝ, ∀ j, hX₀.flow (s j) w ∈ N j :=
  -- Glue one break at a time (`TauCeti.exists_mem_forall_mem_of_chain`).
  exists_mem_forall_mem_of_chain
    (S := fun c ↦ hX₀.flow.unstableSet c ∩ φ ⁻¹' hX₁.flow.stableSet r)
    (R := fun c d z ↦ c ≠ d ∧ z ∈ hX₀.flow.unstableSet c ∩ hX₀.flow.stableSet d)
    (g := fun s w ↦ hX₀.flow s w) hX₀.flow.continuous_toFun
    (fun _ _ _ _ hR hy _ _ hN hU ↦
      h.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_source h₀ h₁ hf₀ hf₁ hφ hR.1
        hR.2 hy hN hU)
    (fun j ↦ ⟨hxne j, hz j⟩) hy hN hU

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
      ∃ s : Fin l → ℝ, ∀ j, hX₁.flow (s j) (φ w) ∈ N j :=
  -- Glue one break at a time (`TauCeti.exists_mem_forall_mem_of_chain`), the last one first.
  exists_mem_forall_mem_of_chain
    (S := fun c ↦ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet c)
    (R := fun c d z ↦ d ≠ c ∧ z ∈ hX₁.flow.unstableSet d ∩ hX₁.flow.stableSet c)
    (g := fun s w ↦ hX₁.flow s (φ w)) (fun s ↦ (hX₁.flow.continuous_toFun s).comp hφ.continuous)
    (fun _ _ _ _ hR hy _ _ hN hU ↦
      h.exists_mem_unstableSet_inter_preimage_stableSet_flow_mem_of_target h₀ h₁ hf₀ hf₁ hφ hR.1
        hR.2 hy hN hU)
    (fun j ↦ ⟨hxne j, hz j⟩) hy hN hU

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
  have hO := inter_iInter_preimage_mem_nhds (g := fun j w ↦ hX₁.flow (s' j) (φ w)) (N := N')
    (fun j ↦ ((hX₁.flow.continuous_toFun (s' j)).comp hφ.continuous).continuousAt)
    (mem_interior_iff_mem_nhds.1 hw'U) fun j ↦ mem_interior_iff_mem_nhds.1 (hs' j)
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
