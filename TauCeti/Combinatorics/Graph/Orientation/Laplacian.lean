/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.HarmonicCochain
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

/-!
# The weighted Laplacian of a metric multigraph

For a multigraph `G` with a chosen tail and head for every actual edge and rational edge lengths
`ℓ`, the weighted Laplacian `Graph.edgeLaplacian` is the composite `f ↦ div_ℓ (d f)` of the edge
differential and the weighted divergence. At a vertex `v` it sums `(f v - f w) / ℓ e` over the
edges `e` from `v` to `w`, counting each endpoint of an edge separately, so loops contribute
nothing and parallel edges contribute once each. Through the adjunction between `d` and `div_ℓ` it
is the symmetric operator of the energy `(d f, d g)_ℓ`.

For positive lengths and coefficients in a field of characteristic zero, the kernel of the
Laplacian is the kernel of the edge differential: a harmonic exact cochain vanishes. For an
orientation of `G` this is the space of potentials constant on each connected component, so when
there are finitely many actual vertices the kernel has dimension the number of components and the
Laplacian has rank the number of actual vertices minus the number of components. In particular
a connected graph with `r` vertices, such as a connected component of `G` with its induced
orientation, has a Laplacian of rank `r - 1`, over every field of characteristic zero.
Positivity is essential: lengths `1` and `-1` on two parallel edges between distinct vertices give
the zero Laplacian on a connected graph with two vertices.

The Laplacians `TauCeti.ResistorNetwork.laplacian` of a resistor network and
`TauCeti.WeightedGraph.laplacian` of a weighted adjacency matrix are the analogous operators for
positive real weights, with real coefficients; their kernels are computed there by positivity of
the energy, which is not available over a general field of characteristic zero. Here the
lengths are rational, the carrier is the native multigraph with its edge cochains, and the kernel
comes from the vanishing of harmonic exact cochains
(`Graph.edgeDifferential_eq_zero_of_edgeDivergence_eq_zero`), which reduces to the rational case.

## Main definitions

* `Graph.edgeLaplacian`: the weighted Laplacian `div_ℓ ∘ d` on vertex potentials.

## Main results

* `Graph.edgeLaplacian_apply_apply`: the vertex formula for the weighted Laplacian.
* `Graph.edgeLaplacian_head_tail`, `Graph.edgeLaplacian_reverseOn`: the Laplacian does not depend
  on the chosen edge directions.
* `Graph.ker_edgeDifferentialLinear`: for an orientation, the potentials with zero differential
  are those factoring through the connected components, and
  `Graph.finrank_ker_edgeDifferentialLinear` counts them.
* `Graph.sum_mul_edgeLaplacian`: `∑ᵥ g v * Δ f v = (d g, d f)_ℓ`, so the Laplacian is symmetric.
* `Graph.ker_edgeLaplacian`: for positive lengths in characteristic zero, the Laplacian and the
  edge differential have the same kernel.
* `Graph.edgeLaplacian_eq_zero_iff`: the potentials with zero Laplacian are those constant on
  connected components.
* `Graph.finrank_ker_edgeLaplacian`: the kernel has dimension the number of components.
* `Graph.finrank_range_edgeLaplacian`: the rank of the Laplacian is the number of vertices minus
  the number of components.
* `Graph.Connected.finrank_range_edgeLaplacian`: a connected graph with `r` vertices has a
  Laplacian of rank `r - 1`.
* `Graph.IsConnectedComponentOf.finrank_range_edgeLaplacian`: so has each connected component
  with `r` vertices, with the restricted orientation and lengths.

## References

* A. Besser, *p-adic heights and Vologodsky integration*, arXiv:1711.06957, Definitions 4.1–4.3
  and Theorem 4.4.
-/

public section

namespace Graph

universe u v w

variable {V : Type u} {E : Type v} {G : Graph V E}

/-! ### The weighted Laplacian -/

section Laplacian

variable (K : Type w) [DivisionRing K] [Fintype G.edgeSet] (tail head : G.edgeSet → G.vertexSet)
  (length : G.edgeSet → ℚ)

/-- The weighted Laplacian `f ↦ div_ℓ (d f)` of vertex potentials, for chosen endpoint maps and
rational edge lengths. With the tail-minus-head differential it is the positive Laplacian: at a
vertex `v` it sums `(f v - f w) / ℓ e` over the edges `e` joining `v` to `w`. -/
noncomputable def edgeLaplacian : (G.vertexSet → K) →ₗ[K] (G.vertexSet → K) :=
  (edgeDivergence K tail head length).comp (edgeDifferentialLinear K tail head)

/-- The weighted Laplacian of a potential is the weighted divergence of its edge differential. -/
@[simp]
theorem edgeLaplacian_apply (f : G.vertexSet → K) :
    edgeLaplacian K tail head length f =
      edgeDivergence K tail head length (edgeDifferential tail head f) := by
  rw [edgeLaplacian, LinearMap.comp_apply, edgeDifferentialLinear_apply]

/-- The vertex formula for the weighted Laplacian: each endpoint of an edge `e` at `v`
contributes the difference between the potential at `v` and at the other endpoint, divided by
`ℓ e`. A loop contributes zero at its vertex. -/
theorem edgeLaplacian_apply_apply [DecidableEq G.vertexSet] (f : G.vertexSet → K)
    (v : G.vertexSet) :
    edgeLaplacian K tail head length f v =
      ∑ e, ((if tail e = v then (f v - f (head e)) / (length e : K) else 0) +
        (if head e = v then (f v - f (tail e)) / (length e : K) else 0)) := by
  rw [edgeLaplacian_apply, edgeDivergence_edgeDifferential_apply]

/-- Reversing every chosen edge direction does not change the weighted Laplacian. -/
theorem edgeLaplacian_head_tail :
    edgeLaplacian K head tail length = edgeLaplacian K tail head length := by
  classical
  ext f v
  rw [edgeLaplacian_apply_apply, edgeLaplacian_apply_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

/-- Swapping the endpoints of the selected edges does not change the weighted Laplacian. -/
theorem edgeLaplacian_swap (p : G.edgeSet → Prop) [DecidablePred p] :
    edgeLaplacian K (edgeSwapTail tail head p) (edgeSwapHead tail head p) length =
      edgeLaplacian K tail head length := by
  ext f : 1
  rw [edgeLaplacian, LinearMap.comp_apply, edgeDifferentialLinear_swap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, edgeDivergence_swap, edgeLaplacian, LinearMap.comp_apply]

/-- Reversing the selected edges of an orientation does not change the weighted Laplacian. -/
theorem edgeLaplacian_reverseOn (o : G.Orientation) (p : G.edgeSet → Prop) [DecidablePred p] :
    edgeLaplacian K (o.reverseOn p).tail (o.reverseOn p).head length =
      edgeLaplacian K o.tail o.head length := by
  rw [o.reverseOn_tail_eq_edgeSwapTail, o.reverseOn_head_eq_edgeSwapHead, edgeLaplacian_swap]

/-- Applying a ring homomorphism to the values of a potential commutes with the weighted
Laplacian. -/
theorem edgeLaplacian_map {L : Type*} [DivisionRing L] (φ : K →+* L) (f : G.vertexSet → K) :
    edgeLaplacian L tail head length (φ ∘ f) = φ ∘ edgeLaplacian K tail head length f := by
  rw [edgeLaplacian_apply, edgeLaplacian_apply, edgeDifferential_map, edgeDivergence_map]

end Laplacian

/-! ### The energy form -/

section Energy

variable {k : Type*} [Field k] [Fintype G.edgeSet] [Fintype G.vertexSet]
  (tail head : G.edgeSet → G.vertexSet) (length : G.edgeSet → ℚ)

/-- Pairing a potential with the Laplacian of another gives the energy pairing of their
differentials: `∑ᵥ g v * Δ f v = (d g, d f)_ℓ`. -/
theorem sum_mul_edgeLaplacian (f g : G.vertexSet → k) :
    ∑ v, g v * edgeLaplacian k tail head length f v =
      edgePairing length (edgeDifferential tail head g) (edgeDifferential tail head f) := by
  simp only [edgeLaplacian_apply, sum_mul_edgeDivergence]

/-- The weighted Laplacian is symmetric for the standard pairing of potentials. -/
theorem sum_mul_edgeLaplacian_comm (f g : G.vertexSet → k) :
    ∑ v, g v * edgeLaplacian k tail head length f v =
      ∑ v, f v * edgeLaplacian k tail head length g v := by
  rw [sum_mul_edgeLaplacian, sum_mul_edgeLaplacian, edgePairing_comm]

end Energy

/-! ### Potentials constant on components -/

section Differential

/-- For an orientation, the potentials with zero edge differential are exactly those that factor
through the connected components of `G`. -/
theorem ker_edgeDifferentialLinear (R : Type*) [Semiring R] {A : Type w} [AddCommGroup A]
    [Module R A] (o : G.Orientation) :
    LinearMap.ker (edgeDifferentialLinear R (A := A) o.tail o.head) =
      LinearMap.range (LinearMap.funLeft R A G.toSimpleGraph.connectedComponentMk) := by
  ext f
  rw [mem_ker_edgeDifferentialLinear_iff, LinearMap.mem_range]
  constructor
  · intro h
    exact ⟨SimpleGraph.ConnectedComponent.lift f fun x y p _ ↦
      h x y (toSimpleGraph_reachable_iff.1 p.reachable), rfl⟩
  · rintro ⟨g, rfl⟩ x y hxy
    simp only [LinearMap.funLeft_apply, toSimpleGraph_connectedComponentMk_eq_iff.2 hxy]

/-- For an orientation of a multigraph with finitely many actual vertices, the potentials with
zero edge differential have `finrank` equal to the number of connected components. -/
theorem finrank_ker_edgeDifferentialLinear (R : Type*) [Ring R] [StrongRankCondition R]
    [Finite G.vertexSet] (o : G.Orientation) :
    Module.finrank R (LinearMap.ker (edgeDifferentialLinear R (A := R) o.tail o.head)) =
      G.componentCount := by
  have : Fintype G.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  rw [ker_edgeDifferentialLinear, LinearMap.finrank_range_of_inj
    (LinearMap.funLeft_injective_of_surjective _ _ _ fun C ↦ C.ind fun v ↦ ⟨v, rfl⟩),
    Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card,
    componentCount_eq_natCard_toSimpleGraph]

end Differential

/-! ### Kernel and rank -/

section Rank

variable {k : Type*} [Field k] [CharZero k] [Fintype G.edgeSet] (length : G.edgeSet → ℚ)

/-- For positive rational lengths over a field of characteristic zero, the weighted Laplacian
has the same kernel as the edge differential. The endpoint maps may be arbitrary and the vertex
set may be infinite. -/
theorem ker_edgeLaplacian (tail head : G.edgeSet → G.vertexSet) (hpos : ∀ e, 0 < length e) :
    LinearMap.ker (edgeLaplacian k tail head length) =
      LinearMap.ker (edgeDifferentialLinear k tail head) := by
  ext f
  simp only [LinearMap.mem_ker, edgeLaplacian_apply, edgeDifferentialLinear_apply]
  exact ⟨edgeDifferential_eq_zero_of_edgeDivergence_eq_zero tail head length hpos f,
    fun h ↦ by rw [h, map_zero]⟩

/-- For an orientation, positive rational lengths and a field of characteristic zero, a
potential has zero weighted Laplacian exactly when it is constant on each connected
component. -/
theorem edgeLaplacian_eq_zero_iff (o : G.Orientation) (hpos : ∀ e, 0 < length e)
    (f : G.vertexSet → k) :
    edgeLaplacian k o.tail o.head length f = 0 ↔
      ∀ x y : G.vertexSet, G.Reachable x y → f x = f y := by
  rw [← LinearMap.mem_ker, ker_edgeLaplacian length o.tail o.head hpos,
    mem_ker_edgeDifferentialLinear_iff]

/-- For an orientation and positive rational lengths over a field of characteristic zero, the
kernel of the weighted Laplacian has dimension the number of connected components. -/
theorem finrank_ker_edgeLaplacian [Finite G.vertexSet] (o : G.Orientation)
    (hpos : ∀ e, 0 < length e) :
    Module.finrank k (LinearMap.ker (edgeLaplacian k o.tail o.head length)) = G.componentCount := by
  rw [ker_edgeLaplacian length o.tail o.head hpos, finrank_ker_edgeDifferentialLinear]

/-- For an orientation and positive rational lengths over a field of characteristic zero, the
rank of the weighted Laplacian is the number of actual vertices minus the number of connected
components. -/
theorem finrank_range_edgeLaplacian [Finite G.vertexSet] (o : G.Orientation)
    (hpos : ∀ e, 0 < length e) :
    Module.finrank k (LinearMap.range (edgeLaplacian k o.tail o.head length)) =
      Nat.card G.vertexSet - G.componentCount := by
  have h := LinearMap.finrank_range_add_finrank_ker (edgeLaplacian k o.tail o.head length)
  have : Fintype G.vertexSet := Fintype.ofFinite _
  rw [finrank_ker_edgeLaplacian length o hpos, Module.finrank_fintype_fun_eq_card,
    Fintype.card_eq_nat_card] at h
  omega

/-- On a connected multigraph with `r` actual vertices, positive rational lengths and an
orientation, the weighted Laplacian has rank `r - 1` over every field of characteristic zero.
Applied to the induced orientation of a connected component, this gives the rank of the
Laplacian of each component. -/
theorem Connected.finrank_range_edgeLaplacian [Finite G.vertexSet] (hG : G.Connected)
    (o : G.Orientation) (hpos : ∀ e, 0 < length e) :
    Module.finrank k (LinearMap.range (edgeLaplacian k o.tail o.head length)) =
      Nat.card G.vertexSet - 1 := by
  rw [Graph.finrank_range_edgeLaplacian length o hpos, componentCount_eq_one_iff.2 hG]

end Rank

/-- A connected component `H` of a multigraph `G` with finitely many actual vertices, `r` of
them in `H`, carries the orientation and positive rational lengths restricted from `G`; its
weighted Laplacian has rank `r - 1` over every field of characteristic zero. -/
theorem IsConnectedComponentOf.finrank_range_edgeLaplacian {k : Type*} [Field k] [CharZero k]
    {H : Graph V E} [Finite G.vertexSet] [Fintype H.edgeSet] (hH : H.IsConnectedComponentOf G)
    (o : G.Orientation) (length : G.edgeSet → ℚ) (hpos : ∀ e, 0 < length e) :
    Module.finrank k (LinearMap.range (edgeLaplacian k (o.restrict hH.le).tail
        (o.restrict hH.le).head fun e ↦ length (Set.inclusion hH.le.edgeSet_mono e))) =
      Nat.card H.vertexSet - 1 :=
  have : Finite H.vertexSet := Finite.Set.subset _ hH.le.vertexSet_mono
  hH.connected.finrank_range_edgeLaplacian _ _ fun _ ↦ hpos _

end Graph
