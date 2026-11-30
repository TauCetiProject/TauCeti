/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Smoothing
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The coboundary of a dual graph

Let `G` be the dual graph of a nodal curve and `W` an additive group. A function `c` assigning
an element of `W` to every component determines, at every node `e`, the difference
`c (endpoint e 0) - c (endpoint e 1)` of its values on the two branches. This is the
**coboundary** `δ : (Vertex → W) → (Edge → W)` of the graph (`TauCeti.DualGraph.coboundary`): its
kernel is the zeroth cohomology of the graph with coefficients in `W`, and its cokernel the first.

For a nodal curve `C` with normalization `ν : C' → C` and a vector bundle `E` on `C`, the
normalization sequence `0 ⟶ E ⟶ ν_* ν^* E ⟶ ⊕ₚ Eₚ ⟶ 0`, the last sum over the nodes, shows that
`H¹(C, E)` is the sum of the `H¹` of the components as soon as sections of `ν^* E` on the
components take arbitrary differences at the nodes. Suppose that the fibres of `E` at the nodes
are all identified with one group `W`, and that `ν^* E` is trivial with fibre `W` on every
component but one, `v₀`, as `u^* TX` is on the components contracted by a map `u` when `TX` is the
tangent bundle of a manifold modelled on `W`. A section vanishing on `v₀` and constant on the
other components has, as its differences at the nodes, the coboundary of its values. So such
sections take arbitrary differences at the nodes as soon as `δ c = b` has a solution vanishing at
`v₀` for every `b`, which is the case for trees.

* **Kernel.** The graph is connected, so `δ c = 0` exactly when `c` is constant
  (`TauCeti.DualGraph.coboundary_eq_zero_iff`).
* **Trees.** A graph is a tree, that is, its first Betti number `#edges + 1 - #vertices`
  vanishes, exactly when every node is separating: cutting it leaves its two branches on different
  pieces (`TauCeti.DualGraph.firstBetti_eq_zero_iff_forall_smoothingVertex_ne`). For a separating
  node `e`, the function equal to `w` on the piece of the first branch and to `0` elsewhere has
  coboundary `w` at `e` and `0` at every other node. Summing these, the coboundary of a tree is
  surjective for every coefficient group (`TauCeti.DualGraph.surjective_coboundary`), and its
  solutions are unique once their value at one component is fixed
  (`TauCeti.DualGraph.existsUnique_coboundary_eq`).
* **Converse.** For a nonzero coefficient group the coboundary is surjective only for trees
  (`TauCeti.DualGraph.surjective_coboundary_iff`). A solution of `δ c = Pi.single e w` with `w ≠ 0`
  takes equal values on the two branches of every node but `e`, so `e` is separating. Conversely, if
  every node is separating, the construction above makes the coboundary with rational
  coefficients surjective, and its kernel contains the constants, so `#edges ≤ #vertices - 1`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Chapter 4, for
  the coboundary of a graph and the rank of its incidence matrix.
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  arXiv:alg-geom/9608011, proof of Lemma 10, for the normalization sequence of a tree of rational
  curves.
-/

public section

namespace TauCeti

namespace DualGraph

open Finset

universe u v

variable {ι : Type v} (G : DualGraph.{u} ι)

/-! ### The coboundary -/

/-- The **coboundary** of a dual graph with coefficients in `W`: it sends a function `c` on the
components to the function on the nodes whose value at `e` is `c (endpoint e 0) - c (endpoint e 1)`,
the difference of the values of `c` on the two branches of the node. -/
def coboundary (R W : Type*) [Semiring R] [AddCommGroup W] [Module R W] :
    (G.Vertex → W) →ₗ[R] (G.Edge → W) where
  toFun c e := c (G.endpoint e 0) - c (G.endpoint e 1)
  map_add' _ _ := funext fun _ ↦ add_sub_add_comm _ _ _ _
  map_smul' r _ := funext fun _ ↦ (smul_sub r _ _).symm

variable {R W : Type*} [Semiring R] [AddCommGroup W] [Module R W]

/-- The value of the coboundary at a node is the difference of the values on its two branches. -/
@[simp]
theorem coboundary_apply (c : G.Vertex → W) (e : G.Edge) :
    G.coboundary R W c e = c (G.endpoint e 0) - c (G.endpoint e 1) :=
  (rfl)

/-- Constant functions have zero coboundary. -/
@[simp]
theorem coboundary_const (w : W) : G.coboundary R W (Function.const G.Vertex w) = 0 := by
  ext e
  simp

/-- **The kernel of the coboundary consists of the constant functions**, since the graph is
connected. -/
theorem coboundary_eq_zero_iff {c : G.Vertex → W} :
    G.coboundary R W c = 0 ↔ ∃ w, c = Function.const G.Vertex w := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ G.coboundary_const w⟩
  obtain ⟨v₀⟩ := G.vertexNonempty
  -- `c` agrees on the two branches of every node, so it factors through the single component of
  -- the curve smoothed along all its nodes.
  have hc (e : G.Edge) : c (G.endpoint e 0) = c (G.endpoint e 1) :=
    sub_eq_zero.mp (by simpa using congrFun h e)
  exact ⟨c v₀, funext fun v ↦ apply_eq_apply_of_smoothingVertex_eq c (fun e _ ↦ hc e)
    (G.smoothingVertex_univ_eq v v₀)⟩

/-! ### Trees -/

/-- **Every node of a tree is separating.** If the first Betti number of `G` vanishes, then
cutting a node `e` leaves its two branches on different pieces: they lie in different classes for
the relation generated by the other nodes. -/
theorem smoothingVertex_compl_singleton_endpoint_ne (h : G.firstBetti = 0) (e : G.Edge) :
    G.smoothingVertex {e}ᶜ (G.endpoint e 0) ≠ G.smoothingVertex {e}ᶜ (G.endpoint e 1) := by
  intro he
  -- Otherwise every node joins two components of the same piece, so there is only one piece.
  have hall (v : G.Vertex) :
      G.smoothingVertex {e}ᶜ v = G.smoothingVertex {e}ᶜ (G.endpoint e 0) := by
    refine apply_eq_apply_of_smoothingVertex_eq (G.smoothingVertex {e}ᶜ) (fun e' _ ↦ ?_)
      (G.smoothingVertex_univ_eq v (G.endpoint e 0))
    by_cases he' : e' = e
    · rw [he']
      exact he
    · exact G.smoothingVertex_endpoint {e}ᶜ (by simpa using he') 0 1
  -- That piece contains all components and only the nodes other than `e`, but it is connected.
  let P := G.smoothingComponent {e}ᶜ (G.smoothingVertex {e}ᶜ (G.endpoint e 0))
  have hV : Fintype.card G.Vertex ≤ Fintype.card P.Vertex :=
    Fintype.card_le_of_injective (fun v ↦ ⟨v, hall v⟩) fun a b h ↦ by
      simpa using congrArg Subtype.val h
  have hE : Fintype.card P.Edge ≤ ({e}ᶜ : Finset G.Edge).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun e' ↦ ⟨e'.val, e'.property.1⟩)
      fun a b h ↦ Subtype.ext (by simpa [Subtype.ext_iff] using h)
  rw [card_compl, card_singleton] at hE
  have hC := P.card_vertex_le_card_edge_add_one
  have hB := G.firstBetti_add_card_vertex
  have hpos : 0 < Fintype.card G.Edge := Fintype.card_pos_iff.mpr ⟨e⟩
  omega

/-- The function equal to `w` on the piece of the first branch of a separating node `e`, and to
`0` elsewhere, has coboundary `w` at `e` and `0` at every other node. -/
private theorem coboundary_ite_smoothingVertex {e : G.Edge}
    (he : G.smoothingVertex {e}ᶜ (G.endpoint e 0) ≠ G.smoothingVertex {e}ᶜ (G.endpoint e 1))
    (w : W) :
    G.coboundary R W (fun v ↦ if G.smoothingVertex {e}ᶜ v = G.smoothingVertex {e}ᶜ
      (G.endpoint e 0) then w else 0) = Pi.single e w := by
  ext e'
  by_cases he' : e' = e
  · subst he'
    simp [he.symm]
  · rw [coboundary_apply, Pi.single_eq_of_ne he',
      G.smoothingVertex_endpoint {e}ᶜ (by simpa using he') 0 1, sub_self]

/-- If every node is separating, the coboundary is surjective: the values `b` at the nodes are the
coboundary of the sum over `e` of the functions equal to `b e` on the piece of the first branch
of `e` and to `0` elsewhere. -/
private theorem surjective_coboundary_of_forall_ne
    (h : ∀ e, G.smoothingVertex {e}ᶜ (G.endpoint e 0) ≠ G.smoothingVertex {e}ᶜ (G.endpoint e 1)) :
    Function.Surjective (G.coboundary R W) := fun b ↦
  ⟨∑ e, fun v ↦ if G.smoothingVertex {e}ᶜ v = G.smoothingVertex {e}ᶜ (G.endpoint e 0)
    then b e else 0, by simp only [map_sum, G.coboundary_ite_smoothingVertex (h _),
      Finset.univ_sum_single]⟩

/-- If the coboundary with coefficients in a division ring is surjective, the graph is a tree:
the kernel contains the nonzero constants, so the range has dimension below `#vertices`. -/
private theorem firstBetti_eq_zero_of_surjective_coboundary {K : Type*} [DivisionRing K]
    (hs : Function.Surjective (G.coboundary K K)) : G.firstBetti = 0 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (G.coboundary K K)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at hrank
  have hker : 1 ≤ Module.finrank K (LinearMap.ker (G.coboundary K K)) := by
    refine Submodule.one_le_finrank_iff.mpr fun hbot ↦ ?_
    obtain ⟨v₀⟩ := G.vertexNonempty
    have h1 : Function.const G.Vertex (1 : K) ∈ LinearMap.ker (G.coboundary K K) :=
      LinearMap.mem_ker.mpr (G.coboundary_const 1)
    rw [hbot, Submodule.mem_bot] at h1
    simpa using congrFun h1 v₀
  have hB := G.firstBetti_add_card_vertex
  omega

/-- **A graph is a tree exactly when every node is separating**: its first Betti number vanishes
if and only if cutting any node `e` leaves the two branches of `e` on different pieces. -/
theorem firstBetti_eq_zero_iff_forall_smoothingVertex_ne :
    G.firstBetti = 0 ↔
      ∀ e, G.smoothingVertex {e}ᶜ (G.endpoint e 0) ≠ G.smoothingVertex {e}ᶜ (G.endpoint e 1) :=
  ⟨G.smoothingVertex_compl_singleton_endpoint_ne, fun h ↦
    G.firstBetti_eq_zero_of_surjective_coboundary (K := ℚ) (G.surjective_coboundary_of_forall_ne h)⟩

/-- **The coboundary of a tree is surjective**, for every coefficient group: any values at the
nodes are the differences at the nodes of values on the components. -/
theorem surjective_coboundary (h : G.firstBetti = 0) : Function.Surjective (G.coboundary R W) :=
  G.surjective_coboundary_of_forall_ne (G.smoothingVertex_compl_singleton_endpoint_ne h)

/-- **Only trees have surjective coboundary.** For a nonzero coefficient group `W`, the coboundary
of `G` is surjective exactly when the first Betti number of `G` vanishes. -/
theorem surjective_coboundary_iff [Nontrivial W] :
    Function.Surjective (G.coboundary R W) ↔ G.firstBetti = 0 := by
  refine ⟨fun hs ↦ ?_, G.surjective_coboundary⟩
  refine G.firstBetti_eq_zero_iff_forall_smoothingVertex_ne.mpr fun e he ↦ ?_
  -- A function with coboundary `w ≠ 0` at `e` and `0` elsewhere agrees on the two branches of
  -- every node but `e`, so it takes the same value on the two branches of `e` too.
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨c, hc⟩ := hs (Pi.single e w)
  have hc' (e' : G.Edge) (he' : e' ∈ ({e}ᶜ : Finset G.Edge)) :
      c (G.endpoint e' 0) = c (G.endpoint e' 1) := by
    have := congrFun hc e'
    rw [coboundary_apply, Pi.single_eq_of_ne (by simpa using he')] at this
    exact sub_eq_zero.mp this
  have hce := congrFun hc e
  rw [coboundary_apply, Pi.single_eq_same,
    apply_eq_apply_of_smoothingVertex_eq c hc' he, sub_self] at hce
  exact hw hce.symm

/-- **Solutions of `δ c = b` on a tree**, normalized at a component. If the first Betti number
vanishes, then for all values `b` at the nodes and every component `v₀` there is exactly one
function `c` on the components which vanishes at `v₀` and has coboundary `b`. -/
theorem existsUnique_coboundary_eq (h : G.firstBetti = 0) (v₀ : G.Vertex) (b : G.Edge → W) :
    ∃! c : G.Vertex → W, c v₀ = 0 ∧ G.coboundary R W c = b := by
  obtain ⟨c, hc⟩ := G.surjective_coboundary (R := R) h b
  refine ⟨c - Function.const G.Vertex (c v₀), ⟨by simp, by simp [hc]⟩, fun c' ⟨hc'₀, hc'⟩ ↦ ?_⟩
  -- Two solutions differ by a constant, which vanishing at `v₀` determines.
  obtain ⟨w, hw⟩ := (G.coboundary_eq_zero_iff (R := R)).mp
    (show G.coboundary R W (c' - c) = 0 by rw [map_sub, hc, hc', sub_self])
  have hw₀ : w = -c v₀ := by simpa [hc'₀] using (congrFun hw v₀).symm
  rw [sub_eq_iff_eq_add.mp hw, hw₀]
  ext v
  simp [sub_eq_add_neg, add_comm]

end DualGraph

end TauCeti
