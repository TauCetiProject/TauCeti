/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Smoothing
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Data.Fin.Rev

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
  surjective for every coefficient group (`TauCeti.DualGraph.coboundary_surjective`), and its
  solutions are unique once their value at one component is fixed
  (`TauCeti.DualGraph.existsUnique_coboundary_eq`).
* **Converse.** For a nonzero coefficient group the coboundary is surjective only for trees
  (`TauCeti.DualGraph.coboundary_surjective_iff`). A solution of `δ c = Pi.single e w` with `w ≠ 0`
  takes equal values on the two branches of every node but `e`, so `e` is separating. Conversely, if
  every node is separating, the construction above makes the coboundary with rational
  coefficients surjective, and its kernel contains the constants, so `#edges ≤ #vertices - 1`.

* `TauCeti.DualGraph.reverseMulCoboundary` describes changes of node ratios under frame changes.

## Coefficients varying over the graph

More generally, let `A v` be a module at every component (the sections on the component `Cᵥ`
of `ν^* F` for a vector bundle `F` on `C`), `T e` a module at every node (the fibre `Fₑ`) and
`ev e i : A (endpoint e i) → T e` linear evaluations at the two branches. The
**twisted coboundary** (`TauCeti.DualGraph.twistedCoboundary`)

`δ x e = ev e 0 (x (endpoint e 0)) - ev e 1 (x (endpoint e 1))`

is then the map `⊕ᵥ H⁰(Cᵥ, F) → ⊕ₑ Fₑ` in the long exact sequence

`0 → H⁰(C, F) → ⊕ᵥ H⁰(Cᵥ, F) → ⊕ₑ Fₑ → H¹(C, F) → ⊕ᵥ H¹(Cᵥ, F) → 0`

of the normalization sequence, so `H¹(C, F)` vanishes as soon as each component has
`H¹(Cᵥ, F) = 0` and `δ` is onto. The same map appears in the analytic definition of a regular
stable map, where the evaluation of the kernels of the component operators at the nodes must be
transverse to the diagonal. Its kernel consists of the families agreeing at every node
(`TauCeti.DualGraph.mem_ker_twistedCoboundary_iff`).

* **Trees.** The twisted coboundary is onto when the dual graph is a tree and every evaluation is
  onto (`TauCeti.DualGraph.twistedCoboundary_surjective_of_firstBetti_eq_zero`). The proof roots
  the tree at a vertex and orders it by the distance to the root. Every edge then has a *child*
  endpoint, one step farther from the root than the other endpoint, and distinct edges have
  distinct children (`TauCeti.DualGraph.exists_level_of_firstBetti_eq_zero`). The equation
  `δ x e = y e` is solved for the value of `x` at the child of `e`, one level at a time, using
  only that the evaluations at the children are onto
  (`TauCeti.DualGraph.twistedCoboundary_surjective_of_level`).

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Chapter 4, for
  the coboundary of a graph and the rank of its incidence matrix.
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, Proc. Sympos.
  Pure Math. 62, Part 2, AMS, 1997 (arXiv:alg-geom/9608011), proof of Lemma 10, for the
  normalization sequence of a tree of rational curves.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 6.2, for the evaluation at the nodes in the
  definition of a regular stable map.
-/

public section

namespace TauCeti

namespace DualGraph

open Finset

universe u v

variable {ι : Type v} (G : DualGraph.{u} ι)

section Constant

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

variable {M : Type*} [CommGroup M]

/-- Rescaling component frames by `c` multiplies each gluing ratio by
`c (G.endpoint e 1) / c (G.endpoint e 0)`. This reverses the order in `coboundary`
because the second component supplies the input to the gluing map. -/
def reverseMulCoboundary : (G.Vertex → M) →* (G.Edge → M) :=
  MonoidHom.toAdditive.symm <| (AddEquiv.funAdditive G.Edge M).symm.toAddMonoidHom.comp
    ((-G.coboundary ℤ (Additive M)).toAddMonoidHom.comp
      (AddEquiv.funAdditive G.Vertex M).toAddMonoidHom)

@[simp]
theorem reverseMulCoboundary_apply (c : G.Vertex → M) (e : G.Edge) :
    G.reverseMulCoboundary c e = c (G.endpoint e 1) / c (G.endpoint e 0) := by
  simp [reverseMulCoboundary, coboundary_apply]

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
private theorem coboundary_surjective_of_forall_ne
    (h : ∀ e, G.smoothingVertex {e}ᶜ (G.endpoint e 0) ≠ G.smoothingVertex {e}ᶜ (G.endpoint e 1)) :
    Function.Surjective (G.coboundary R W) := fun b ↦
  ⟨∑ e, fun v ↦ if G.smoothingVertex {e}ᶜ v = G.smoothingVertex {e}ᶜ (G.endpoint e 0)
    then b e else 0, by simp only [map_sum, G.coboundary_ite_smoothingVertex (h _),
      Finset.univ_sum_single]⟩

/-- If the coboundary with coefficients in a division ring is surjective, the graph is a tree:
the kernel contains the nonzero constants, so the range has dimension below `#vertices`. -/
private theorem firstBetti_eq_zero_of_coboundary_surjective {K : Type*} [DivisionRing K]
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
    G.firstBetti_eq_zero_of_coboundary_surjective (K := ℚ) (G.coboundary_surjective_of_forall_ne h)⟩

/-- **The coboundary of a tree is surjective**, for every coefficient group: any values at the
nodes are the differences at the nodes of values on the components. -/
theorem coboundary_surjective (h : G.firstBetti = 0) : Function.Surjective (G.coboundary R W) :=
  G.coboundary_surjective_of_forall_ne (G.smoothingVertex_compl_singleton_endpoint_ne h)

/-- **Only trees have surjective coboundary.** For a nonzero coefficient group `W`, the coboundary
of `G` is surjective exactly when the first Betti number of `G` vanishes. -/
theorem coboundary_surjective_iff [Nontrivial W] :
    Function.Surjective (G.coboundary R W) ↔ G.firstBetti = 0 := by
  refine ⟨fun hs ↦ ?_, G.coboundary_surjective⟩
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
  obtain ⟨c, hc⟩ := G.coboundary_surjective (R := R) h b
  refine ⟨c - Function.const G.Vertex (c v₀), ⟨by simp, by simp [hc]⟩, fun c' ⟨hc'₀, hc'⟩ ↦ ?_⟩
  -- Two solutions differ by a constant, which vanishing at `v₀` determines.
  obtain ⟨w, hw⟩ := (G.coboundary_eq_zero_iff (R := R)).mp
    (show G.coboundary R W (c' - c) = 0 by rw [map_sub, hc, hc', sub_self])
  have hw₀ : w = -c v₀ := by simpa [hc'₀] using (congrFun hw v₀).symm
  rw [sub_eq_iff_eq_add.mp hw, hw₀]
  ext v
  simp [sub_eq_add_neg, add_comm]

end Constant

/-! ### The coboundary with coefficients in modules over the components and nodes -/

section Twisted

variable {R : Type*} [Semiring R]
  {A : G.Vertex → Type*} [∀ v, AddCommGroup (A v)] [∀ v, Module R (A v)]
  {T : G.Edge → Type*} [∀ e, AddCommGroup (T e)] [∀ e, Module R (T e)]

/-- The **twisted coboundary** of a dual graph with coefficients: for modules `A v` at the vertices,
modules `T e` at the edges and linear evaluations `ev e i : A (endpoint e i) → T e` at the two
branches of every edge, the map `∏ᵥ A v → ∏ₑ T e` sending `x` to the differences
`ev e 0 (x (endpoint e 0)) - ev e 1 (x (endpoint e 1))`. For the sections on the components of a
nodal curve and their values at the nodes, it is the map of global sections in the normalization
sequence. -/
def twistedCoboundary (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e) : (∀ v, A v) →ₗ[R] ∀ e, T e :=
  LinearMap.pi fun e ↦
    ev e 0 ∘ₗ LinearMap.proj (G.endpoint e 0) - ev e 1 ∘ₗ LinearMap.proj (G.endpoint e 1)

variable {G}

@[simp]
theorem twistedCoboundary_apply (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e) (x : ∀ v, A v)
    (e : G.Edge) :
    G.twistedCoboundary ev x e = ev e 0 (x (G.endpoint e 0)) - ev e 1 (x (G.endpoint e 1)) :=
  (rfl)

/-- The kernel of the twisted coboundary consists of the families whose values at the two
branches of every node agree: for sections on the components of a nodal curve, the sections on
the curve. -/
theorem mem_ker_twistedCoboundary_iff {ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e} {x : ∀ v, A v} :
    x ∈ LinearMap.ker (G.twistedCoboundary ev) ↔
      ∀ e, ev e 0 (x (G.endpoint e 0)) = ev e 1 (x (G.endpoint e 1)) := by
  simp [funext_iff, sub_eq_zero]

/-- The twisted coboundary read from either branch of an edge: up to the sign `(-1)^i`, it is
the value at the branch `i` minus the value at the other branch. -/
private theorem twistedCoboundary_apply_eq_negOnePow_smul
    (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e) (x : ∀ v, A v) (e : G.Edge) (i : Fin 2) :
    G.twistedCoboundary ev x e =
      ((-1 : ℤ) ^ (i : ℕ)) •
        (ev e i (x (G.endpoint e i)) - ev e i.rev (x (G.endpoint e i.rev))) := by
  fin_cases i <;> simp

/-- A family changed only at vertices which are not endpoints of an edge has the same
twisted coboundary at that edge. -/
private theorem twistedCoboundary_update_apply_of_forall_ne
    (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e) (x : ∀ v, A v) {w : G.Vertex} (a : A w)
    {e : G.Edge} (he : ∀ i, G.endpoint e i ≠ w) :
    G.twistedCoboundary ev (Function.update x w a) e = G.twistedCoboundary ev x e := by
  simp [Function.update_of_ne (he _)]

/-- **The twisted coboundary is onto along a level function.** Suppose every edge `e` has a chosen
*child* endpoint `endpoint e (c e)`, at a strictly higher level than its other endpoint for a
function `h : G.Vertex → ℕ`, and that distinct edges have distinct children. If the evaluation
of every edge at its child is onto, then so is the twisted coboundary. -/
theorem twistedCoboundary_surjective_of_level (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e)
    (c : G.Edge → Fin 2) (h : G.Vertex → ℕ)
    (hc : ∀ e, h (G.endpoint e (c e).rev) < h (G.endpoint e (c e)))
    (hinj : Function.Injective fun e ↦ G.endpoint e (c e))
    (hev : ∀ e, Function.Surjective (ev e (c e))) :
    Function.Surjective (G.twistedCoboundary ev) := by
  intro y
  -- Solve the equations of the edges whose child has level at most `k`, by induction on `k`.
  suffices H : ∀ k, ∃ x : ∀ v, A v, ∀ e, h (G.endpoint e (c e)) ≤ k →
      G.twistedCoboundary ev x e = y e by
    obtain ⟨x, hx⟩ := H (Finset.univ.sup fun e ↦ h (G.endpoint e (c e)))
    exact ⟨x, funext fun e ↦ hx e (Finset.le_sup (f := fun e ↦ h (G.endpoint e (c e)))
      (Finset.mem_univ e))⟩
  intro k
  induction k with
  | zero => exact ⟨0, fun e he ↦ by have := hc e; omega⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    -- Add the edges whose child has level `k + 1` one at a time, changing `x` at their children.
    suffices H : ∀ s : Finset G.Edge, ∃ x' : ∀ v, A v, ∀ e,
        (h (G.endpoint e (c e)) ≤ k ∨ e ∈ s ∧ h (G.endpoint e (c e)) = k + 1) →
          G.twistedCoboundary ev x' e = y e by
      obtain ⟨x', hx'⟩ := H Finset.univ
      exact ⟨x', fun e he ↦ hx' e (by grind)⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨x, fun e he ↦ hx e (by simpa using he)⟩
    | insert e₀ s he₀ ihs =>
      obtain ⟨x', hx'⟩ := ihs
      by_cases hk : h (G.endpoint e₀ (c e₀)) = k + 1
      swap
      · exact ⟨x', fun e he ↦ hx' e (by grind)⟩
      -- The value at the child of `e₀` that solves the equation of `e₀`.
      obtain ⟨a, ha⟩ := hev e₀ (((-1 : ℤ) ^ ((c e₀ : Fin 2) : ℕ)) • y e₀ +
        ev e₀ (c e₀).rev (x' (G.endpoint e₀ (c e₀).rev)))
      refine ⟨Function.update x' (G.endpoint e₀ (c e₀)) a, fun e he ↦ ?_⟩
      by_cases hee₀ : e = e₀
      · subst hee₀
        have hne : G.endpoint e (c e).rev ≠ G.endpoint e (c e) := fun heq ↦ by
          have := hc e
          rw [heq] at this
          omega
        rw [twistedCoboundary_apply_eq_negOnePow_smul ev _ e (c e)]
        simp [hne, ha, smul_smul, ← mul_pow]
      · -- The other edges in the range do not meet the child of `e₀`.
        have hlev : h (G.endpoint e (c e)) ≤ k + 1 := by grind
        rw [twistedCoboundary_update_apply_of_forall_ne ev x' a
          (forall_endpoint_ne_of_ne_of_rev_ne (fun heq ↦ hee₀ (hinj heq)) fun heq ↦ by
            have := hc e
            rw [heq, hk] at this
            omega)]
        exact hx' e (by grind)

/-- In a dual graph, every vertex other than a root `r` has a neighbour one step closer to `r`,
joined to it by an edge. -/
private theorem exists_endpoint_rev_dist_add_one {r w : G.Vertex} (hw : w ≠ r) :
    ∃ e i, G.endpoint e i = w ∧
      G.toSimpleGraph.dist w r = G.toSimpleGraph.dist (G.endpoint e i.rev) r + 1 := by
  have hconn := G.toSimpleGraph_connected
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w r
  have hnil : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne hw
  have hadj := q.adj_snd hnil
  have hle : G.toSimpleGraph.dist q.snd r ≤ q.tail.length := SimpleGraph.dist_le _
  have htail := q.length_tail_add_one hnil
  have htri := hconn.dist_triangle (u := w) (v := q.snd) (w := r)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
  obtain ⟨e, ⟨he₀, he₁⟩ | ⟨he₀, he₁⟩⟩ := adj_iff.mp (G.toSimpleGraph_adj.mp hadj).right
  · exact ⟨e, 0, he₀, by simp only [Fin.isValue, Fin.rev_zero, Fin.reduceLast, he₁]; omega⟩
  · exact ⟨e, 1, he₁, by simp only [Fin.isValue, Fin.reduceRev, he₀]; omega⟩

variable (G) in
/-- **A dual graph of first Betti number zero is a rooted tree.** There are a level function
`h` and a choice of child endpoint `endpoint e (c e)` of every edge, one level above the other
endpoint, such that distinct edges have distinct children. The level is the distance to a root
in the underlying simple graph. -/
theorem exists_level_of_firstBetti_eq_zero (hG : G.firstBetti = 0) :
    ∃ (c : G.Edge → Fin 2) (h : G.Vertex → ℕ),
      (∀ e, h (G.endpoint e (c e)) = h (G.endpoint e (c e).rev) + 1) ∧
        Function.Injective fun e ↦ G.endpoint e (c e) := by
  classical
  let r : G.Vertex := Classical.arbitrary _
  let d : G.Vertex → ℕ := fun w ↦ G.toSimpleGraph.dist w r
  -- Every vertex other than the root has a parent edge, from it to a vertex closer to the root.
  choose p i hpi hpd using fun w : {w // w ≠ r} ↦ exists_endpoint_rev_dist_add_one w.property
  have hp : Function.Injective p := by
    intro w w' hww'
    by_contra hne
    have hne' : (w : G.Vertex) ≠ w' := Subtype.coe_ne_coe.mpr hne
    have hi : i w' = (i w).rev := by
      rcases Fin.fin_two_eq_or_eq_rev (i w) (i w') with h | h
      · exact absurd (by rw [← hpi w, ← hpi w', hww', h]) hne'
      · exact h
    have h₁ : G.endpoint (p w) (i w).rev = w' := by rw [hww', ← hi, hpi]
    have h₂ : G.endpoint (p w') (i w').rev = w := by rw [← hww', hi, Fin.rev_rev, hpi]
    have h₃ := hpd w
    have h₄ := hpd w'
    rw [h₁] at h₃
    rw [h₂] at h₄
    omega
  -- The parent edges are all the edges, since there is one fewer edge than vertices.
  have hcard : Fintype.card {w // w ≠ r} = Fintype.card G.Edge := by
    have := G.firstBetti_add_card_vertex
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have hbij := (Fintype.bijective_iff_injective_and_card p).mpr ⟨hp, hcard⟩
  let q := Equiv.ofBijective p hbij
  have hq : ∀ e, p (q.symm e) = e := Equiv.ofBijective_apply_symm_apply p hbij
  refine ⟨fun e ↦ i (q.symm e), d, fun e ↦ ?_, fun e e' hee' ↦ ?_⟩
  · have h₁ := hpd (q.symm e)
    have h₂ := hpi (q.symm e)
    rw [hq] at h₁ h₂
    simp only [d, h₂, h₁]
  · have h₁ := hpi (q.symm e)
    have h₂ := hpi (q.symm e')
    rw [hq] at h₁ h₂
    simp only at hee'
    rw [h₁, h₂] at hee'
    exact q.symm.injective (Subtype.ext hee')

/-- **The twisted coboundary of a tree is onto.** On a dual graph of first Betti number `0`, such
as the dual graph of a nodal curve of arithmetic genus `0`, the twisted coboundary
`∏ᵥ A v → ∏ₑ T e` is onto as soon as the evaluation of every edge at each of its two branches is
onto. For the sections on the
components of a nodal curve, this is the vanishing of the connecting map into `H¹` in the
normalization sequence. -/
theorem twistedCoboundary_surjective_of_firstBetti_eq_zero (hG : G.firstBetti = 0)
    (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e) (hev : ∀ e i, Function.Surjective (ev e i)) :
    Function.Surjective (G.twistedCoboundary ev) := by
  obtain ⟨c, h, hc, hinj⟩ := G.exists_level_of_firstBetti_eq_zero hG
  exact twistedCoboundary_surjective_of_level ev c h (fun e ↦ (hc e).symm ▸ Nat.lt_add_one _) hinj
    fun e ↦ hev e (c e)

end Twisted

end DualGraph

end TauCeti
