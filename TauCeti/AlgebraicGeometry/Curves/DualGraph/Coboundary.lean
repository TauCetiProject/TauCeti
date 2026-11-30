/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Data.Fin.Rev

/-!
# The coboundary of a dual graph with coefficients

Let `G` be the dual graph of a nodal curve `C`, with normalization `ν : ⊔ᵥ Cᵥ → C`. A coherent
sheaf `F` on `C`, such as the pullback `u* TX` of a tangent bundle along a stable map, sits in the
normalization sequence

`0 → F → ν_* ν^* F → ⊕ₑ Fₑ → 0`,

whose last map takes the difference of the values at the two branches of each node `e`. Its long
exact sequence reads

`0 → H⁰(C, F) → ⊕ᵥ H⁰(Cᵥ, F) → ⊕ₑ Fₑ → H¹(C, F) → ⊕ᵥ H¹(Cᵥ, F) → 0`,

so `H¹(C, F)` vanishes as soon as each component has `H¹(Cᵥ, F) = 0` and the middle map, the
*coboundary* of the dual graph, is onto. The same map appears in the analytic definition of a
regular stable map, where the evaluation of the kernels of the component operators at the nodes
must be transverse to the diagonal.

This file isolates the combinatorial part of that argument. Given a module `A v` at every vertex
(the sections on the component `Cᵥ`), a module `T e` at every edge (the fibre at the node `e`) and
linear evaluations `ev e i : A (endpoint e i) → T e` at the two branches, the coboundary is

`δ x e = ev e 0 (x (endpoint e 0)) - ev e 1 (x (endpoint e 1))`

(`TauCeti.DualGraph.coboundary`), whose kernel consists of the families agreeing at every node
(`TauCeti.DualGraph.mem_ker_coboundary_iff`). The main result is that the coboundary is onto
when the dual graph is a tree, that is, when its first Betti number vanishes, and every evaluation
is onto (`TauCeti.DualGraph.coboundary_surjective_of_firstBetti_eq_zero`). A genus-zero nodal
curve has arithmetic genus `0`, hence first Betti number `0`
(`TauCeti.DualGraph.arithmeticGenus_def`).

The proof roots the tree at a vertex and orders it by the distance to the root. Every edge then
has a *child* endpoint, one step farther from the root than the other endpoint, and distinct edges
have distinct children (`TauCeti.DualGraph.exists_level_of_firstBetti_eq_zero`). The equation
`δ x e = y e` is solved for the value of `x` at the child of `e`, one level at a time, using only
that the evaluations at the children are onto
(`TauCeti.DualGraph.coboundary_surjective_of_level`).

## Main definitions

* `TauCeti.DualGraph.coboundary`: the coboundary `∏ᵥ A v → ∏ₑ T e` of a dual graph with
  coefficients.

## Main results

* `TauCeti.DualGraph.mem_ker_coboundary_iff`: the kernel of the coboundary consists of the families
  with equal values at the two branches of every node.
* `TauCeti.DualGraph.exists_level_of_firstBetti_eq_zero`: a dual graph of first Betti number `0`
  has a level function and a choice of child endpoint of every edge, one level above the other
  endpoint, with distinct edges having distinct children.
* `TauCeti.DualGraph.coboundary_surjective_of_level`: given such a level function, the coboundary
  is onto as soon as the evaluations at the children are onto.
* `TauCeti.DualGraph.coboundary_surjective_of_firstBetti_eq_zero`: on a dual graph of first Betti
  number `0`, the coboundary is onto as soon as all evaluations are onto.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, Proc. Sympos.
  Pure Math. 62, Part 2, AMS, 1997, proof of Lemma 10, for the normalization sequence on a tree of
  rational curves.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 6.2, for the evaluation at the nodes in the
  definition of a regular stable map.
-/

public section

namespace TauCeti

namespace DualGraph

universe u v

variable {ι : Type v} (G : DualGraph.{u} ι) {R : Type*} [Semiring R]
  {A : G.Vertex → Type*} [∀ v, AddCommGroup (A v)] [∀ v, Module R (A v)]
  {T : G.Edge → Type*} [∀ e, AddCommGroup (T e)] [∀ e, Module R (T e)]

/-- The **coboundary** of a dual graph with coefficients: for modules `A v` at the vertices,
modules `T e` at the edges and linear evaluations `ev e i : A (endpoint e i) → T e` at the two
branches of every edge, the map `∏ᵥ A v → ∏ₑ T e` sending `x` to the differences
`ev e 0 (x (endpoint e 0)) - ev e 1 (x (endpoint e 1))`. For the sections on the components of a
nodal curve and their values at the nodes, it is the map of global sections in the normalization
sequence. -/
def coboundary (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e) : (∀ v, A v) →ₗ[R] ∀ e, T e :=
  LinearMap.pi fun e ↦
    ev e 0 ∘ₗ LinearMap.proj (G.endpoint e 0) - ev e 1 ∘ₗ LinearMap.proj (G.endpoint e 1)

variable {G}

@[simp]
theorem coboundary_apply (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e) (x : ∀ v, A v)
    (e : G.Edge) :
    G.coboundary ev x e = ev e 0 (x (G.endpoint e 0)) - ev e 1 (x (G.endpoint e 1)) :=
  (rfl)

/-- The kernel of the coboundary consists of the families whose values at the two branches of
every node agree: for sections on the components of a nodal curve, the sections on the curve. -/
theorem mem_ker_coboundary_iff {ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e} {x : ∀ v, A v} :
    x ∈ LinearMap.ker (G.coboundary ev) ↔
      ∀ e, ev e 0 (x (G.endpoint e 0)) = ev e 1 (x (G.endpoint e 1)) := by
  simp [funext_iff, sub_eq_zero]

/-- The coboundary read from either branch of an edge: up to the sign `(-1)^i`, it is the value
at the branch `i` minus the value at the other branch. -/
private theorem coboundary_apply_eq_negOnePow_smul (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e)
    (x : ∀ v, A v) (e : G.Edge) (i : Fin 2) :
    G.coboundary ev x e =
      ((-1 : ℤ) ^ (i : ℕ)) •
        (ev e i (x (G.endpoint e i)) - ev e i.rev (x (G.endpoint e i.rev))) := by
  fin_cases i <;> simp

/-- A family changed only at vertices which are not endpoints of an edge has the same
coboundary at that edge. -/
private theorem coboundary_update_apply_of_forall_ne
    (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e) (x : ∀ v, A v) {w : G.Vertex} (a : A w)
    {e : G.Edge} (he : ∀ i, G.endpoint e i ≠ w) :
    G.coboundary ev (Function.update x w a) e = G.coboundary ev x e := by
  simp [Function.update_of_ne (he _)]

/-- **The coboundary is onto along a level function.** Suppose every edge `e` has a chosen
*child* endpoint `endpoint e (c e)`, one level above its other endpoint for a function
`h : G.Vertex → ℕ`, and that distinct edges have distinct children. If the evaluation of every
edge at its child is onto, then so is the coboundary. -/
theorem coboundary_surjective_of_level (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e)
    (c : G.Edge → Fin 2) (h : G.Vertex → ℕ)
    (hc : ∀ e, h (G.endpoint e (c e)) = h (G.endpoint e (c e).rev) + 1)
    (hinj : Function.Injective fun e ↦ G.endpoint e (c e))
    (hev : ∀ e, Function.Surjective (ev e (c e))) :
    Function.Surjective (G.coboundary ev) := by
  intro y
  -- Solve the equations of the edges whose child has level at most `k`, by induction on `k`.
  suffices H : ∀ k, ∃ x : ∀ v, A v, ∀ e, h (G.endpoint e (c e)) ≤ k → G.coboundary ev x e = y e by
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
          G.coboundary ev x' e = y e by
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
        rw [coboundary_apply_eq_negOnePow_smul ev _ e (c e), Function.update_self,
          Function.update_of_ne hne, ha, add_sub_cancel_right, smul_smul, ← pow_add,
          ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
      · -- The other edges in the range do not meet the child of `e₀`.
        have hlev : h (G.endpoint e (c e)) ≤ k + 1 := by grind
        rw [coboundary_update_apply_of_forall_ne ev x' a fun i heq ↦ ?_]
        · exact hx' e (by grind)
        rcases Fin.fin_two_eq_or_eq_rev (c e) i with rfl | rfl
        · exact hee₀ (hinj heq)
        · have := hc e
          rw [heq, hk] at this
          omega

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
  · exact ⟨e, 0, he₀, by rw [show (0 : Fin 2).rev = 1 from rfl, he₁]; omega⟩
  · exact ⟨e, 1, he₁, by rw [show (1 : Fin 2).rev = 0 from rfl, he₀]; omega⟩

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
  let q := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hp, hcard⟩)
  refine ⟨fun e ↦ i (q.symm e), d, fun e ↦ ?_, fun e e' hee' ↦ ?_⟩
  · have h₁ := hpd (q.symm e)
    have h₂ := hpi (q.symm e)
    rw [show p (q.symm e) = e from q.apply_symm_apply e] at h₁ h₂
    simp only [d, h₂, h₁]
  · have h₁ := hpi (q.symm e)
    have h₂ := hpi (q.symm e')
    rw [show p (q.symm e) = e from q.apply_symm_apply e] at h₁
    rw [show p (q.symm e') = e' from q.apply_symm_apply e'] at h₂
    simp only at hee'
    rw [h₁, h₂] at hee'
    exact q.symm.injective (Subtype.ext hee')

/-- **The coboundary of a tree is onto.** On a dual graph of first Betti number `0`, such as the
dual graph of a nodal curve of arithmetic genus `0`, the coboundary `∏ᵥ A v → ∏ₑ T e` is onto as
soon as the evaluation of every edge at each of its two branches is onto. For the sections on the
components of a nodal curve, this is the vanishing of the connecting map into `H¹` in the
normalization sequence. -/
theorem coboundary_surjective_of_firstBetti_eq_zero (hG : G.firstBetti = 0)
    (ev : ∀ e i, A (G.endpoint e i) →ₗ[R] T e) (hev : ∀ e i, Function.Surjective (ev e i)) :
    Function.Surjective (G.coboundary ev) := by
  obtain ⟨c, h, hc, hinj⟩ := G.exists_level_of_firstBetti_eq_zero hG
  exact coboundary_surjective_of_level ev c h hc hinj fun e ↦ hev e (c e)

end DualGraph

end TauCeti
