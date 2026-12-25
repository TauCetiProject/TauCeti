/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.Flow.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Nowhere-zero flows and the flow polynomial

A nowhere-zero flow on a finite simple graph `G` with values in an additive abelian group `Γ` is
a flow that is nonzero on every edge. For a finite group `Γ` the number of them is the value at
`|Γ|` of the flow polynomial
`∑_{A ⊆ E(G)} (-1) ^ (|E(G)| - |A|) * q ^ (|A| + c(A) - n)`, where `n` is the number of vertices
and `c(A) = SimpleGraph.numComponents A` the number of connected components of the graph on all
the vertices with edge set `A`: this is inclusion–exclusion over the set of edges on which a flow
vanishes, the flows supported in `A` numbering `|Γ| ^ (|A| + c(A) - n)`. In particular the number
of nowhere-zero flows depends on `Γ` only through its order, although the groups `ℤ/4` and
`ℤ/2 × ℤ/2`, say, are not isomorphic.

## Main definitions

* `SimpleGraph.IsNowhereZeroFlow G f`: `f` is a flow on `G`, nonzero on every edge.
* `SimpleGraph.flowPolynomial G`: the flow polynomial of a finite graph.

## Main results

* `SimpleGraph.eval_flowPolynomial`: the flow polynomial counts the nowhere-zero flows.
* `SimpleGraph.Iso.isNowhereZeroFlow_comp_iff`,
  `SimpleGraph.isNowhereZeroFlow_flowGroupRelabel_iff`: relabelling the vertices along a graph
  isomorphism preserves nowhere-zero flows, and `SimpleGraph.Iso.flowPolynomial_eq`: isomorphic
  graphs have the same flow polynomial.
* `SimpleGraph.natCard_isNowhereZeroFlow_congr`: groups of the same finite order have the same
  number of nowhere-zero flows.
* `SimpleGraph.IsNowhereZeroFlow.not_isBridge`: a graph with a nowhere-zero flow has no bridge
  among its edges, and `SimpleGraph.flowPolynomial_eq_zero_of_isBridge`: the flow polynomial of
  a finite graph with a bridge is zero.

## References

* W. T. Tutte, *A contribution to the theory of chromatic polynomials*, Canad. J. Math. 6
  (1954), 80–91.
* J. A. Ellis-Monaghan and C. Merino, *Graph polynomials and their applications I: the Tutte
  polynomial*, arXiv:0803.3079v2, Theorem 14.
-/

public section

open Finset Polynomial

namespace SimpleGraph

section Definition

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Γ : Type*} [AddCommGroup Γ]
  {f : V → V → Γ} {u v : V}

variable (G f) in
/-- `f` is a **nowhere-zero flow** on `G`: a flow that is nonzero on every edge. -/
def IsNowhereZeroFlow : Prop :=
  f ∈ G.flowGroup Γ ∧ ∀ ⦃u v⦄, G.Adj u v → f u v ≠ 0

/-- A nowhere-zero flow is a flow that is nonzero on every edge. -/
theorem isNowhereZeroFlow_def :
    G.IsNowhereZeroFlow f ↔ f ∈ G.flowGroup Γ ∧ ∀ ⦃u v⦄, G.Adj u v → f u v ≠ 0 := .rfl

/-- A function is a nowhere-zero flow exactly when it is skew-symmetric, sums to zero around
every vertex, and is nonzero exactly on the adjacent pairs. -/
theorem isNowhereZeroFlow_iff : G.IsNowhereZeroFlow f ↔
    (∀ u v, f u v ≠ 0 ↔ G.Adj u v) ∧ (∀ u v, f v u = -f u v) ∧ ∀ u, ∑ v, f u v = 0 := by
  simp only [isNowhereZeroFlow_def, mem_flowGroup_iff]
  grind

/-- The ends of an edge that carries a nowhere-zero flow are joined by a second path. -/
theorem IsNowhereZeroFlow.not_isBridge (hf : G.IsNowhereZeroFlow f) (huv : G.Adj u v) :
    ¬G.IsBridge s(u, v) :=
  fun h ↦ hf.2 huv (h.eq_zero_of_mem_flowGroup hf.1)

section Relabel

variable {W : Type*} [Fintype W] {K : SimpleGraph W}

/-- A function on pairs of vertices is a nowhere-zero flow exactly when it is one after
relabelling the vertices along a graph isomorphism. -/
theorem Iso.isNowhereZeroFlow_comp_iff (e : G ≃g K) {f : W → W → Γ} :
    G.IsNowhereZeroFlow (fun u v ↦ f (e u) (e v)) ↔ K.IsNowhereZeroFlow f := by
  rw [isNowhereZeroFlow_def, isNowhereZeroFlow_def, e.comp_mem_flowGroup_iff]
  simp only [e.surjective.forall, e.map_adj_iff]

/-- A relabelled flow is nowhere zero exactly when the original flow is. -/
@[simp]
theorem isNowhereZeroFlow_flowGroupRelabel_iff (e : G ≃g K) (f : G.flowGroup Γ) :
    K.IsNowhereZeroFlow (flowGroupRelabel Γ e f).val ↔ G.IsNowhereZeroFlow f.val := by
  rw [← e.isNowhereZeroFlow_comp_iff]
  simp only [flowGroupRelabel_apply, RelIso.symm_apply_apply]

end Relabel

end Definition

variable {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]

/-- The **flow polynomial** of a finite graph with `n` vertices,
`∑_{A ⊆ E(G)} (-1) ^ (|E(G)| - |A|) * X ^ (|A| + c(A) - n)`, where `c(A)` is the number of
connected components of the graph on all the vertices with edge set `A`.

The vertex type is meant to be finite, although the definition only needs finitely many edges. On
an infinite vertex type `numComponents A` and `Nat.card V` are both `0`, and the sum is the junk
value `(X - 1) ^ |E(G)|`. -/
noncomputable def flowPolynomial : ℤ[X] :=
  ∑ A ∈ G.edgeFinset.powerset,
    (-1) ^ (#G.edgeFinset - #A) * X ^ (#A + numComponents (A : Set (Sym2 V)) - Nat.card V)

/-- The flow polynomial as a sum over the sets of edges. -/
theorem flowPolynomial_def : G.flowPolynomial = ∑ A ∈ G.edgeFinset.powerset,
    (-1) ^ (#G.edgeFinset - #A) * X ^ (#A + numComponents (A : Set (Sym2 V)) - Nat.card V) :=
  (rfl)

/-- The flow polynomial of a graph without edges is `1`, the count of the zero flow. -/
@[simp]
theorem flowPolynomial_bot [Fintype (⊥ : SimpleGraph V).edgeSet] :
    (⊥ : SimpleGraph V).flowPolynomial = 1 := by
  rw [flowPolynomial, edgeFinset_eq_empty.2 rfl]
  simp

variable {G} in
/-- Isomorphic graphs have the same flow polynomial. -/
theorem Iso.flowPolynomial_eq {W : Type*} {H : SimpleGraph W} [Fintype H.edgeSet] (e : G ≃g H) :
    G.flowPolynomial = H.flowPolynomial := by
  classical
  have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  have hE : H.edgeFinset = G.edgeFinset.image (Sym2.map e) :=
    Finset.coe_injective (by simpa using (Iso.bijOn_edgeSet e).image_eq.symm)
  rw [flowPolynomial_def, flowPolynomial_def, hE, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective hinj).injOn]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hc : numComponents (Sym2.map e '' A) = numComponents (A : Set (Sym2 V)) :=
    numComponents_image_map e.toEquiv _
  rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
    Finset.coe_image, hc, Nat.card_congr e.toEquiv]

variable [Fintype V] {Γ : Type*} [AddCommGroup Γ]

/-- The number of flows on `G` that vanish on every edge of `t`. -/
private lemma natCard_flowGroup_deleteEdges [DecidableEq V] (t : Finset (Sym2 V)) :
    Nat.card ((G.deleteEdges t).flowGroup Γ) = Nat.card Γ ^
      (#(G.edgeFinset \ t) + numComponents ((G.edgeFinset \ t : Finset _) : Set (Sym2 V)) -
        Nat.card V) := by
  have hE : (G.deleteEdges t).edgeSet = (G.edgeFinset \ t : Finset _) := by simp
  rw [natCard_flowGroup, numComponents_def, ← hE, fromEdgeSet_edgeSet, hE, Set.ncard_coe_finset]

omit [Fintype G.edgeSet] in
variable {G} in
/-- A finite set `s` of flows on `G` that consists of the flows with a property `p`, which only
flows have, has as many elements as there are functions with that property. -/
private lemma natCard_subtype_eq_card {p : (V → V → Γ) → Prop} {s : Finset (G.flowGroup Γ)}
    (hs : ∀ f : G.flowGroup Γ, f ∈ s ↔ p f) (hp : ∀ f, p f → f ∈ G.flowGroup Γ) :
    Nat.card {f // p f} = #s := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((Equiv.subtypeEquivRight hs).trans (Equiv.subtypeSubtypeEquivSubtype
    (p := (· ∈ G.flowGroup Γ)) (q := p) fun hf ↦ hp _ hf)).symm

open Classical in
/-- The nowhere-zero flows on `G` are the flows lying in none of the groups of flows on
`G.deleteEdges {e}`, for `e` an edge of `G`. -/
private lemma natCard_isNowhereZeroFlow_eq_card_inf [Fintype (G.flowGroup Γ)] :
    Nat.card {f : V → V → Γ // G.IsNowhereZeroFlow f} =
      #(G.edgeFinset.inf fun e ↦ ({f : G.flowGroup Γ |
        (f : V → V → Γ) ∈ (G.deleteEdges {e}).flowGroup Γ} : Finset _)ᶜ) := by
  refine natCard_subtype_eq_card (fun f ↦ ?_) fun f hf ↦ hf.1
  simp only [Finset.mem_inf, mem_compl, mem_filter, mem_univ, true_and, mem_edgeFinset,
    Sym2.forall, mem_edgeSet, mem_flowGroup_deleteEdges_singleton_iff, f.property,
    isNowhereZeroFlow_def, ne_eq]

omit [Fintype G.edgeSet] in
open Classical in
/-- The flows on `G` that vanish on every edge of `t` are the flows on `G.deleteEdges t`. -/
private lemma card_inf_flowGroup [Fintype (G.flowGroup Γ)] (t : Finset (Sym2 V)) :
    #(t.inf fun e ↦ ({f : G.flowGroup Γ |
      (f : V → V → Γ) ∈ (G.deleteEdges {e}).flowGroup Γ} : Finset _)) =
        Nat.card ((G.deleteEdges t).flowGroup Γ) := by
  refine (natCard_subtype_eq_card (p := (· ∈ (G.deleteEdges t).flowGroup Γ)) (fun f ↦ ?_)
    fun f hf ↦ flowGroup_mono (deleteEdges_le _) hf).symm
  simp only [Finset.mem_inf, mem_filter, mem_univ, true_and, f.property,
    mem_flowGroup_deleteEdges_iff, Set.mem_singleton_iff, mem_coe]
  exact ⟨fun h u v huv ↦ h _ huv u v rfl, fun h e he u v huv ↦ h u v (huv ▸ he)⟩

/-- **The flow polynomial counts nowhere-zero flows**: for every finite abelian group `Γ`, its
value at `|Γ|` is the number of nowhere-zero flows on `G` with values in `Γ`. -/
theorem eval_flowPolynomial (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    G.flowPolynomial.eval (Nat.card Γ : ℤ) =
      Nat.card {f : V → V → Γ // G.IsNowhereZeroFlow f} := by
  classical
  have := Fintype.ofFinite (G.flowGroup Γ)
  rw [natCard_isNowhereZeroFlow_eq_card_inf, inclusion_exclusion_card_inf_compl, flowPolynomial,
    eval_finsetSum]
  -- The flows supported in `A` are those that vanish on the edges outside `A`.
  refine sum_nbij' (G.edgeFinset \ ·) (G.edgeFinset \ ·) (by simp) (by simp)
    (fun A hA ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA))
    (fun A hA ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA)) fun A hA ↦ ?_
  rw [card_inf_flowGroup, natCard_flowGroup_deleteEdges,
    Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA), card_sdiff_of_subset (mem_powerset.1 hA)]
  simp

omit [Fintype G.edgeSet] in
/-- **Tutte's theorem**: two abelian groups of the same finite order have the same number of
nowhere-zero flows on a graph. -/
theorem natCard_isNowhereZeroFlow_congr {Γ' : Type*} [AddCommGroup Γ'] [Finite Γ]
    (h : Nat.card Γ = Nat.card Γ') :
    Nat.card {f : V → V → Γ // G.IsNowhereZeroFlow f} =
      Nat.card {f : V → V → Γ' // G.IsNowhereZeroFlow f} := by
  classical
  have : Finite Γ' := Nat.finite_of_card_ne_zero (h ▸ Nat.card_pos.ne')
  have h₁ := G.eval_flowPolynomial Γ
  rw [h, eval_flowPolynomial] at h₁
  exact_mod_cast h₁.symm

variable {G} in
omit [Fintype V] in
/-- The flow polynomial of a finite graph with a bridge is zero. -/
theorem flowPolynomial_eq_zero_of_isBridge [Finite V] {e : Sym2 V} (he : e ∈ G.edgeSet)
    (h : G.IsBridge e) : G.flowPolynomial = 0 := by
  have := Fintype.ofFinite V
  -- It vanishes at every positive integer, as there is no nowhere-zero flow.
  refine eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) (fun a b hab ↦ by simpa using hab) fun k ↦ ?_)
  have hk := G.eval_flowPolynomial (ZMod (k + 1))
  rw [Nat.card_zmod] at hk
  have : IsEmpty {f : V → V → ZMod (k + 1) // G.IsNowhereZeroFlow f} := by
    refine ⟨fun f ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v => exact f.property.not_isBridge he h
  simpa [IsRoot] using hk

end SimpleGraph
