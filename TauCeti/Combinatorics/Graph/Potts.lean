/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Potts and Fortuin–Kasteleyn partition functions

For a finite multigraph with edge weights in a commutative semiring, `Graph.pottsPartition`
sums over vertex colourings, and `Graph.fkPartition` sums over spanning edge restrictions
using `Graph.componentCount`. The finite Fortuin–Kasteleyn expansion
`Graph.pottsPartition_eq_fkPartition` relates the two sums at a natural number of colours.

## References

* C. M. Fortuin and P. W. Kasteleyn, *On the random-cluster model. I. Introduction and
  relation to other models*, Physica 57 (1972), 536–564.
-/

public section

namespace Graph

variable {V E R : Type*} [CommSemiring R] (G : Graph V E)

open scoped Classical in
/-- The Potts partition function with `q` colours and edge weights `v`. An edge contributes
`1 + v e` when its endpoints have equal colours, and `1` otherwise. -/
noncomputable def pottsPartition [Fintype V(G)] [Fintype E(G)] (q : ℕ) (v : E(G) → R) : R :=
  ∑ σ : V(G) → Fin q, ∏ e : E(G),
    (1 + if ∀ x y : V(G), G.IsLink e x y → σ x = σ y then v e else 0)

open scoped Classical in
/-- The Potts partition function as a sum of products over all vertex colourings. -/
theorem pottsPartition_def [Fintype V(G)] [Fintype E(G)] (q : ℕ) (v : E(G) → R) :
    G.pottsPartition q v = ∑ σ : V(G) → Fin q, ∏ e : E(G),
      (1 + if ∀ x y : V(G), G.IsLink e x y → σ x = σ y then v e else 0) := by
  rw [pottsPartition]

/-- The Fortuin–Kasteleyn partition function, with a weight `Q` per component of the
spanning edge restriction and weight `v e` per retained edge. For graphs with finitely many
vertices, the exponent counts all components, including isolated vertices. -/
noncomputable def fkPartition [Fintype E(G)] (Q : R) (v : E(G) → R) : R :=
  ∑ A : Finset E(G), Q ^ (G.restrict (Subtype.val '' (A : Set E(G)))).componentCount *
    ∏ e ∈ A, v e

/-- The Fortuin–Kasteleyn partition function as a sum over all spanning edge restrictions. -/
theorem fkPartition_def [Fintype E(G)] (Q : R) (v : E(G) → R) :
    G.fkPartition Q v =
      ∑ A : Finset E(G), Q ^ (G.restrict (Subtype.val '' (A : Set E(G)))).componentCount *
        ∏ e ∈ A, v e := by
  rw [fkPartition]

/-- The Potts partition function equals the Fortuin–Kasteleyn partition function with
component weight the number of colours, including when there are no colours. -/
theorem pottsPartition_eq_fkPartition [Fintype V(G)] [Fintype E(G)] (q : ℕ) (v : E(G) → R) :
    G.pottsPartition q v = G.fkPartition (q : R) v := by
  classical
  let w (σ : V(G) → Fin q) (e : E(G)) :=
    if ∀ x y : V(G), G.IsLink e x y → σ x = σ y then v e else 0
  have hExpand (σ : V(G) → Fin q) :
      (∏ e : E(G), (1 + w σ e)) = ∑ A : Finset E(G), ∏ e ∈ A, w σ e := by
    simpa only [add_comm (1 : R), Finset.prod_const_one, mul_one] using
      (Fintype.prod_add (w σ) fun _ ↦ (1 : R))
  have hPotts : G.pottsPartition q v =
      ∑ σ : V(G) → Fin q, ∑ A : Finset E(G), ∏ e ∈ A, w σ e := by
    rw [pottsPartition_def]
    exact Finset.sum_congr rfl fun σ _ ↦ hExpand σ
  rw [hPotts, Finset.sum_comm, fkPartition_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  let P (σ : V(G) → Fin q) :=
    ∀ e ∈ (A : Set E(G)), ∀ x y : V(G), G.IsLink e x y → σ x = σ y
  have hprod (σ : V(G) → Fin q) :
      (∏ e ∈ A, w σ e) =
        if P σ then ∏ e ∈ A, v e else 0 := by
    by_cases h : P σ
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun e he ↦ ite_eq_left (h e he)
    · rw [ite_eq_right h]
      obtain ⟨e, he⟩ := not_forall.mp h
      obtain ⟨heA, hne⟩ := not_imp.mp he
      exact Finset.prod_eq_zero (Finset.mem_coe.mp heA) (ite_eq_right hne)
  simp_rw [hprod]
  let colorings : Fintype (Subtype P) := Fintype.ofFinite _
  rw [← Finset.sum_filter, Finset.sum_subtype (F := colorings) _ (fun σ ↦ by simp)]
  have hcard : Nat.card (Subtype P) =
      q ^ (G.restrict (Subtype.val '' (A : Set E(G)))).componentCount := by
    have : Finite V(G.restrict (Subtype.val '' (A : Set E(G)))) :=
      by rw [vertexSet_restrict]; infer_instance
    rw [← Nat.card_congr (G.restrictComponentColoringEquiv (A : Set E(G)) (Fin q)),
      Nat.card_fun, Nat.card_fin, componentCount_eq_natCard_toSimpleGraph]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    hcard, Nat.cast_pow]

end Graph
