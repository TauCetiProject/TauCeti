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
/-- The Potts weight of a colouring, with a factor of `1 + v e` for each monochromatic edge,
including every loop. -/
noncomputable def pottsWeight [Fintype E(G)] {C : Type*} (v : E(G) → R) (σ : V(G) → C) : R :=
  ∏ e : E(G), (1 + if ∀ x y : V(G), G.IsLink e x y → σ x = σ y then v e else 0)

open scoped Classical in
/-- The product formula for the Potts weight. -/
theorem pottsWeight_def [Fintype E(G)] {C : Type*} (v : E(G) → R) (σ : V(G) → C) :
    G.pottsWeight v σ =
      ∏ e : E(G), (1 + if ∀ x y : V(G), G.IsLink e x y → σ x = σ y then v e else 0) := by
  rw [pottsWeight]

/-- An injective change of colours preserves the Potts weight. -/
theorem pottsWeight_comp_of_injective [Fintype E(G)] {C D : Type*} (v : E(G) → R)
    (σ : V(G) → C) {g : C → D} (hg : Function.Injective g) :
    G.pottsWeight v (g ∘ σ) = G.pottsWeight v σ := by
  classical
  simp only [pottsWeight_def, Function.comp_apply, hg.eq_iff]

/-- A constant colouring contributes a factor of `1 + v e` for every edge. -/
@[simp] theorem pottsWeight_const [Fintype E(G)] {C : Type*} (v : E(G) → R) (c : C) :
    G.pottsWeight v (fun _ ↦ c) = ∏ e : E(G), (1 + v e) := by
  simp [pottsWeight_def]

open scoped Classical in
/-- The Potts partition function with `q` colours and edge weights `v`. An edge contributes
`1 + v e` when its endpoints have equal colours, and `1` otherwise. -/
noncomputable def pottsPartition [Fintype V(G)] [Fintype E(G)] (q : ℕ) (v : E(G) → R) : R :=
  ∑ σ : V(G) → Fin q, G.pottsWeight v σ

open scoped Classical in
/-- The free partition function sums the weights of all colourings. -/
theorem pottsPartition_eq_sum_pottsWeight [Fintype V(G)] [Fintype E(G)] (q : ℕ) (v : E(G) → R) :
    G.pottsPartition q v = ∑ σ : V(G) → Fin q, G.pottsWeight v σ := by
  rw [pottsPartition]

open scoped Classical in
/-- The Potts partition function as a sum of products over all vertex colourings. -/
theorem pottsPartition_def [Fintype V(G)] [Fintype E(G)] (q : ℕ) (v : E(G) → R) :
    G.pottsPartition q v = ∑ σ : V(G) → Fin q, ∏ e : E(G),
      (1 + if ∀ x y : V(G), G.IsLink e x y → σ x = σ y then v e else 0) := by
  rw [pottsPartition]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [pottsWeight_def]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  split_ifs <;> rfl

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
    rw [Finset.prod_one_add, Finset.powerset_univ]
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
    simp only [w, P, Finset.prod_ite_zero, Finset.mem_coe]
    split_ifs <;> rfl
  simp_rw [hprod]
  have : Finite V(G.restrict (Subtype.val '' (A : Set E(G)))) :=
    by rw [vertexSet_restrict]; infer_instance
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hFilter : (Finset.univ.filter P).card = Nat.card (Subtype P) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hFilter, G.natCard_colorings_eq_pow_componentCount (A : Set E(G)) (Fin q),
    Nat.card_fin, Nat.cast_pow]

end Graph
