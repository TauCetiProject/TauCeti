/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.Transitive
import Mathlib.Logic.Equiv.Fintype

/-!
# Kneser graphs are vertex-transitive

An equivalence `e : α ≃ β` of ground types carries the `k`-subsets of `α` to the `k`-subsets of
`β` and keeps disjointness, so it induces an isomorphism of the Kneser graphs
`KG(α, k) ≃g KG(β, k)`. In this way the permutations of `α` act on `KG(α, k)` by automorphisms.
Any two `k`-subsets of `α` are carried to each other by a permutation of `α`, so this action is
transitive on the vertices: every Kneser graph is vertex-transitive, with no condition on `α`
(which may be infinite) or on `k`. In particular the Petersen graph `KG(5, 2)` is
vertex-transitive.

## Main definitions

* `TauCeti.kneserGraphIsoOfEquiv k e`: the isomorphism `KG(α, k) ≃g KG(β, k)` induced by an
  equivalence `e : α ≃ β`.

## Main results

* `TauCeti.kneserGraphIsoOfEquiv_refl`, `TauCeti.kneserGraphIsoOfEquiv_symm`,
  `TauCeti.kneserGraphIsoOfEquiv_trans`: the construction respects the identity, inverses and
  composition of equivalences.
* `TauCeti.kneserGraphIsoOfEquiv_one`, `TauCeti.kneserGraphIsoOfEquiv_mul`: on permutations of
  `α` it respects the identity and the product, so that the permutations of `α` act on
  `KG(α, k)` by automorphisms.
* `TauCeti.isVertexTransitive_kneserGraph`: every Kneser graph is vertex-transitive.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Sections 1.6 and 3.1.

The construction and the proof of vertex-transitivity are adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/GraphSymmetryAndCayleyGraphs/Automorphisms.lean`.
-/

public section

open SimpleGraph

namespace TauCeti

variable {α β γ : Type*} {k : ℕ}

/-- The isomorphism of Kneser graphs `KG(α, k) ≃g KG(β, k)` induced by an equivalence
`e : α ≃ β` of the ground types: it maps a `k`-subset of `α` to its image under `e`. -/
def kneserGraphIsoOfEquiv (k : ℕ) (e : α ≃ β) : kneserGraph α k ≃g kneserGraph β k where
  toEquiv := e.finsetCongr.subtypeEquiv fun s ↦ by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Equiv.finsetCongr_apply, Finset.card_map]
  map_rel_iff' {A B} := by
    rw [kneserGraph_adj, kneserGraph_adj, (Equiv.injective _).ne_iff]
    exact and_congr_right fun _ ↦ Finset.disjoint_map e.toEmbedding

/-- The isomorphism `kneserGraphIsoOfEquiv k e` maps a `k`-subset to its image under `e`. -/
@[simp]
theorem val_kneserGraphIsoOfEquiv_apply (k : ℕ) (e : α ≃ β) (A : {s : Finset α | s.card = k}) :
    (kneserGraphIsoOfEquiv k e A : Finset β) = (A : Finset α).map e.toEmbedding :=
  (rfl)

/-- The identity of the ground type induces the identity of the Kneser graph. -/
@[simp]
theorem kneserGraphIsoOfEquiv_refl (α : Type*) (k : ℕ) :
    kneserGraphIsoOfEquiv k (Equiv.refl α) = Iso.refl :=
  RelIso.ext fun A ↦ Subtype.ext <| by
    rw [val_kneserGraphIsoOfEquiv_apply, Equiv.refl_toEmbedding, Finset.map_refl,
      RelIso.refl_apply]

/-- The inverse of an equivalence of ground types induces the inverse isomorphism of Kneser
graphs. -/
@[simp]
theorem kneserGraphIsoOfEquiv_symm (k : ℕ) (e : α ≃ β) :
    (kneserGraphIsoOfEquiv k e).symm = kneserGraphIsoOfEquiv k e.symm :=
  RelIso.ext fun A ↦ (kneserGraphIsoOfEquiv k e).injective <| Subtype.ext <| by
    rw [RelIso.apply_symm_apply, val_kneserGraphIsoOfEquiv_apply,
      val_kneserGraphIsoOfEquiv_apply, Finset.map_map,
      Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding, Finset.map_refl]

/-- A composition of equivalences of ground types induces the composition of the isomorphisms of
Kneser graphs. -/
theorem kneserGraphIsoOfEquiv_trans (k : ℕ) (e : α ≃ β) (e' : β ≃ γ) :
    kneserGraphIsoOfEquiv k (e.trans e') =
      (kneserGraphIsoOfEquiv k e).trans (kneserGraphIsoOfEquiv k e') :=
  RelIso.ext fun A ↦ Subtype.ext <| by
    rw [RelIso.trans_apply, val_kneserGraphIsoOfEquiv_apply, val_kneserGraphIsoOfEquiv_apply,
      val_kneserGraphIsoOfEquiv_apply, Finset.map_map, Equiv.trans_toEmbedding]

/-- The identity permutation of the ground type induces the identity automorphism of the Kneser
graph. -/
@[simp]
theorem kneserGraphIsoOfEquiv_one (α : Type*) (k : ℕ) :
    kneserGraphIsoOfEquiv k (1 : Equiv.Perm α) = 1 :=
  kneserGraphIsoOfEquiv_refl α k

/-- A product of permutations of the ground type induces the product of the automorphisms of the
Kneser graph. -/
@[simp]
theorem kneserGraphIsoOfEquiv_mul (k : ℕ) (σ τ : Equiv.Perm α) :
    kneserGraphIsoOfEquiv k (σ * τ) = kneserGraphIsoOfEquiv k σ * kneserGraphIsoOfEquiv k τ :=
  kneserGraphIsoOfEquiv_trans k τ σ

/-- **Kneser graphs are vertex-transitive**: the permutations of the ground type `α`, acting
through `kneserGraphIsoOfEquiv`, are transitive on the `k`-subsets of `α`, for every type `α` and
every `k`. -/
theorem isVertexTransitive_kneserGraph (α : Type*) (k : ℕ) :
    (kneserGraph α k).IsVertexTransitive := by
  classical
  refine isVertexTransitive_iff.2 fun A B ↦ ?_
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (A : Finset α) (B : Finset α)
    (A.property.trans B.property.symm)
  exact ⟨kneserGraphIsoOfEquiv k σ, Subtype.ext hσ⟩

end TauCeti
