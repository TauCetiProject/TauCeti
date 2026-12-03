/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Normal Cayley graphs, circulants and products

These identities relate Cayley graphs to other graph constructions. For a connection set closed
under conjugation, right multiplication preserves adjacency. On an additive commutative group,
Mathlib's circulant graph is the additive Cayley graph. On a product group, the connection set
`S₁ × {1} ∪ {1} × S₂` gives the box product of the two Cayley graphs.

## Main results

* `TauCeti.mulCayley_adj_mul_right_iff`: right multiplication preserves adjacency when the
  connection set is closed under conjugation.
* `TauCeti.circulantGraph_eq_addCayley`: circulant graphs are additive Cayley graphs.
* `TauCeti.mulCayley_prod_eq_boxProd`: the Cayley graph of a product group with respect to
  `S₁ × {1} ∪ {1} × S₂` is the box product of the Cayley graphs.

The normal Cayley graph and product identities have additive forms
(`TauCeti.addCayley_adj_add_right_iff`, `TauCeti.addCayley_prod_eq_boxProd`).

The proofs of `mulCayley_adj_mul_right_iff` and `circulantGraph_eq_addCayley` are adapted from
`ASGT/GraphSymmetryAndCayleyGraphs/Cayley.lean` of lean-ASGT
(https://github.com/bjbraams/lean-ASGT).

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Springer (2001), Section 3.7, p. 48.
-/

public section

open SimpleGraph
open scoped Pointwise

namespace TauCeti

variable {Γ : Type*} [Group Γ]

/-- **Normal Cayley graphs.** When the connection set `S` is closed under conjugation, right
multiplication by every `g` is an automorphism of the Cayley graph `mulCayley S`. -/
@[to_additive /-- When the connection set `S` is closed under conjugation, right addition of
every `g` is an automorphism of the additive Cayley graph `addCayley S`. -/]
theorem mulCayley_adj_mul_right_iff {S : Set Γ} (hconj : ∀ g, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (g x y : Γ) : (mulCayley S).Adj (x * g) (y * g) ↔ (mulCayley S).Adj x y := by
  have hmem (t : Γ) : g⁻¹ * t * g ∈ S ↔ t ∈ S :=
    ⟨fun h ↦ by simpa [mul_assoc] using hconj g _ h, fun h ↦ by simpa using hconj g⁻¹ t h⟩
  have e1 : (x * g)⁻¹ * (y * g) = g⁻¹ * (x⁻¹ * y) * g := by simp [mul_assoc]
  have e2 : (y * g)⁻¹ * (x * g) = g⁻¹ * (y⁻¹ * x) * g := by simp [mul_assoc]
  rw [mulCayley_adj, mulCayley_adj, e1, e2, hmem, hmem, ne_eq, mul_left_inj]

/-- **Circulant graphs** are the additive Cayley graphs of commutative groups:
`circulantGraph s = addCayley s`. -/
theorem circulantGraph_eq_addCayley {A : Type*} [AddCommGroup A] (s : Set A) :
    circulantGraph s = addCayley s := by
  ext u v
  simp [circulantGraph_adj, addCayley_adj, neg_add_eq_sub, or_comm]

/-- **Cayley graphs of products.** The Cayley graph of `Γ₁ × Γ₂` with respect to
`S₁ × {1} ∪ {1} × S₂` is the box product of the Cayley graphs of `S₁` and `S₂`. -/
@[to_additive addCayley_prod_eq_boxProd /-- The additive Cayley graph of `Γ₁ × Γ₂` with respect
to `S₁ × {0} ∪ {0} × S₂` is the box product of the additive Cayley graphs of `S₁` and `S₂`. -/]
theorem mulCayley_prod_eq_boxProd {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (S₁ : Set Γ₁)
    (S₂ : Set Γ₂) : mulCayley (S₁ ×ˢ {1} ∪ {1} ×ˢ S₂) = mulCayley S₁ □ mulCayley S₂ := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [mulCayley_adj, boxProd_adj, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Prod.inv_mk, Prod.mk_mul_mk, ne_eq, Prod.mk.injEq, inv_mul_eq_one]
  grind

end TauCeti
