/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Cayley.Sabidussi
public import TauCeti.Combinatorics.SimpleGraph.Transitive

/-!
# Vertex-transitive graphs are retracts of Cayley graphs

If a group `Γ` acts transitively on the vertices of a graph `G` by automorphisms, then `G` is a
retract of the Cayley graph `mulCayley (cayleySet Γ G v)` for every vertex `v`: the orbit map
`g ↦ g • v` is a homomorphism `r` onto `G`, and choosing for each vertex `x` a group element
carrying `v` to `x` gives a homomorphism `f` back with `r ∘ f = id`. Applied to the automorphism
group, every finite vertex-transitive graph on a nonempty vertex type is a retract of a Cayley
graph of a finite group. No connectivity is needed.

## Main results

* `SimpleGraph.exists_retraction_mulCayley_cayleySet`: a graph with a transitive group `Γ` of
  automorphisms is a retract of `mulCayley (cayleySet Γ G v)`, the retraction being
  `g ↦ g • v`.
* `SimpleGraph.exists_retraction_mulCayley` (Godsil–Royle, Theorem 3.9.1): a finite
  vertex-transitive graph on a nonempty vertex type is a retract of a Cayley graph
  `mulCayley S` of a finite group, with `S` symmetric and `1 ∉ S`.

The proof is adapted from B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/GraphSymmetryAndCayleyGraphs/Cayley.lean` (`exists_retraction_mulCayley`).

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Springer (2001), Theorem 3.9.1, p. 51.
-/

public section

open TauCeti
open scoped Pointwise

universe u

namespace SimpleGraph

/-- If a group `Γ` acts transitively on the vertices of `G` by automorphisms, then for every
vertex `v` the graph `G` is a retract of the Cayley graph `mulCayley (cayleySet Γ G v)`: the orbit
map `r g = g • v` is a homomorphism, and some homomorphism `f` satisfies `r (f x) = x`. -/
theorem exists_retraction_mulCayley_cayleySet {Γ : Type*} [Group Γ] {V : Type*}
    (G : SimpleGraph V) [MulAction Γ V]
    (hact : ∀ (g : Γ) ⦃x y : V⦄, G.Adj x y → G.Adj (g • x) (g • y))
    [MulAction.IsPretransitive Γ V] (v : V) :
    ∃ (f : G →g mulCayley (cayleySet Γ G v)) (r : mulCayley (cayleySet Γ G v) →g G),
      (∀ g, r g = g • v) ∧ ∀ x, r (f x) = x := by
  choose f hf using MulAction.exists_smul_eq Γ v
  exact ⟨⟨f, fun {x y} hxy ↦ (mulCayley_cayleySet_adj G hact v _ _).2 (by simpa [hf] using hxy)⟩,
    ⟨(· • v), fun {g h} ↦ (mulCayley_cayleySet_adj G hact v g h).1⟩, fun _ ↦ rfl, hf⟩

/-- **A vertex-transitive graph is a retract of a Cayley graph** (Godsil–Royle, Theorem 3.9.1).
A finite vertex-transitive graph `G` on a nonempty vertex type admits a finite group `Γ'`, a
symmetric subset `S` avoiding `1` and homomorphisms `f : G →g mulCayley S`,
`r : mulCayley S →g G` with `r ∘ f = id`. Here `Γ'` is the automorphism group of `G`; Godsil and
Royle assume `G` connected, which the proof does not use. -/
theorem exists_retraction_mulCayley {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hvt : G.IsVertexTransitive) :
    ∃ (Γ' : Type u) (_ : Group Γ') (_ : Fintype Γ') (S : Set Γ') (f : G →g mulCayley S)
      (r : mulCayley S →g G), S⁻¹ = S ∧ (1 : Γ') ∉ S ∧ ∀ x, r (f x) = x := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hact (g : G ≃g G) ⦃x y : V⦄ (hxy : G.Adj x y) : G.Adj (g • x) (g • y) :=
    g.map_adj_iff.2 hxy
  have : MulAction.IsPretransitive (G ≃g G) V := isVertexTransitive_iff_isPretransitive.1 hvt
  have : Finite (G ≃g G) := Finite.of_injective _ RelIso.toEquiv_injective
  obtain ⟨f, r, -, hrf⟩ := exists_retraction_mulCayley_cayleySet G hact v
  exact ⟨G ≃g G, inferInstance, Fintype.ofFinite _, cayleySet (G ≃g G) G v, f, r,
    inv_cayleySet G hact v, one_notMem_cayleySet G v, hrf⟩

end SimpleGraph
