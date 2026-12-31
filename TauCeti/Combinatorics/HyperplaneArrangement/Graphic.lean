/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Basic
public import TauCeti.Combinatorics.HyperplaneArrangement.Braid
public import TauCeti.Combinatorics.Matroid.Linear.CompleteGraph
public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Combinatorics.HyperplaneArrangement.Whitney

/-!
# The graphic arrangement

For a simple graph `G` on a linearly ordered vertex type `V`, the graphic arrangement
`TauCeti.Arrangement.graphicArrangement K G` in `V → K` consists of the hyperplanes `x u = x v`,
one for each edge `uv` of `G` with `u < v`, with normal vector `e_u - e_v`. A point lies on no
hyperplane exactly when it is a proper colouring of `G` with colours in `K`.

The arrangement is defined for every linearly ordered `V`. The results on hyperplanes, flats, the
complement and the characteristic polynomial assume that `V` is finite, as does the rest of this
overview.

Every subfamily of hyperplanes contains the constant vectors, so has a common point. The flat of a
set `B` of edges consists of the functions that are constant on the connected components of the
graph `(V, B)`, so its dimension is the number `c(B)` of these components. Whitney's formula for
arrangements, `χ(q) = ∑_B (-1)^|B| q^(dim ∩B)`, then becomes Whitney's expansion
`P_G(q) = ∑_B (-1)^|B| q^c(B)` of the chromatic polynomial: the characteristic polynomial of the
graphic arrangement is the chromatic polynomial of `G`, over every field.

## Main definitions

* `TauCeti.Arrangement.graphicArrangement`: the graphic arrangement of a graph.

## Main results

* `TauCeti.Arrangement.mem_complement_graphicArrangement_iff`: the points on no hyperplane are the
  proper colourings.
* `TauCeti.Arrangement.finrank_vectorSpan_flat_graphicArrangement`: the dimension of the flat of a
  set of edges is its number of connected components.
* `TauCeti.Arrangement.charPoly_graphicArrangement`: the characteristic polynomial of the graphic
  arrangement is the chromatic polynomial.
* `TauCeti.Arrangement.regions_graphicArrangement_top`: the graphic arrangement of the complete
  graph on `Fin n` has the regions of the braid arrangement, so it has `n!` regions
  (`TauCeti.Arrangement.ncard_regions_graphicArrangement_top`).

## Implementation notes

The definition and the computation of the dimension of a flat are adapted from those of the braid
arrangement, `TauCeti.Arrangement.braidArrangement` and
`TauCeti.Arrangement.finrank_vectorSpan_braidArrangement`, in
`TauCeti.Combinatorics.HyperplaneArrangement.Braid`: the edges of `G` replace the pairs `i < j`,
and the connected components replace the classes of an equivalence relation.

## References

* R. P. Stanley, *An introduction to hyperplane arrangements*, in *Geometric combinatorics*,
  IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, Definition 2.5 and Theorem 2.7.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook of
  enumerative combinatorics*, CRC Press, 2015, Theorem 6.3.5.
-/

public section

open Finset OrderDual Polynomial SimpleGraph

namespace TauCeti.Arrangement

variable {V : Type*} [LinearOrder V]

/-- The graphic arrangement of `G` in `V → K`: the hyperplanes `x u = x v`, indexed by the pairs
`u < v` of adjacent vertices, with normal vectors `e_u - e_v`. The edges `{u, v}` of these pairs are
exactly the edges of `G`, by `SimpleGraph.range_completeGraphEdge_adj`. -/
def graphicArrangement (K : Type*) [Ring K] [Nontrivial K] (G : SimpleGraph V) :
    Arrangement K {p : {p : V × V // p.1 < p.2} // G.Adj p.val.1 p.val.2} V where
  normal p := completeGraphVector K V p.val
  offset _ := 0
  normal_ne_zero p h := by
    have := congrFun h p.val.val.1
    simp [completeGraphVector_def, p.val.property.ne] at this

section Ring

variable {K : Type*} [Ring K] [Nontrivial K] {G : SimpleGraph V}

@[simp]
theorem graphicArrangement_normal (p : {p : {p : V × V // p.1 < p.2} // G.Adj p.val.1 p.val.2}) :
    (graphicArrangement K G).normal p = completeGraphVector K V p.val :=
  (rfl)

@[simp]
theorem graphicArrangement_offset (p : {p : {p : V × V // p.1 < p.2} // G.Adj p.val.1 p.val.2}) :
    (graphicArrangement K G).offset p = 0 :=
  (rfl)

variable [Fintype V]

/-- The hyperplane of the edge `uv`, `u < v`, is `x u = x v`. -/
@[simp high]
theorem mem_hyperplane_graphicArrangement_iff
    {p : {p : {p : V × V // p.1 < p.2} // G.Adj p.val.1 p.val.2}} {x : V → K} :
    x ∈ (graphicArrangement K G).hyperplane p ↔ x p.val.val.1 = x p.val.val.2 := by
  simp [completeGraphVector_def, sub_dotProduct, sub_eq_zero]

/-- The flat of a set of edges consists of the functions that agree at the two ends of each of
them. -/
@[simp high]
theorem mem_flat_graphicArrangement_iff
    {B : Finset {p : {p : V × V // p.1 < p.2} // G.Adj p.val.1 p.val.2}} {x : V → K} :
    x ∈ (graphicArrangement K G).flat B ↔ ∀ p ∈ B, x p.val.val.1 = x p.val.val.2 := by
  simp [completeGraphVector_def, sub_dotProduct, sub_eq_zero]

/-- The points on no hyperplane of the graphic arrangement are the proper colourings of `G` with
colours in `K`. -/
@[simp high]
theorem mem_complement_graphicArrangement_iff {x : V → K} :
    x ∈ (graphicArrangement K G).complement ↔ ∀ ⦃u v : V⦄, G.Adj u v → x u ≠ x v := by
  simp only [mem_complement, graphicArrangement_normal, graphicArrangement_offset,
    completeGraphVector_def, sub_dotProduct, single_one_dotProduct, sub_ne_zero, Subtype.forall,
    Prod.forall]
  refine ⟨fun h u v huv ↦ ?_, fun h u v _ huv ↦ h huv⟩
  rcases lt_or_gt_of_ne huv.ne with hlt | hlt
  · exact h u v hlt huv
  · exact (h v u hlt huv.symm).symm

/-- The flat of a set `B` of edges is the space of functions that are constant on the connected
components of the graph `(V, B)`. -/
private theorem flat_graphicArrangement_eq_range
    (B : Finset {p : {p : V × V // p.1 < p.2} // G.Adj p.val.1 p.val.2}) :
    (graphicArrangement K G).flat B =
      ((LinearMap.funLeft K K (fromEdgeSet
        (B.image fun p ↦ completeGraphEdge p.val : Set (Sym2 V))).connectedComponentMk).range
          |>.toAffineSubspace) := by
  ext x
  rw [mem_flat_graphicArrangement_iff, SetLike.mem_coe, Submodule.mem_toAffineSubspace,
    LinearMap.mem_range]
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- A function agreeing at the ends of the edges of `B` is constant along the edges of `(V, B)`.
    have hadj : ∀ ⦃v w : V⦄,
        (fromEdgeSet (B.image fun p ↦ completeGraphEdge p.val : Set (Sym2 V))).Adj v w →
          x v = x w := by
      intro v w hvw
      obtain ⟨p, hp, hpe⟩ := mem_image.1 (mem_coe.1 ((fromEdgeSet_adj _).1 hvw).1)
      rw [completeGraphEdge_def, Sym2.eq_iff] at hpe
      rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h p hp
      · exact (h p hp).symm
    exact ⟨(ConnectedComponent.funEquiv _ K).symm ⟨x, hadj⟩, funext fun v ↦ by
      rw [LinearMap.funLeft_apply, ConnectedComponent.funEquiv_symm_apply_mk]⟩
  · rintro ⟨y, rfl⟩ p hp
    simp only [LinearMap.funLeft_apply]
    have hpB := mem_image_of_mem (fun p ↦ completeGraphEdge p.val) hp
    rw [completeGraphEdge_def] at hpB
    exact congrArg y (ConnectedComponent.connectedComponentMk_eq_of_adj
      ((fromEdgeSet_adj _).2 ⟨mem_coe.2 hpB, p.val.property.ne⟩))

end Ring

/-- **The dimension of a flat of the graphic arrangement** is the number of connected components of
the graph on `V` whose edges are those of the flat. -/
theorem finrank_vectorSpan_flat_graphicArrangement {K : Type*} [Ring K] [StrongRankCondition K]
    [Fintype V] {G : SimpleGraph V}
    (B : Finset {p : {p : V × V // p.1 < p.2} // G.Adj p.val.1 p.val.2}) :
    Module.finrank K (vectorSpan K ((graphicArrangement K G).flat B)) =
      numComponents (B.image fun p ↦ completeGraphEdge p.val : Set (Sym2 V)) := by
  classical
  rw [flat_graphicArrangement_eq_range, ← AffineSubspace.direction_eq_vectorSpan,
    Submodule.toAffineSubspace_direction, LinearMap.finrank_range_of_inj
      (LinearMap.funLeft_injective_of_surjective _ _ _ fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩),
    Module.finrank_fintype_fun_eq_card, numComponents_def, Nat.card_eq_fintype_card]

/-- **The characteristic polynomial of the graphic arrangement** of `G` is the chromatic polynomial
of `G`, over every field. -/
@[simp]
theorem charPoly_graphicArrangement (K : Type*) [Field K] [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : (graphicArrangement K G).charPoly = G.chromaticPolynomial := by
  classical
  let f : {p : {p : V × V // p.1 < p.2} // G.Adj p.val.1 p.val.2} → Sym2 V :=
    fun p ↦ completeGraphEdge p.val
  have hf : Function.Injective f := fun p q h ↦ Subtype.ext (completeGraphEdge_injective h)
  have hE : G.edgeFinset = univ.image f := by
    rw [← coe_inj, coe_edgeFinset, coe_image, coe_univ, Set.image_univ]
    exact G.range_completeGraphEdge_adj.symm
  rw [charPoly_eq_sum, chromaticPolynomial_def, filter_true_of_mem fun B _ ↦
      ⟨0, mem_flat_graphicArrangement_iff.2 fun _ _ ↦ rfl⟩, hE, powerset_image,
    sum_image fun B _ C _ h ↦ image_injective hf h, powerset_univ]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [card_image_of_injective _ hf, finrank_vectorSpan_flat_graphicArrangement]

/-! ### The complete graph -/

/-- The graphic arrangement of the complete graph on `Fin n` has the complement of the braid
arrangement: the tuples with distinct coordinates. -/
theorem complement_graphicArrangement_top (K : Type*) [Ring K] [Nontrivial K] (n : ℕ) :
    (graphicArrangement K (⊤ : SimpleGraph (Fin n))).complement =
      (braidArrangement K n).complement := by
  ext x
  rw [mem_complement_graphicArrangement_iff, mem_complement_braidArrangement_iff]
  simp only [top_adj]
  exact ⟨fun h u v ↦ not_imp_not.1 (@h u v), fun h _ _ ↦ h.ne⟩

/-- The real graphic arrangement of the complete graph on `Fin n` has the regions of the braid
arrangement. -/
@[simp]
theorem regions_graphicArrangement_top (n : ℕ) :
    (graphicArrangement ℝ (⊤ : SimpleGraph (Fin n))).regions = (braidArrangement ℝ n).regions := by
  ext R
  simp only [mem_regions_iff, complement_graphicArrangement_top]

/-- The real graphic arrangement of the complete graph on `Fin n` has `n!` regions, one for each
ordering of the coordinates. -/
theorem ncard_regions_graphicArrangement_top (n : ℕ) :
    (graphicArrangement ℝ (⊤ : SimpleGraph (Fin n))).regions.ncard = n.factorial := by
  rw [regions_graphicArrangement_top, ncard_regions_braidArrangement]

/-! ### Examples -/

section Examples

/-- The graphic arrangement of the complete graph on `Fin n` has the characteristic polynomial of
the braid arrangement, the falling factorial `q (q - 1) ⋯ (q - n + 1)`. -/
example (K : Type*) [Field K] (n : ℕ) :
    (graphicArrangement K (⊤ : SimpleGraph (Fin n))).charPoly = descPochhammer ℤ n := by
  rw [charPoly_graphicArrangement, chromaticPolynomial_top, Nat.card_fin]

/-- The real graphic arrangement of the triangle has six regions, one for each ordering of the
three coordinates. -/
example : (graphicArrangement ℝ (⊤ : SimpleGraph (Fin 3))).regions.ncard = 6 :=
  ncard_regions_graphicArrangement_top 3

/-- The graph without edges on `Fin n` has the empty graphic arrangement, with `χ = qⁿ`. -/
example (K : Type*) [Field K] (n : ℕ) :
    (graphicArrangement K (⊥ : SimpleGraph (Fin n))).charPoly = X ^ n := by
  rw [charPoly_graphicArrangement, chromaticPolynomial_bot, Nat.card_fin]

end Examples

end TauCeti.Arrangement
