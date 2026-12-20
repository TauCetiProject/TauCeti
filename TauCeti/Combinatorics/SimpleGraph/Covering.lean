/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Coverings of graphs

A homomorphism `f : G →g H` of simple graphs is a covering when it is surjective and maps the
neighbourhood of every vertex bijectively onto the neighbourhood of its image. Pulling functions
back along a covering intertwines the adjacency matrices: `A_G (u ∘ f) = (A_H u) ∘ f`. In
particular adjacency eigenvectors of `H` pull back to eigenvectors of `G` for the same eigenvalue,
and, since pulling back is injective, the characteristic polynomial of `A_H` divides that of
`A_G`: the spectrum of the base is contained in that of the cover, with multiplicity. A covering
preserves degrees, so a covering of a regular graph is regular. Over a connected base all fibres
of a covering have the same size, and coverings compose.

## Main definitions

* `SimpleGraph.Hom.IsCovering`: `f : G →g H` is a covering.
* `SimpleGraph.Hom.IsCovering.fiberEquivOfAdj`: the bijection between the fibres of a covering
  over adjacent vertices.
* `SimpleGraph.Hom.IsCovering.isoOfInjective`: the isomorphism given by an injective covering.

## Main results

* `SimpleGraph.Hom.IsCovering.adjMatrix_mulVec_comp_eq`: `A_G (u ∘ f) = (A_H u) ∘ f`.
* `SimpleGraph.Hom.IsCovering.adjMatrix_mulVec_comp`: eigenvectors of `A_H` pull back to
  eigenvectors of `A_G` for the same eigenvalue.
* `SimpleGraph.Hom.IsCovering.charpoly_dvd`: the characteristic polynomial of `A_H` divides that
  of `A_G`, over every commutative ring.
* `SimpleGraph.Hom.IsCovering.degree_eq`, `SimpleGraph.Hom.IsCovering.isRegularOfDegree`: a
  covering preserves degrees, so a covering of a `d`-regular graph is `d`-regular.
* `SimpleGraph.Hom.IsCovering.exists_adj_of_adj`: edges of the base lift to the cover.
* `SimpleGraph.Hom.IsCovering.eq_of_adj_of_adj`: a vertex of the cover has at most one neighbour
  over each vertex of the base.
* `SimpleGraph.Hom.IsCovering.card_fiber_eq_of_reachable`: fibres over reachable vertices have
  the same size.
* `SimpleGraph.Hom.IsCovering.exists_card_fiber_eq`: a covering of a preconnected graph has fibres
  of constant size.
* `SimpleGraph.Hom.IsCovering.comp`: coverings compose.
* `SimpleGraph.Iso.isCovering_toHom`: graph isomorphisms are coverings.
* `SimpleGraph.Hom.isCovering_of_bijOn_neighborSet`: over a preconnected base, surjectivity of a
  covering follows from the condition on neighbourhoods.

The definition and the results other than the divisibility and the last one are adapted from
`ASGT/ExpanderGraphs/Lifts.lean` (`IsCovering`, `IsCovering.adjMatrix_mulVec_comp`,
`IsCovering.comp` and `IsCovering.exists_card_fiber_eq`) of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §6.4,
  pp. 95–96.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph.Hom

variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- A covering of graphs: a surjective homomorphism that maps the neighbourhood of every vertex
bijectively onto the neighbourhood of its image. -/
def IsCovering (f : G →g H) : Prop :=
  Function.Surjective f ∧ ∀ x, Set.BijOn f (G.neighborSet x) (H.neighborSet (f x))

/-- The defining property of a covering. -/
theorem isCovering_iff {f : G →g H} :
    f.IsCovering ↔
      Function.Surjective f ∧ ∀ x, Set.BijOn f (G.neighborSet x) (H.neighborSet (f x)) :=
  Iff.rfl

namespace IsCovering

variable {f : G →g H}

/-- A covering is surjective. -/
theorem surjective (hf : f.IsCovering) : Function.Surjective f := hf.1

/-- A covering maps the neighbourhood of every vertex bijectively onto the neighbourhood of its
image. -/
theorem bijOn_neighborSet (hf : f.IsCovering) (x : V) :
    Set.BijOn f (G.neighborSet x) (H.neighborSet (f x)) :=
  hf.2 x

/-- Coverings compose. -/
theorem comp {g : H →g K} (hg : g.IsCovering) (hf : f.IsCovering) : (g.comp f).IsCovering :=
  ⟨hg.1.comp hf.1, fun x ↦ (hg.2 (f x)).comp (hf.2 x)⟩

/-- **Functions pull back along coverings.** For a covering `f : G →g H` and a function `u` on
the vertices of `H`, `A_G (u ∘ f) = (A_H u) ∘ f`: the neighbours of `x` are mapped bijectively onto
those of `f x`. -/
theorem adjMatrix_mulVec_comp_eq [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    {R : Type*} [NonAssocSemiring R] (hf : f.IsCovering) (u : W → R) :
    G.adjMatrix R *ᵥ (u ∘ f) = (H.adjMatrix R *ᵥ u) ∘ f := by
  ext x
  simp only [adjMatrix_mulVec_apply, Function.comp_apply]
  have hb := hf.2 x
  refine Finset.sum_nbij f (fun y hy ↦ ?_) (fun a ha b hb' h ↦ ?_) (fun z hz ↦ ?_)
    (fun _ _ ↦ rfl)
  · simpa using hb.mapsTo (by simpa using hy)
  · exact hb.injOn (by simpa using ha) (by simpa using hb') h
  · obtain ⟨y, hy, rfl⟩ := hb.surjOn (by simpa using hz)
    exact ⟨y, by simpa using hy, rfl⟩

/-- **Eigenvectors pull back along coverings.** If `f : G →g H` is a covering and
`A_H u = θ u`, then `A_G (u ∘ f) = θ (u ∘ f)`. -/
theorem adjMatrix_mulVec_comp [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    {R : Type*} [NonAssocSemiring R] (hf : f.IsCovering) {θ : R} {u : W → R}
    (hu : H.adjMatrix R *ᵥ u = θ • u) :
    G.adjMatrix R *ᵥ (u ∘ f) = θ • (u ∘ f) := by
  rw [hf.adjMatrix_mulVec_comp_eq, hu, Pi.smul_comp]

/-- **Spectrum containment.** The characteristic polynomial of the adjacency matrix of the base
of a covering divides that of the cover, over every commutative ring: the spectrum of the base is
contained in that of the cover, with multiplicity. -/
theorem charpoly_dvd [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hf : f.IsCovering) (R : Type*) [CommRing R] :
    (H.adjMatrix R).charpoly ∣ (G.adjMatrix R).charpoly := by
  -- Over `ℚ`, pulling back along `f` is an injective map intertwining `A_H` with `A_G`.
  have hℚ : (H.adjMatrix ℚ).charpoly ∣ (G.adjMatrix ℚ).charpoly := by
    rw [← charpoly_mulVecLin, ← charpoly_mulVecLin]
    refine LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp _ _ (LinearMap.funLeft ℚ ℚ f)
      (LinearMap.funLeft_injective_of_surjective _ _ _ hf.surjective) (LinearMap.ext fun u ↦ ?_)
    exact (hf.adjMatrix_mulVec_comp_eq u).symm
  -- Gauss's lemma brings the divisibility of monic polynomials down to `ℤ`.
  have hℤ : (H.adjMatrix ℤ).charpoly ∣ (G.adjMatrix ℤ).charpoly := by
    rwa [← map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (charpoly_monic _),
      ← charpoly_map, ← charpoly_map, adjMatrix_map, adjMatrix_map]
  simpa only [← charpoly_map, adjMatrix_map] using Polynomial.map_dvd (Int.castRingHom R) hℤ

/-- A covering preserves degrees: the neighbours of `x` are in bijection with those of `f x`. -/
theorem degree_eq (hf : f.IsCovering) (x : V) [Fintype (G.neighborSet x)]
    [Fintype (H.neighborSet (f x))] : G.degree x = H.degree (f x) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr ((hf.bijOn_neighborSet x).equiv f)

/-- A covering of a `d`-regular graph is `d`-regular. -/
theorem isRegularOfDegree [G.LocallyFinite] [H.LocallyFinite] (hf : f.IsCovering) {d : ℕ}
    (hH : H.IsRegularOfDegree d) : G.IsRegularOfDegree d :=
  fun x ↦ (hf.degree_eq x).trans (hH (f x))

/-- **Lifting edges.** For a covering `f` and adjacent vertices `x`, `y` of the base, every vertex
over `x` has a neighbour over `y`. -/
theorem exists_adj_of_adj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) {a : V} (ha : f a = x) :
    ∃ b, G.Adj a b ∧ f b = y :=
  (hf.2 a).surjOn (by simpa only [mem_neighborSet, ha] using hxy)

/-- In a covering `f`, a vertex has at most one neighbour over each vertex of the base. -/
theorem eq_of_adj_of_adj (hf : f.IsCovering) {a b b' : V} (hb : G.Adj a b) (hb' : G.Adj a b')
    (h : f b = f b') : b = b' :=
  (hf.2 a).injOn ((G.mem_neighborSet a b).2 hb) ((G.mem_neighborSet a b').2 hb') h

/-- For a covering `f` and adjacent vertices `x`, `y` of the base, the map from the fibre over `x`
to the fibre over `y` sending a vertex to its unique neighbour over `y`. -/
private noncomputable def fiberMapOfAdj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) :
    f ⁻¹' {x} → f ⁻¹' {y} := fun a ↦
  have h := hf.exists_adj_of_adj hxy (Set.mem_singleton_iff.1 (Set.mem_preimage.1 a.property))
  ⟨h.choose, Set.mem_preimage.2 (Set.mem_singleton_iff.2 h.choose_spec.2)⟩

/-- `fiberMapOfAdj` sends a vertex `a` over `x` to a neighbour of `a`. -/
private theorem adj_fiberMapOfAdj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) (a : f ⁻¹' {x}) :
    G.Adj a (hf.fiberMapOfAdj hxy a) :=
  (hf.exists_adj_of_adj hxy (Set.mem_singleton_iff.1 (Set.mem_preimage.1 a.property))).choose_spec.1

/-- **Characterization of `fiberMapOfAdj`.** It sends a vertex `a` over `x` to the vertex `b`
over `y` exactly when `a` and `b` are adjacent. -/
private theorem fiberMapOfAdj_eq_iff (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) {a : f ⁻¹' {x}}
    {b : f ⁻¹' {y}} : hf.fiberMapOfAdj hxy a = b ↔ G.Adj a b := by
  refine ⟨fun h ↦ h ▸ hf.adj_fiberMapOfAdj hxy a, fun h ↦ Subtype.ext ?_⟩
  have hb := Set.mem_singleton_iff.1 (Set.mem_preimage.1 b.property)
  have hb' := Set.mem_singleton_iff.1 (Set.mem_preimage.1 (hf.fiberMapOfAdj hxy a).property)
  exact hf.eq_of_adj_of_adj (hf.adj_fiberMapOfAdj hxy a) h (hb'.trans hb.symm)

/-- For a covering `f` and adjacent vertices `x`, `y` of the base, the bijection between the fibres
over `x` and over `y` sending a vertex over `x` to its unique neighbour over `y`. -/
noncomputable def fiberEquivOfAdj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) :
    f ⁻¹' {x} ≃ f ⁻¹' {y} where
  toFun := hf.fiberMapOfAdj hxy
  invFun := hf.fiberMapOfAdj hxy.symm
  left_inv a := (hf.fiberMapOfAdj_eq_iff hxy.symm).2 (hf.adj_fiberMapOfAdj hxy a).symm
  right_inv b := (hf.fiberMapOfAdj_eq_iff hxy).2 (hf.adj_fiberMapOfAdj hxy.symm b).symm

/-- `fiberEquivOfAdj` sends a vertex `a` over `x` to a neighbour of `a`. -/
theorem adj_fiberEquivOfAdj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) (a : f ⁻¹' {x}) :
    G.Adj a (hf.fiberEquivOfAdj hxy a) :=
  hf.adj_fiberMapOfAdj hxy a

/-- **Characterization of `fiberEquivOfAdj`.** It sends a vertex `a` over `x` to the vertex `b`
over `y` exactly when `a` and `b` are adjacent. -/
theorem fiberEquivOfAdj_eq_iff (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) {a : f ⁻¹' {x}}
    {b : f ⁻¹' {y}} : hf.fiberEquivOfAdj hxy a = b ↔ G.Adj a b :=
  hf.fiberMapOfAdj_eq_iff hxy

/-- The fibres of a covering over adjacent vertices have the same size. -/
theorem card_fiber_eq_of_adj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) :
    Nat.card (f ⁻¹' {x}) = Nat.card (f ⁻¹' {y}) :=
  Nat.card_congr (hf.fiberEquivOfAdj hxy)

/-- The fibres of a covering over reachable vertices have the same size. -/
theorem card_fiber_eq_of_reachable (hf : f.IsCovering) {x y : W} (h : H.Reachable x y) :
    Nat.card (f ⁻¹' {x}) = Nat.card (f ⁻¹' {y}) :=
  h.apply_eq_apply (f := fun x ↦ Nat.card (f ⁻¹' {x})) fun _ _ hxy ↦ hf.card_fiber_eq_of_adj hxy

/-- **Fibres of a covering.** A covering of a preconnected graph has fibres of constant size. -/
theorem exists_card_fiber_eq (hf : f.IsCovering) (hH : H.Preconnected) :
    ∃ m : ℕ, ∀ y, Nat.card (f ⁻¹' {y}) = m := by
  cases isEmpty_or_nonempty W with
  | inl h => exact ⟨0, fun y ↦ isEmptyElim y⟩
  | inr h =>
    obtain ⟨x⟩ := h
    exact ⟨Nat.card (f ⁻¹' {x}), fun y ↦ hf.card_fiber_eq_of_reachable (hH y x)⟩

/-- An injective covering is an isomorphism. -/
noncomputable def isoOfInjective (hf : f.IsCovering) (hi : Function.Injective f) : G ≃g H where
  toEquiv := Equiv.ofBijective f ⟨hi, hf.surjective⟩
  map_rel_iff' {a b} := by
    refine ⟨fun h ↦ ?_, fun h ↦ f.map_adj h⟩
    obtain ⟨b', hb', he⟩ := hf.exists_adj_of_adj h rfl
    exact hi he ▸ hb'

/-- The isomorphism given by an injective covering `f` is `f` on vertices. -/
@[simp]
theorem isoOfInjective_apply (hf : f.IsCovering) (hi : Function.Injective f) (a : V) :
    hf.isoOfInjective hi a = f a := (rfl)

end IsCovering

/-- A homomorphism from a nonempty graph to a preconnected graph that maps the neighbourhood of
every vertex bijectively onto the neighbourhood of its image is a covering. -/
theorem isCovering_of_bijOn_neighborSet [Nonempty V] {f : G →g H} (hH : H.Preconnected)
    (h : ∀ x, Set.BijOn f (G.neighborSet x) (H.neighborSet (f x))) : f.IsCovering := by
  refine ⟨fun y ↦ ?_, h⟩
  have hy := hH (f (Classical.arbitrary V)) y
  rw [reachable_iff_reflTransGen] at hy
  induction hy with
  | refl => exact ⟨_, rfl⟩
  | tail _ hyz ih =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, -, hb⟩ := (h a).surjOn hyz
    exact ⟨b, hb⟩

/-- The identity homomorphism is a covering. -/
@[simp]
theorem isCovering_id : (Hom.id : G →g G).IsCovering :=
  ⟨Function.surjective_id, fun _ ↦ Set.bijOn_id _⟩

/-- The homomorphism underlying a graph isomorphism is a covering. -/
theorem _root_.SimpleGraph.Iso.isCovering_toHom (φ : G ≃g H) : φ.toHom.IsCovering :=
  ⟨φ.surjective, fun x ↦ by
    rw [RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, ← φ.image_neighborSet]
    exact φ.injective.injOn.bijOn_image⟩

end SimpleGraph.Hom
