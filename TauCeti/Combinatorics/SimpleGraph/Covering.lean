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
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Coverings of graphs

A homomorphism `f : G →g H` of simple graphs is a covering when it is surjective and maps the
neighbourhood of every vertex bijectively onto the neighbourhood of its image. Pulling functions
back along a covering intertwines the adjacency matrices: `A_G (u ∘ f) = (A_H u) ∘ f`. In
particular adjacency eigenvectors of `H` pull back to eigenvectors of `G` for the same eigenvalue,
and, since pulling back is injective, the characteristic polynomial of `A_H` divides that of
`A_G`: the spectrum of the base is contained in that of the cover, with multiplicity. Over a
connected base all fibres of a covering have the same size, and coverings compose.

## Main definitions

* `SimpleGraph.Hom.IsCovering`: `f : G →g H` is a covering.
* `SimpleGraph.Hom.IsCovering.fiberEquivOfAdj`: the bijection between the fibres of a covering
  over adjacent vertices.

## Main results

* `SimpleGraph.Hom.IsCovering.adjMatrix_mulVec_comp_eq`: `A_G (u ∘ f) = (A_H u) ∘ f`.
* `SimpleGraph.Hom.IsCovering.adjMatrix_mulVec_comp`: eigenvectors of `A_H` pull back to
  eigenvectors of `A_G` for the same eigenvalue.
* `SimpleGraph.Hom.IsCovering.charpoly_dvd`: the characteristic polynomial of `A_H` divides that
  of `A_G`, over every commutative ring.
* `SimpleGraph.Hom.IsCovering.exists_adj_of_adj`: edges of the base lift to the cover.
* `SimpleGraph.Hom.IsCovering.exists_card_fiber_eq`: a covering of a connected graph has fibres
  of constant size.
* `SimpleGraph.Hom.IsCovering.comp`: coverings compose.

The definition and the results other than the divisibility are adapted from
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
  rw [hf.adjMatrix_mulVec_comp_eq, hu]
  rfl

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

/-- **Lifting edges.** For a covering `f` and adjacent vertices `x`, `y` of the base, every vertex
over `x` has a neighbour over `y`. -/
theorem exists_adj_of_adj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) {a : V} (ha : f a = x) :
    ∃ b, G.Adj a b ∧ f b = y :=
  (hf.2 a).surjOn (by simpa only [mem_neighborSet, ha] using hxy)

/-- For a covering `f` and adjacent vertices `x`, `y` of the base, the bijection between the fibres
over `x` and over `y` sending a vertex over `x` to its unique neighbour over `y`. -/
noncomputable def fiberEquivOfAdj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) :
    f ⁻¹' {x} ≃ f ⁻¹' {y} :=
  Equiv.ofBijective
    (fun a ↦ ⟨(hf.exists_adj_of_adj hxy a.property).choose,
      (hf.exists_adj_of_adj hxy a.property).choose_spec.2⟩)
    ⟨fun a a' he ↦ by
      have h₁ := (hf.exists_adj_of_adj hxy a.property).choose_spec.1
      have h₂ := (hf.exists_adj_of_adj hxy a'.property).choose_spec.1
      -- `he` says that `a` and `a'` have the same chosen neighbour over `y`.
      have he' := congrArg Subtype.val he
      dsimp only at he'
      rw [← he'] at h₂
      exact Subtype.ext ((hf.2 _).injOn h₁.symm h₂.symm
        ((a.property : f a = x).trans (a'.property : f a' = x).symm)),
    fun b ↦ by
      obtain ⟨a, ha, hax⟩ := hf.exists_adj_of_adj hxy.symm b.property
      have he := (hf.exists_adj_of_adj hxy hax).choose_spec
      exact ⟨⟨a, hax⟩, Subtype.ext ((hf.2 a).injOn he.1 ha.symm
        (he.2.trans (b.property : f b = y).symm))⟩⟩

/-- `fiberEquivOfAdj` sends a vertex `a` over `x` to a neighbour of `a`. -/
theorem adj_fiberEquivOfAdj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) (a : f ⁻¹' {x}) :
    G.Adj a (hf.fiberEquivOfAdj hxy a) :=
  (hf.exists_adj_of_adj hxy a.property).choose_spec.1

/-- **Characterization of `fiberEquivOfAdj`.** It sends a vertex `a` over `x` to the vertex `b`
over `y` exactly when `a` and `b` are adjacent. -/
theorem fiberEquivOfAdj_eq_iff (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) {a : f ⁻¹' {x}}
    {b : f ⁻¹' {y}} : hf.fiberEquivOfAdj hxy a = b ↔ G.Adj a b := by
  refine ⟨fun h ↦ h ▸ hf.adj_fiberEquivOfAdj hxy a, fun h ↦ Subtype.ext ?_⟩
  exact (hf.2 a).injOn (hf.adj_fiberEquivOfAdj hxy a) h
    (((hf.fiberEquivOfAdj hxy a).property : f _ = y).trans (b.property : f b = y).symm)

/-- The fibres of a covering over adjacent vertices have the same size. -/
theorem card_fiber_eq_of_adj (hf : f.IsCovering) {x y : W} (hxy : H.Adj x y) :
    Nat.card (f ⁻¹' {x}) = Nat.card (f ⁻¹' {y}) :=
  Nat.card_congr (hf.fiberEquivOfAdj hxy)

/-- **Fibres of a covering.** A covering of a connected graph has fibres of constant size. -/
theorem exists_card_fiber_eq (hf : f.IsCovering) (hH : H.Connected) :
    ∃ m : ℕ, ∀ y, Nat.card (f ⁻¹' {y}) = m := by
  obtain ⟨x⟩ := hH.nonempty
  refine ⟨Nat.card (f ⁻¹' {x}), fun y ↦ (hH.preconnected y x).elim fun p ↦ ?_⟩
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hf.card_fiber_eq_of_adj h).trans ih

end IsCovering

/-- The identity homomorphism is a covering. -/
@[simp]
theorem isCovering_id : (Hom.id : G →g G).IsCovering :=
  ⟨Function.surjective_id, fun _ ↦ Set.bijOn_id _⟩

end SimpleGraph.Hom
